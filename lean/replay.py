"""Replay from source with the pinned Lean toolchain and prebuilt external packages."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
MODULES = ["OneEdge","Factor","Arity","Contraction","Messages","Segment","Truncation","Spin","Envelope","Compare","Reduction","Stationary","Shift","Sharp","Uniform","Cutoffs","Incidence","GraphCounts","GraphClass","Host","Ports","Transfer","Conditional","Forced","Necessary","Hidden","Cost","Exposure","Deficiency","Pairs","Stars","Attain","Optimum","Integrality","Size","Terminal","Survive","Witnesses","Saturate","Recover","AllCounts","Upward","Branches","Overlap","Observations","Survival","Reserves","Account","Recognition","Misses","Erasure","Skeleton","TwoContacts","Uncovered","Radius","Canonical","Pool","LeafChoices","Surplus","RadiusOpt","CostsMany","Groups","Joint","Vicinity","Packing","JointThreshold","LocalTest","Missing","Diagnostic","Audit"]
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
OK = {"propext", "Classical.choice", "Quot.sound"}
CRITICAL = {"PrivateCNF.factorBound", "PrivateCNF.manyToOne", "PrivateCNF.uniformGap",
            "PrivateCNF.relativeError", "PrivateCNF.sharpThreshold","PrivateCNF.unitThreshold",
            "PrivateCNF.sixThreshold", "PrivateCNF.treeCycle", "PrivateCNF.Conditioning.reinsert",
            "Domination.hardGraph", "Domination.easyGraph", "Domination.Transfer.bundle",
            "Domination.Transfer.gauge", "Domination.scaleCNF", "Domination.Host.optimum",
            "Rigidity.exactOptimum", "Rigidity.optimalSize", "Terminal.reconstruct",
            "Terminal.allFromTwo", "Stability.recognized", "Distortion.exactTwo",
            "Distortion.jointLower", "Distortion.simultaneous",
            "Diagnosis.missingExcess", "Diagnosis.dirtyExcess", "Diagnosis.singletonLoss",
            "Diagnosis.spuriousLoss", "Diagnosis.localTest", "Diagnosis.patternIff"}
BAD = re.compile(r"(?i)(?:\bPANIC\b|segmentation fault|sorryAx|stack overflow|internal exception|uncaught exception)")
ESCAPE = re.compile(rb"\b(?:sorry|admit|unsafe|axiom|native_decide|implemented_by|extern|run_tac|run_cmd)\b")


def need(condition, why):
    if not condition:
        raise ValueError(why)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def report(text, expected):
    rows = {}
    for line in text.splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                         line)
        need(m, "unexpected line in axiom output: "+line)
        key, axioms = m.groups()
        actual = [] if not axioms else [q.strip() for q in axioms.split(",")]
        need(key not in rows, "duplicate axiom row "+key)
        need(len(set(actual)) == len(actual) and set(actual) <= OK, "bad dependency "+key)
        rows[key] = sorted(actual)
    need(set(rows) == set(expected), "axiom census differs")
    need(all(sorted(expected[k]) == v for k,v in rows.items()), "changed dependencies")
    return rows


def check_controls(text, controls):
    pieces = re.split(r"(?m)^<stdin>:(\d+):\d+: error: ",text)
    need(not pieces[0].strip() and len(pieces)==1+2*len(controls), "unexpected diagnostics")
    for c,i in zip(controls, range(1,len(pieces),2)):
        body = pieces[i+1]
        need(int(pieces[i])==c["line"] and "type mismatch" in body.lower(),
             "did not reject "+c["name"]+" at its type")
        need("has type" in body and "expected to have type" in body,
             "not a comparison of the altered type for "+c["name"])
        need(c["body"].split()[0] in body, "not the requested proof term")
        if c["name"]=="drop guards":
            need("True" in body and "Guards" in body,"missing guard diagnostic")


def run(tools, packages, fresh):
    start=time.monotonic()
    tools=tools.resolve()
    for b in ("lean","leanchecker"):
        need((tools/b).is_file(), "missing "+b)
    manifest=json.loads((HERE/"lake-manifest.json").read_text())
    versions={p["name"]:p["rev"] for p in manifest["packages"]}
    need(versions.get("mathlib")==MATHLIB and len(versions)==9, "wrong dependency lock")
    libs=[]
    for name,rev in versions.items():
        p=packages.resolve()/name
        h=subprocess.check_output(["git","-C",str(p),"rev-parse","HEAD"],text=True).strip()
        need(h==rev,"revision mismatch: "+name)
        lib=p/".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib.resolve())
        else:
            need(name=="Cli","missing prebuilt package "+name)
    expected=json.loads((HERE/"axioms.json").read_text())
    need(len(expected)==376 and CRITICAL<=set(expected), "bad public declaration list")
    controls=json.loads((HERE/"controls.json").read_text())
    need(len(controls)==23,"negative controls missing")
    src={f.stem:f for f in HERE.glob("*.lean")}
    need(set(src)==set(MODULES) and len(src)==len(MODULES), "source set changed")
    need(not any((p/(m+".olean")).exists() for m in MODULES
                 for p in libs+[tools.parent/"lib/lean"]), "external module collision")
    initial={m:digest(f) for m,f in src.items()}
    audit=src["Audit"].read_text()
    need(re.findall(r"(?m)^#print axioms (\S+)$",audit)==list(expected), "audit names changed")
    clean=audit.split("#print axioms")[0].rstrip()
    altered=clean
    for c in controls:
        need(altered.count(c["from"])==1, "non-unique alteration "+c["name"])
        altered=altered.replace(c["from"],c["to"])
        need(altered.splitlines()[c["line"]-1].strip()==c["body"],"bad control location")
    need((HERE/"Controls.lean.in").read_text().strip()==altered, "alteration drift")
    need(sum(len(re.findall(r"(?m)^theorem ",f.read_text())) for f in src.values())==376,
         "public theorem count changed")
    with tempfile.TemporaryDirectory(prefix="threshold-check-") as tempname:
        tmp=Path(tempname).resolve()
        env=os.environ.copy()
        for k in ("LEAN_SRC_PATH","LEAN_SYSROOT","LEAN_PATH","LEAN_PLUGIN_PATH"):
            env.pop(k,None)
        env.update(LEAN_PATH=os.pathsep.join(map(str,[tmp,*libs])),
                   PATH=str(tools)+os.pathsep+env.get("PATH",""),LEAN_NUM_THREADS="1",
                   LEAN_ABORT_ON_PANIC="1")
        need(not list(tmp.iterdir()),"not an empty build directory")

        def invoke(argv, negative=None):
            p=subprocess.run(argv,cwd=tmp,env=env,input=negative,text=True,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            s=p.stdout
            need(not BAD.search(s),s)
            if negative is not None:
                need(p.returncode==1 and "warning:" not in s,s)
            else:
                need(p.returncode==0 and not re.search(r"(?i)\b(?:warning|error):",s),s)
            return s

        ver=invoke(["lean","--version"])
        need(LEAN in ver and "version 4.33.1," in ver, "wrong Lean version")
        print(ver.strip(), "external revisions",len(versions),flush=True)
        objects={}
        for name in MODULES:
            content=src[name].read_bytes()
            need(not ESCAPE.search(content), "prohibited proof escape "+name)
            (tmp/src[name].name).write_bytes(content)
            out=invoke(["lean","-j1","-DwarningAsError=true","-o",name+".olean",name+".lean"])
            path=tmp/(name+".olean")
            need(path.is_file() and path.stat().st_size>0,"no object "+name)
            objects[name]=digest(path)
            print("COMPILED",name,initial[name],flush=True)
            if name=="Audit":
                rows=report(out,expected)
                print(out.rstrip(),flush=True)
                lines=out.splitlines()
                for k,broken in enumerate((
                        "\n".join(lines[:-1]),out+"\n"+lines[-1],
                        out.replace("Quot.sound","sorryAx",1),
                        out.replace("Classical.choice","inventedClaim",1))):
                    try:
                        report(broken,expected)
                    except ValueError:
                        continue
                    raise AssertionError("invalid dependency test "+str(k))
                print("AXIOMS",len(rows),dict(Counter(len(v) for v in rows.values())),
                      "rejected four altered reports",flush=True)
            else:
                need(not out.strip(),"unexpected diagnostics "+out)
        errors=invoke(["lean","-j1","--stdin"],negative=altered+"\n")
        check_controls(errors,controls)
        print(errors.rstrip(),flush=True)
        print("REJECTED",len(controls),"altered applications at the requested types",flush=True)
        log=invoke(["leanchecker","-v",*MODULES])
        checked=re.findall(r"^replaying (\S+)$",log,re.M)
        need(sorted(checked)==sorted(MODULES), "incomplete kernel replay "+log)
        print(log.rstrip(),flush=True)
        if fresh:
            print("Starting fresh replay of the Audit import closure",flush=True)
            result=invoke(["leanchecker","-v","--fresh","Audit"])
            need(result.strip()=="replaying Audit with --fresh",result)
            print(result.rstrip(),flush=True)
        need(initial=={m:digest(f) for m,f in src.items()}, "sources changed during replay")
        need(all(digest(tmp/(m+".olean"))==h for m,h in objects.items()),"object drift")
    print("PASS",len(MODULES),"modules",len(expected),"axiom reports",
          len(controls),"type controls, fresh =",fresh,"elapsed",round(time.monotonic()-start,2))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean-bin",type=Path,help="directory with pinned lean and leanchecker")
    cli.add_argument("--packages",type=Path,default=HERE/".lake/packages")
    cli.add_argument("--skip-fresh",action="store_true",help="omit only the final empty-environment replay")
    args=cli.parse_args()
    if args.lean_bin is None:
        root=Path(subprocess.check_output(["lean","--print-prefix"],cwd=HERE,text=True).strip())
        args.lean_bin=root/"bin"
    run(args.lean_bin,args.packages,not args.skip_fresh)
