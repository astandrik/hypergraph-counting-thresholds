"""Regression checks at the JSON boundary and at the stated promise."""
from decimal import Decimal
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys
from counter import Evaluation, dominating, positive, private_cnf


def exact_value(s):
    nd=s.split("/")
    return Q(int(Decimal(nd[0])),int(Decimal(nd[1]))) if len(nd)>1 else Q(int(Decimal(nd[0])))


def probe(instance, answer, eps="1/100"):
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"q.json"
        path.write_text(json.dumps(instance))
        args=[sys.executable,"-IB"]
        if hasattr(sys,"get_int_max_str_digits"):
            args+=["-X","int_max_str_digits=640"]
        args += [str(Path(__file__).with_name("counter.py")),str(path),"--epsilon",eps]
        r=subprocess.run(args,check=True,capture_output=True,text=True)
        assert not r.stderr
        a=json.loads(r.stdout)
        assert a["exact"] and exact_value(a["lower"])==answer==exact_value(a["upper"])
        assert exact_value(a["epsilon"])==exact_value(eps)


def main():
    for n,m in ((2200,2),(5300,1)):
        value="1/1"+"0"*n
        probe(dict(kind="spin",n=m,rows=[],activity=[value]*m),(1+Q(1,10**n))**m)
    probe(dict(kind="spin",n=15000,rows=[]),Q(2**15000))
    probe(dict(kind="spin",n=0,rows=[[[],"1/1"+"0"*5000]]),
          1-Q(1,10**5000),"1/1"+"0"*5500)
    assert positive("0.125")==Q(1,8)
    assert positive("0."+"0"*4700+"1")==Q(1,10**4701)
    print("PASS long rational inputs and outputs, tiny tolerance, isolated variables")

    # There are two meanings of monotone CNF. Signs cannot be silently erased.
    signed = sum((x or a) and (not x or not b) for x,a,b in product([False,True], repeat=3))
    plain=private_cnf(3,[[0,1],[0,2]])
    assert signed==4 and Evaluation(plain).interval(10)==(5,5)
    try:
        private_cnf(3, [[0,1],[-1,2]])
    except ValueError:
        pass
    else:
        raise AssertionError("negative literal passed unsigned input validation")
    # Eleven repeated pairs and one singleton at each original vertex.
    graph=[(v,w) for v in (0,1) for w in range(2,13)]+[(0,13),(1,14)]
    ins=dominating(15, graph)
    assert ins.cap()==11 and Evaluation(ins).interval(10)==(16385,16385)
    assert ins.activity==(Q(1,2),Q(1,2))
    print("PASS clause convention, degree saving, repeated pair edges and singletons")


if __name__=="__main__":
    if not __debug__:raise SystemExit("Require assertions")
    main()
