import Cutoffs
import Truncation
import GraphClass
import Transfer
import Conditional
import Diagnostic

/-! Independent applications of the registered public results. Numerals paired
with real expressions are explicitly typed where inference could select naturals. -/

set_option autoImplicit false
open scoped Classical
open Finset Real PrivateCNF Domination

-- Two real tree boundaries. Three separate inequalities prevent integer division.
example {t u : ℝ} (a : IsRoot 10 t) (b : IsRoot 11 u) :
    treePenalty 11 u < 1/2 ∧ (1:ℝ)/2 < 201/400 ∧ 201/400 < treePenalty 10 t :=
  unitThreshold a b

example {t u : ℝ} (a : IsRoot 374 t) (b : IsRoot 375 u) :
    treePenalty 375 u < 1/64 ∧ 1/64 < treePenalty 374 t :=
  sixThreshold a b

example :
    ∃ x y : ℝ, 0 < x ∧ x ≤ 1/4 ∧ 5/16 < y ∧
      x = ((1+y/2)/(1+y))^11 ∧ y = ((1+x/2)/(1+x))^11 :=
  treeCycle

-- Reconstruction of the edge comparison using the literal child function.
example {α : Type*} (S : Finset α) (x : α → ℝ) (c b : ℝ)
    (n : 2 ≤ S.card) (positive : ∀ i ∈ S, 0 < x i) (small : ∀ i ∈ S, x i ≤ 1/2)
    (lo : 5/4 ≤ c) (hi : c ≤ 27/10) (l : 0 ≤ b) (h : b ≤ 1) :
    let z := b * ∏ i ∈ S, x i
    z/(1-z) * (∑ i ∈ S, (1-x i)*(c + log ((1-x i)/x i))) + log (1-z) ≤
      b*(1/4)/(1-b*(1/4)) * ((1-1/4)*(c + log ((1-1/4)/(1/4)))) + log (1-b*(1/4)) :=
  manyToOne S x c b n positive small lo hi l h

example {ι α : Type*} {d : ℕ} (hd : 5 ≤ d) {t : ℝ}
    (ht : 0 < t ∧ t < 1 ∧ t^(d+1)+((d:ℝ)+1)*t=d)
    (B : ℝ) (h0 : 0 ≤ B) (h1 : B < (1-t)*(1+1/t^d))
    (E : Finset ι) (S : ι → Finset α) (x : ι → α → ℝ) (b : ι → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (count : E.card ≤ d)
    (pen : ∀ e ∈ E, 0 ≤ b e ∧ b e ≤ B)
    (low : ∀ e ∈ E, ∀ i ∈ S e, 0 < x e i)
    (high : ∀ e ∈ E, ∀ i ∈ S e, x e i ≤ 1/2) :
    let p := (1-t)*(1+1/t^d)
    let y := t^d/(1+t^d)
    let c := 2/(1-2*y+1/(d:ℝ))-log ((1-y)/y)
    let δ := (c-B/p*c)/(c+d*(-log (1-B)))
    let z := fun e ↦ b e * ∏ j ∈ S e, x e j
    0 < δ ∧
      (∑ e ∈ E, z e/(1-z e) * ∑ j ∈ S e, weight c (x e j)) /
        (c+(a+∑ e ∈ E, -log (1-z e))) ≤ 1-δ :=
  uniformGap hd ht B h0 h1 E S x b a ha count pen low high

example (W : Finset ℕ) (u v : ℕ → ℝ) (L : ℕ) (ε : ℝ)
    (tree : ∀ i ∈ W, Visit 11 L (u i) (v i))
    (pos : 0 < ε) (le : ε ≤ 1) (enough : 36*(W.card:ℝ)*(99999/100000:ℝ)^L ≤ ε) :
    let A := ∏ i ∈ W, (1 - prob (u i))⁻¹
    let B := ∏ i ∈ W, (1 - prob (v i))⁻¹
    (1-ε)*A ≤ B ∧ B ≤ (1+ε)*A :=
  relativeError W u v L ε tree pos le enough

example {V E : Type*} [Fintype V] [Fintype E] (R : E → Finset V)
    (K : SimpleGraph V) (h : Guards R K) (S : Finset (V ⊕ E)) :
    (∀ x, x ∈ S ∨ ∃ y ∈ S, (liftGraph R K).Adj x y) ↔
    ∀ i, Sum.inr i ∈ S ∨ ∃ y ∈ R i, Sum.inl y ∈ S :=
  dominationIff R K h S

example {V E : Type*} [Fintype V] [Fintype E]
    (R : E → Finset V) (K : SimpleGraph V)
    (two : ∀ i, (R i).card = 2)
    (regular : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = 12)
    (matching : ∀ v, K.degree v = 1)
    (valid : ∀ v w, K.Adj v w → ∃ i, R i = {v,w}) :
    independentRows (liftGraph R K) ∧
    ((univ.filter (Dominates (liftGraph R K))).card : ℝ) =
      2 ^ Fintype.card E * ∑ X : Finset V,
        (1/2:ℝ) ^ (univ.filter fun i ↦ R i ⊆ X).card ∧
    (∀ v, (liftGraph R K).degree (.inl v) = 13) ∧
    (∀ i, (liftGraph R K).degree (.inr i) = 2) ∧
    Fintype.card (V ⊕ E) = 7 * Fintype.card V :=
  hardGraph R K two regular matching valid

example {V E : Type*} [Fintype V] [Fintype E] (G : SimpleGraph (V ⊕ E))
    (hi : ∀ i j : E, ¬ G.Adj (.inr i) (.inr j))
    (hr : ∀ v, ∃ i : E, ∀ w, w = Sum.inr i ∨ G.Adj (.inr i) w → w = v ∨ G.Adj v w)
    (hd : ∀ v, G.degree v ≤ 12) :
    (domCount G : ℝ) = 2 ^ Fintype.card E * spin (rows G) ∧
    ∀ v, (univ.filter fun i ↦ v ∈ rows G i ∧ 2 ≤ (rows G i).card).card ≤ 11 :=
  easyGraph G ⟨hi,hr⟩ hd

example (D d k j : ℕ) (h : d ≤ D) (losses : 12*j ≤ 2*(3*D)*k) :
    j ≤ (3*D-d)*(2*k) ∧ 2*(3*D)*k = 6*(D*k) :=
  Transfer.bundle D d k j h losses

example (U V p q : ℝ) (hu : 0 < U) (hv : U < V) (hd : p ≠ q) :
    Transfer.factor U V p p * Transfer.factor U V q q < (Transfer.factor U V p q)^2 :=
  Transfer.preference U V p q hu hv hd

-- In this section the verifier fixes the interpretations of the visible
-- labels, the two terminal tests and the reported numerical cutoffs.
section Structural
variable {V E : Type} [Fintype V] [Fintype E]
variable (R : E → Finset V) (d : ℕ) (two : ∀ i, (R i).card = 2)
variable (hl : Rigidity.linear R)
variable (reg : ∀ v, (univ.filter fun i ↦ v ∈ R i).card = d)

example (hd : 2 ≤ d) (w : ℝ) :
    (∃ (A : Type) (_ : Fintype A) (G : SimpleGraph ((V ⊕ E) ⊕ A)),
      (∀ S, (Rigidity.extensions G S).Nonempty ↔ Satisfies R S) ∧
      (∀ z, G.degree z ≤ d+1) ∧
      ∀ S T, Satisfies R T → ((Rigidity.extensions G S).card:ℝ) ≤
        w * (Rigidity.extensions G T).card) ↔
      (1+2*(1/(2:ℝ)^d))^(Rigidity.defect R / 2) *
        (1+1/(2:ℝ)^d)^(Rigidity.defect R % 2) ≤ w :=
  Rigidity.exactOptimum R d hd two hl reg w

example {A : Type} [Fintype A] (hd : 2 ≤ d)
    (G : SimpleGraph ((V ⊕ E) ⊕ A)) (h : Rigidity.models R G)
    (cap : ∀ z, G.degree z ≤ d+1)
    (tight : ∀ T, Satisfies R T →
      ((Rigidity.extensions G univ).card:ℝ) ≤ Rigidity.charge R d * (Rigidity.extensions G T).card) :
    d*(Rigidity.defect R/2)+(d+1)*(Rigidity.defect R%2) ≤ Fintype.card A :=
  Rigidity.optimalSize R d hd two hl reg G h cap tight

example {A : Type} [Fintype A] (G : SimpleGraph (V ⊕ A))
    (h : Terminal.twoTests R G) (lo : ∀ v, 3 ≤ (univ.filter fun i ↦ v ∈ R i).card)
    (cap : ∀ v, G.degree (.inl v) ≤ (univ.filter fun i ↦ v ∈ R i).card + 1) :
    (∀ v, (Terminal.base G).degree v = 1) ∧
    (∀ v w, (Terminal.base G).Adj v w → ∃ i, R i = {v,w}) ∧
    ∃ f : E → A, Function.Injective f ∧ (∀ i, Terminal.clean R G i (f i)) ∧
      ∀ v, Terminal.link G v = (univ.filter fun i ↦ v ∈ R i).image f :=
  Terminal.reconstruct R G two hl h lo cap

example {A : Type} [Fintype A] (G : SimpleGraph (V ⊕ A))
    (lo : ∀ v, 3 ≤ (univ.filter fun i ↦ v ∈ R i).card)
    (cap : ∀ v, G.degree (.inl v) ≤ (univ.filter fun i ↦ v ∈ R i).card + 1)
    (small : ∀ X : Finset V, X.card ≤ 2 → (Terminal.fiber G X).card *
      2 ^ (Terminal.active R X).card = (Terminal.fiber G ∅).card) :
    ∀ X, (Terminal.fiber G X).card * 2 ^ (Terminal.active R X).card = (Terminal.fiber G ∅).card :=
  Terminal.allFromTwo R G two hl lo cap small

example {A : Type} [Fintype A] (G : SimpleGraph (V ⊕ A)) (ε : ℝ)
    (hd : 3 ≤ d) (pos : 0 ≤ ε) (lt : ε < (1 - 1/(2:ℝ)^(d-1))^2 / 8)
    (obs : ∀ X : Finset V, X.card ≤ 2 →
      |2^(Terminal.active R X).card * ((Terminal.fiber G X).card:ℝ) -
        (Terminal.fiber G ∅).card| ≤ ε * (Terminal.fiber G ∅).card)
    (cap : ∀ v : V, G.degree (.inl v) ≤ d+1) :
    ∃ f : E → A, Function.Injective f ∧
      ∀ i, (∀ v, G.Adj (.inr (f i)) (.inl v) ↔ v ∈ R i) ∧
        ∀ b, ¬ G.Adj (.inr (f i)) (.inr b) :=
  Stability.recognized R G d ε hd two hl reg pos lt obs cap

example (hd : 3 ≤ d) (ε : ℝ) (pos : 0 ≤ ε) :
    (∃ (A : Type) (_ : Fintype A) (G : SimpleGraph (V ⊕ A)),
      (∀ z, G.degree z ≤ d+1) ∧ (∀ X : Finset V, X.card ≤ 2 →
        |2^(Terminal.active R X).card * ((Terminal.fiber G X).card:ℝ) -
          (Terminal.fiber G ∅).card| ≤ ε * (Terminal.fiber G ∅).card)) ↔
      1-(1-(1/(2:ℝ)^d)/(1+2^d))^(min 2 (Rigidity.defect R)) ≤ ε :=
  Distortion.exactTwo R d ε hd two hl reg pos

example {A : Type} [Fintype A] (G : SimpleGraph (V ⊕ A)) (t : ℕ) (ε : ℝ)
    (hd : 3 ≤ d) (ht : 2 ≤ t) (pos : 0 ≤ ε) (obs : Distortion.accurate R G t ε)
    (cap : ∀ z, G.degree z ≤ d+1) :
    min ((1 - 1/(2:ℝ)^(d-1))^2/8)
      (1-(1-(1/(2:ℝ)^d)/(1+2^d))^(min t (Rigidity.defect R))) ≤ ε :=
  Distortion.jointLower R G d t ε hd ht two hl reg pos obs cap

example (hd : 3 ≤ d) :
    ∃ (A : Type) (_ : Fintype A) (G : SimpleGraph (V ⊕ A)),
      Fintype.card A = Fintype.card E + (d+1)*Rigidity.defect R ∧
      (∀ z, G.degree z ≤ d+1) ∧
      ∀ t, 2 ≤ t → ∀ ε : ℝ, 0 ≤ ε → (Distortion.accurate R G t ε ↔
        1-(1-(1/(2:ℝ)^d)/(1+2^d))^(min t (Rigidity.defect R)) ≤ ε) :=
  Distortion.simultaneous R d hd two hl reg

example {A : Type} [Fintype A] (G : SimpleGraph (V ⊕ A)) (v : V)
    (bad : ¬ Diagnosis.passes G v) :
    (Terminal.fiber G {v}).card < (Terminal.fiber G ∅).card :=
  Diagnosis.singletonLoss G v bad

example {A : Type} [Fintype A] (G : SimpleGraph (V ⊕ A))
    (lo : ∀ v, 3 ≤ (univ.filter fun i ↦ v ∈ R i).card)
    (i : E) (x y : V) (pair : R i = {x,y}) (miss : ∀ a, ¬Terminal.witness R G i a)
    (tx : Diagnosis.passes G x) (ty : Diagnosis.passes G y)
    (first : ¬G.Adj (.inl x) (.inl y) ∨ Terminal.missingCovered R G) :
    (Terminal.fiber G ∅).card < 2*(Terminal.fiber G (R i)).card :=
  Diagnosis.missingExcess R G two hl lo i x y pair miss tx ty first

example {A : Type} [Fintype A] (G : SimpleGraph (V ⊕ A)) (f : E → A)
    (lo : ∀ v, 3 ≤ (univ.filter fun i ↦ v ∈ R i).card)
    (cap : ∀ v, G.degree (.inl v) ≤ (univ.filter fun i ↦ v ∈ R i).card + 1)
    (old : ∀ v, Stability.oldNeighbor G v) (hw : ∀ i, Terminal.witness R G i (f i))
    (i : E) (a : A) (touch : G.Adj (.inr (f i)) (.inr a)) :
    (Terminal.fiber G ∅).card < 2 * (Terminal.fiber G (R i)).card :=
  Diagnosis.dirtyExcess R G f two hl lo cap old hw i a touch

example {A : Type} [Fintype A] (G : SimpleGraph (V ⊕ A))
    (lo : ∀ v, 3 ≤ (univ.filter fun i ↦ v ∈ R i).card)
    (cap : ∀ v, G.degree (.inl v) ≤ (univ.filter fun i ↦ v ∈ R i).card + 1) :
    ((∀ v, Stability.oldNeighbor G v) ∧
      (∀ x y, (Terminal.base G).Adj x y → ∃ i, R i = {x,y}) ∧
      ∀ i, ∃ a, Terminal.clean R G i a) ↔ ∀ X, Terminal.correct R G X :=
  Diagnosis.patternIff R G two hl lo cap

end Structural

#print axioms PrivateCNF.tangent
#print axioms PrivateCNF.log13
#print axioms PrivateCNF.log20
#print axioms PrivateCNF.log78
#print axioms PrivateCNF.oneQuadratic
#print axioms PrivateCNF.oneRatio
#print axioms PrivateCNF.oneBound
#print axioms PrivateCNF.hBound
#print axioms PrivateCNF.multiArithmetic
#print axioms PrivateCNF.factorBound
#print axioms PrivateCNF.rhoPos
#print axioms PrivateCNF.rhoLe
#print axioms PrivateCNF.growth
#print axioms PrivateCNF.budgetCost
#print axioms PrivateCNF.hNonneg
#print axioms PrivateCNF.hOne
#print axioms PrivateCNF.prodBound
#print axioms PrivateCNF.prodOne
#print axioms PrivateCNF.penaltyBounds
#print axioms PrivateCNF.massDecay
#print axioms PrivateCNF.normalizer
#print axioms PrivateCNF.rowBound
#print axioms PrivateCNF.contraction
#print axioms PrivateCNF.rootBound
#print axioms PrivateCNF.pp
#print axioms PrivateCNF.probHalf
#print axioms PrivateCNF.probLog
#print axioms PrivateCNF.probEncode
#print axioms PrivateCNF.probDeriv
#print axioms PrivateCNF.logCostDeriv
#print axioms PrivateCNF.childProduct
#print axioms PrivateCNF.termDeriv
#print axioms PrivateCNF.termBound
#print axioms PrivateCNF.stepDeriv
#print axioms PrivateCNF.speedBound
#print axioms PrivateCNF.segment
#print axioms PrivateCNF.stableStep
#print axioms PrivateCNF.stableRoot
#print axioms PrivateCNF.stepLower
#print axioms PrivateCNF.truncRange
#print axioms PrivateCNF.childBudget
#print axioms PrivateCNF.visitError
#print axioms PrivateCNF.estimateLog
#print axioms PrivateCNF.totalLog
#print axioms PrivateCNF.ratioBound
#print axioms PrivateCNF.relativeError
#print axioms PrivateCNF.treePos
#print axioms PrivateCNF.treeAnti
#print axioms PrivateCNF.treeCycle
#print axioms PrivateCNF.fixedPointGap
#print axioms PrivateCNF.graph_deriv
#print axioms PrivateCNF.graph_deriv2
#print axioms PrivateCNF.thirdValues
#print axioms PrivateCNF.endValue
#print axioms PrivateCNF.envelope
#print axioms PrivateCNF.log19
#print axioms PrivateCNF.quarter
#print axioms PrivateCNF.arityComparison
#print axioms PrivateCNF.costDeriv
#print axioms PrivateCNF.manyToOne
#print axioms PrivateCNF.scaleCost
#print axioms PrivateCNF.edgeDeriv
#print axioms PrivateCNF.testAnti
#print axioms PrivateCNF.oneMaximum
#print axioms PrivateCNF.atBoundary
#print axioms PrivateCNF.scaledPointBound
#print axioms PrivateCNF.narrow
#print axioms PrivateCNF.shiftRange
#print axioms PrivateCNF.sharpEdge
#print axioms PrivateCNF.rootExists
#print axioms PrivateCNF.comparisonPoint
#print axioms PrivateCNF.treePoint
#print axioms PrivateCNF.sharpThreshold
#print axioms PrivateCNF.lossPositive
#print axioms PrivateCNF.uniformGap
#print axioms PrivateCNF.treePenaltyOrder
#print axioms PrivateCNF.certifyEasy
#print axioms PrivateCNF.certifyHard
#print axioms PrivateCNF.unitThreshold
#print axioms PrivateCNF.sixThreshold
#print axioms Domination.dominationIff
#print axioms Domination.omittedIff
#print axioms Domination.partitionCount
#print axioms Domination.countIdentity
#print axioms Domination.degreeLeft
#print axioms Domination.degreeRight
#print axioms Domination.scaleCNF
#print axioms Domination.scaleDomination
#print axioms Domination.guardFromMatching
#print axioms Domination.rowCount
#print axioms Domination.thirteen
#print axioms Domination.removeSingletons
#print axioms Domination.guardedIff
#print axioms Domination.reconstruct
#print axioms Domination.easyGraph
#print axioms Domination.hardGraph
#print axioms Domination.Host.perfect
#print axioms Domination.Host.upper
#print axioms Domination.Host.attain
#print axioms Domination.Host.optimum
#print axioms Domination.Ports.smallColor
#print axioms Domination.Ports.quotas
#print axioms Domination.Ports.wires
#print axioms Domination.Transfer.naeIdentity
#print axioms Domination.Transfer.signedPair
#print axioms Domination.Transfer.triangle
#print axioms Domination.Transfer.rounding
#print axioms Domination.Transfer.balanced
#print axioms Domination.Transfer.bundle
#print axioms Domination.Transfer.determinant
#print axioms Domination.Transfer.preference
#print axioms Domination.Transfer.gauge
#print axioms Domination.Transfer.amplifiedGap
#print axioms PrivateCNF.Conditioning.massPos
#print axioms PrivateCNF.Conditioning.full
#print axioms PrivateCNF.Conditioning.massInsertion
#print axioms PrivateCNF.Conditioning.afterPositive
#print axioms PrivateCNF.Conditioning.reinsert
#print axioms Rigidity.outside
#print axioms Rigidity.tag
#print axioms Rigidity.noneHidden
#print axioms Rigidity.onePoint
#print axioms Rigidity.missRow
#print axioms Rigidity.insertRow
#print axioms Rigidity.recoverRow
#print axioms Rigidity.forcedCenter
#print axioms Rigidity.monotone
#print axioms Rigidity.visibleDomination
#print axioms Rigidity.rowInside
#print axioms Rigidity.visibleDegree
#print axioms Rigidity.necessary
#print axioms Rigidity.remove
#print axioms Rigidity.injection
#print axioms Rigidity.ratioStep
#print axioms Rigidity.ratioProduct
#print axioms Rigidity.minNonneg
#print axioms Rigidity.minTwo
#print axioms Rigidity.minOne
#print axioms Rigidity.minAdd
#print axioms Rigidity.minGroup
#print axioms Rigidity.minGroups
#print axioms Rigidity.compareDegree
#print axioms Rigidity.groupedBound
#print axioms Rigidity.multiplicityBound
#print axioms Rigidity.admissible
#print axioms Rigidity.combinedDegree
#print axioms Rigidity.guardNeeded
#print axioms Rigidity.extra
#print axioms Rigidity.degreeLower
#print axioms Rigidity.structureAtCap
#print axioms Rigidity.blockSum
#print axioms Rigidity.groupDegree
#print axioms Rigidity.guardData
#print axioms Rigidity.loss
#print axioms Rigidity.orient
#print axioms Rigidity.retainedMatching
#print axioms Rigidity.insertFree
#print axioms Rigidity.exposedSubset
#print axioms Rigidity.otherRow
#print axioms Rigidity.independentMissing
#print axioms Rigidity.lower
#print axioms Rigidity.splitPairs
#print axioms Rigidity.left
#print axioms Rigidity.right
#print axioms Rigidity.degreeChosen
#print axioms Rigidity.leafCount
#print axioms Rigidity.contactCount
#print axioms Rigidity.zeroEdges
#print axioms Rigidity.starCap
#print axioms Rigidity.necessaryRow
#print axioms Rigidity.allCenters
#print axioms Rigidity.forcedLeaf
#print axioms Rigidity.codeInj
#print axioms Rigidity.upperCount
#print axioms Rigidity.lowerCount
#print axioms Rigidity.ratioStars
#print axioms Rigidity.matchUpper
#print axioms Rigidity.maxMatch
#print axioms Rigidity.universal
#print axioms Rigidity.optimal
#print axioms Rigidity.exactOptimum
#print axioms Rigidity.oddSucc
#print axioms Rigidity.inLowestTerms
#print axioms Rigidity.lowestTermsValue
#print axioms Rigidity.divisor
#print axioms Rigidity.strictGroup
#print axioms Rigidity.pairLimit
#print axioms Rigidity.freeBits
#print axioms Rigidity.optimalSize
#print axioms Terminal.bareOk
#print axioms Terminal.fullPos
#print axioms Terminal.enlarge
#print axioms Terminal.inside
#print axioms Terminal.noEdge
#print axioms Terminal.removeOne
#print axioms Terminal.different
#print axioms Terminal.removePair
#print axioms Terminal.anchor
#print axioms Terminal.fiberUp
#print axioms Terminal.twoChoices
#print axioms Terminal.atLeastOne
#print axioms Terminal.filterUp
#print axioms Terminal.survive
#print axioms Terminal.pairAt
#print axioms Terminal.separate
#print axioms Terminal.absentEdge
#print axioms Terminal.reserve
#print axioms Terminal.threeQuarters
#print axioms Terminal.witnesses
#print axioms Terminal.distinct
#print axioms Terminal.separateDegree
#print axioms Terminal.saturated
#print axioms Terminal.onlyWitness
#print axioms Terminal.genuine
#print axioms Terminal.precise
#print axioms Terminal.isolated
#print axioms Terminal.reconstruct
#print axioms Terminal.neutral
#print axioms Terminal.exactBit
#print axioms Terminal.fixedCount
#print axioms Terminal.decompose
#print axioms Terminal.allFromTwo
#print axioms Upward.nonneg
#print axioms Upward.size_le
#print axioms Upward.free
#print axioms Upward.restrict
#print axioms Upward.mem
#print axioms Upward.weaker
#print axioms Upward.certainty
#print axioms Upward.trivialBound
#print axioms Upward.chain
#print axioms Upward.moves
#print axioms Upward.addGroup
#print axioms Upward.hitCost
#print axioms Upward.risesYes
#print axioms Upward.enableNo
#print axioms Upward.yesEq
#print axioms Upward.noEq
#print axioms Upward.splitSize
#print axioms Upward.halves
#print axioms Upward.pick
#print axioms Upward.oneOf
#print axioms Upward.alphaRange
#print axioms Upward.cutoffRange
#print axioms Upward.hitMany
#print axioms Upward.bothHits
#print axioms Upward.oneExtra
#print axioms Upward.twoExtra
#print axioms Stability.Setup.tiny
#print axioms Stability.Setup.single
#print axioms Stability.Setup.pair
#print axioms Stability.singleFree
#print axioms Stability.bothUp
#print axioms Stability.bothMass
#print axioms Stability.Setup.compare
#print axioms Stability.remains
#print axioms Stability.fromBoth
#print axioms Stability.noPairEdge
#print axioms Stability.Setup.absence
#print axioms Stability.smaller
#print axioms Stability.Setup.disjoint
#print axioms Stability.Setup.many
#print axioms Stability.Setup.reserve
#print axioms Stability.Setup.notSole
#print axioms Stability.Setup.guaranteed
#print axioms Stability.enough
#print axioms Stability.Setup.alternative
#print axioms Stability.Setup.required
#print axioms Stability.linkBudget
#print axioms Stability.linkedBudget
#print axioms Stability.Setup.occupied
#print axioms Stability.Setup.accounted
#print axioms Stability.Setup.double
#print axioms Stability.Setup.sole
#print axioms Stability.Setup.twins
#print axioms Stability.recognized
#print axioms Distortion.bounds
#print axioms Distortion.twoSmall
#print axioms Distortion.eraseAll
#print axioms Distortion.misses
#print axioms Distortion.split
#print axioms Distortion.hitUpper
#print axioms Distortion.restrictDelete
#print axioms Distortion.twoHits
#print axioms Distortion.fullFlex
#print axioms Distortion.afterHit
#print axioms Distortion.off
#print axioms Distortion.adjBudget
#print axioms Distortion.offShared
#print axioms Distortion.Skeleton.card
#print axioms Distortion.Skeleton.sub
#print axioms Distortion.Skeleton.degree
#print axioms Distortion.Skeleton.terminal
#print axioms Distortion.Skeleton.oneMore
#print axioms Distortion.Skeleton.avoid
#print axioms Distortion.Skeleton.erase
#print axioms Distortion.still
#print axioms Distortion.Skeleton.single
#print axioms Distortion.stronger
#print axioms Distortion.Skeleton.shared
#print axioms Distortion.Skeleton.pair
#print axioms Distortion.forcedHit
#print axioms Distortion.limit
#print axioms Distortion.Skeleton.insideInput
#print axioms Distortion.Skeleton.usedMatching
#print axioms Distortion.Skeleton.freeSet
#print axioms Distortion.Skeleton.freeLoss
#print axioms Distortion.pairLower
#print axioms Canonical.labelInj
#print axioms Canonical.pristine
#print axioms Canonical.auxCount
#print axioms Canonical.terminalSlots
#print axioms Canonical.zeroAux
#print axioms Canonical.guardCount
#print axioms Canonical.degreeGuard
#print axioms Canonical.emptyCount
#print axioms Canonical.degreeLabel
#print axioms Canonical.cap
#print axioms Canonical.poolMem
#print axioms Canonical.mainIff
#print axioms Canonical.fixedIff
#print axioms Canonical.leavesForced
#print axioms Canonical.necessary
#print axioms Canonical.sufficient
#print axioms Canonical.initial
#print axioms Canonical.preserve
#print axioms Canonical.poolUp
#print axioms Canonical.changedFirst
#print axioms Canonical.changedLeaf
#print axioms Canonical.alter
#print axioms Canonical.changeInj
#print axioms Canonical.afterChange
#print axioms Canonical.offRatio
#print axioms Canonical.mainSize
#print axioms Canonical.blanksBound
#print axioms Canonical.adding
#print axioms Canonical.population
#print axioms Canonical.rangeBound
#print axioms Distortion.allRadii
#print axioms Distortion.exactTwo
#print axioms Distortion.plusOne
#print axioms Distortion.budgetRange
#print axioms Distortion.premiumCost
#print axioms Distortion.sharedCost
#print axioms Distortion.hitKept
#print axioms Distortion.keptSubset
#print axioms Distortion.flexKept
#print axioms Distortion.Skeleton.lone
#print axioms Distortion.Skeleton.joined
#print axioms Distortion.Skeleton.together
#print axioms Distortion.Skeleton.multiply
#print axioms Distortion.Skeleton.joint
#print axioms Distortion.center
#print axioms Distortion.ballPair
#print axioms Distortion.Skeleton.ballSize
#print axioms Distortion.reachMem
#print axioms Distortion.selfReach
#print axioms Distortion.reachMono
#print axioms Distortion.separated
#print axioms Distortion.Skeleton.reachSize
#print axioms Distortion.Skeleton.pairClosed
#print axioms Distortion.pairScore
#print axioms Distortion.addPair
#print axioms Distortion.Skeleton.pack
#print axioms Distortion.Skeleton.selection
#print axioms Distortion.Skeleton.floor
#print axioms Distortion.jointLower
#print axioms Distortion.simultaneous
#print axioms Diagnosis.localTest
#print axioms Diagnosis.singletonLoss
#print axioms Diagnosis.merged
#print axioms Diagnosis.missingExcess
#print axioms Diagnosis.spuriousLoss
#print axioms Diagnosis.noPrivate
#print axioms Diagnosis.dirtyExcess
#print axioms Diagnosis.patternIff
