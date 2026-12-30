import LQG.Canonical.CubicDustRootIntervalPipeline

/-! Exact matrix order propagates the original signed-word input/output
Gram enclosures through the positive local root and the actual aggregate
normalized resolvent. This is the finite audit backend, not a new clock. -/
namespace LQG.Canonical.CubicDustAggregateFiniteInterval
open LQG.Canonical.CubicDustFiniteAuditMatrix
open LQG.Canonical.CubicDustIntervalAuditMatrix
open LQG.Canonical.CubicDustFourthRootCertificate
open LQG.Canonical.CubicDustMatrixQuadrature
open LQG.Canonical.CubicDustRootIntervalPipeline
open LQG.Canonical.CubicDustPositiveSchurSolver

theorem orderTrans (n : Nat) (A B C : Mat) (hab : Loewner n A B) (hbc : Loewner n B C) :
    Loewner n A C := fun x=>Rat.le_trans (hab x) (hbc x)

theorem orderScale (n : Nat) (A B : Mat) (c : Rat) (hc : 0≤c) (h : Loewner n A B) :
    Loewner n (scaleMat c A) (scaleMat c B) := by
  intro x
  rw [scaleQuad,scaleQuad]
  exact Rat.mul_le_mul_of_nonneg_left (h x) hc

theorem orderAdd (n : Nat) (A B C D : Mat) (h : Loewner n A B) (g : Loewner n C D) :
    Loewner n (matAdd A C) (matAdd B D) := by
  intro x
  rw [quadAdd,quadAdd]
  have h1:=h x
  have h2:=g x
  grind

theorem orderSum (m n : Nat) (A B : Nat→Mat) (h : ∀ j<m,Loewner n (A j) (B j)) :
    Loewner n (matrixSum m A) (matrixSum m B) := by
  intro x
  rw [matrixSumQuad,matrixSumQuad]
  exact rsMono m _ _ (fun j hj=>h j hj x)

theorem sumPSD (m n : Nat) (A : Nat→Mat) (h : ∀ j<m,PSD n (A j)) :
    PSD n (matrixSum m A) := by
  intro x
  rw [matrixSumQuad]
  exact rsNonneg m _ (fun j hj=>h j hj x)

theorem sumSym (m n : Nat) (A : Nat→Mat) (h : ∀ j<m,Sym n (A j)) :
    Sym n (matrixSum m A) := by
  intro i hi j hj
  unfold matrixSum
  apply rsCongr
  intro k hk
  exact h k hk i hi j hj

/-- The *computed* normalized positive node is operator monotone in
its true finite PSD input. No simultaneous eigenbasis is assumed. -/
theorem nodeInputOrder (n : Nat) (S T : Mat) (a : Rat) (ha : 0<a)
    (hs : Sym n S) (ht : Sym n T) (hps : PSD n S) (hpt : PSD n T)
    (h : Loewner n S T) : Loewner n (node n S a) (node n T a) := by
  have hN : Loewner n (normNode S a) (normNode T a) := by
    intro x
    rw [nodeMatrixQuad,nodeMatrixQuad]
    have hh:=Rat.mul_le_mul_of_nonneg_left (h x) (invRatNonneg a ha)
    grind
  have hi:=inverseLoewner n (normNode T a) (normNode S a) 1 1 (by decide) (by decide)
    (nodeSym n T a ht) (nodeSym n S a hs) (nodeCoercive n T a ha hpt) (nodeCoercive n S a ha hps) hN
  intro x
  unfold node nodeInv
  rw [quadSubMat,quadSubMat]
  have h1:=hi x
  grind

theorem rootNodeInputOrder (n : Nat) (S T : Mat) (delta : Rat) (k : Nat) (hd : 0<delta)
    (hs : Sym n S) (ht : Sym n T) (hps : PSD n S) (hpt : PSD n T)
    (h : Loewner n S T) : Loewner n (rootNode n S delta k) (rootNode n T delta k) := by
  unfold rootNode
  by_cases hk : k=0
  · simp [hk]
    intro x; exact Rat.le_refl
  · simp [hk]
    exact nodeInputOrder n S T _ (nodeScalePositive delta k hd hk) hs ht hps hpt h

theorem rootLowerInputOrder (m n : Nat) (S T : Mat) (delta c : Rat) (hd : 0<delta) (hc : 0≤c)
    (hs : Sym n S) (ht : Sym n T) (hps : PSD n S) (hpt : PSD n T)
    (h : Loewner n S T) : Loewner n (rootLower m n S delta c) (rootLower m n T delta c) := by
  unfold rootLower quadRight
  apply orderScale n _ _ c hc
  apply orderScale n _ _ delta (Rat.le_of_lt hd)
  apply orderSum
  intro k hk
  exact rootNodeInputOrder n S T delta _ hd hs ht hps hpt h

theorem rootUpperInputOrder (m n : Nat) (S T : Mat) (delta c : Rat) (hd : 0<delta) (hc : 0≤c)
    (hm : m≠0) (hs : Sym n S) (ht : Sym n T) (hps : PSD n S) (hpt : PSD n T)
    (h : Loewner n S T) : Loewner n (rootUpper m n S delta c) (rootUpper m n T delta c) := by
  unfold rootUpper quadLeft
  apply orderScale n _ _ c hc
  apply orderAdd
  · apply orderScale n _ _ delta (Rat.le_of_lt hd)
    apply orderSum
    intro k hk
    exact rootNodeInputOrder n S T delta _ hd hs ht hps hpt h
  · exact orderScale n S T _ (Rat.le_of_lt (tailFactorPositive m delta hm hd)) h

/-- The genuine finite root matrix of an enclosed unknown finite Gram
is itself enclosed by the actual computable rational endpoint matrices.
The spectral integral enclosure hypotheses are isolated in prior lemma. -/
theorem rootInputInterval (m n : Nat) (Slo S Shi : Mat) (pieces : Nat→Mat) (tail root : Mat)
    (delta cLo c cHi : Rat) (hd : 0<delta) (hm : m≠0)
    (hslo : Sym n Slo) (hs : Sym n S) (hshi : Sym n Shi)
    (hplo : PSD n Slo) (hp : PSD n S) (hphi : PSD n Shi)
    (hlo : Loewner n Slo S) (hhi : Loewner n S Shi)
    (hcLo : 0≤cLo) (hc1 : cLo≤c) (hc2 : c≤cHi)
    (hPieces : ∀ j<m, Loewner n (scaleMat delta (rootNode n S delta (j+1))) (pieces j) ∧
      Loewner n (pieces j) (scaleMat delta (rootNode n S delta j)))
    (hTail : PSD n tail) (hTBound : Loewner n tail (scaleMat (tailFactor m delta) S))
    (hRoot : ∀ x,quad n root x = c*(quad n (matrixSum m pieces) x+quad n tail x)) :
    Loewner n (rootLower m n Slo delta cLo) root ∧ Loewner n root (rootUpper m n Shi delta cHi) := by
  have h0:=rootIntervalEnclosure m n S pieces tail root delta cLo c cHi hd hs hp hcLo hc1 hc2 hPieces hTail hTBound hRoot
  exact ⟨orderTrans n _ _ _ (rootLowerInputOrder m n Slo S delta cLo hd hcLo hslo hs hplo hp hlo) h0.1,
    orderTrans n _ _ _ h0.2 (rootUpperInputOrder m n S Shi delta cHi hd (by grind) hm hs hshi hp hphi hhi)⟩

/-- Actual positive aggregate of all local roots and Gram terms, with
nonnegative stated physical weights. -/
def aggregate (m : Nat) (K : Nat→Mat) (w : Vec) : Mat := matrixSum m (fun j=>scaleMat (w j) (K j))

theorem aggregateOrder (m n : Nat) (A B : Nat→Mat) (w : Vec)
    (hw : ∀ j<m, 0≤w j) (h : ∀ j<m,Loewner n (A j) (B j)) :
    Loewner n (aggregate m A w) (aggregate m B w) := by
  unfold aggregate
  apply orderSum
  intro j hj
  exact orderScale n _ _ _ (hw j hj) (h j hj)

theorem aggregatePSD (m n : Nat) (A : Nat→Mat) (w : Vec)
    (hw : ∀ j<m,0≤w j) (h : ∀ j<m,PSD n (A j)) : PSD n (aggregate m A w) := by
  apply sumPSD
  intro j hj
  exact scalePSD n _ _ (hw j hj) (h j hj)

theorem aggregateSym (m n : Nat) (A : Nat→Mat) (w : Vec)
    (h : ∀ j<m,Sym n (A j)) : Sym n (aggregate m A w) := by
  apply sumSym
  intro j hj
  exact scaleSym n _ _ (h j hj)

/-- Actual normalized finite resolvent s(K+s)^−1. The original physical
aggregate is not changed by using this spectral comparison observable. -/
def normalizedResolvent (n : Nat) (K : Mat) (s : Rat) : Mat := inverse n (normNode K s)

theorem normalizedResolventOrder (n : Nat) (L K U : Mat) (s : Rat) (hs : 0<s)
    (hl : Sym n L) (hk : Sym n K) (hu : Sym n U) (hpl : PSD n L) (hpk : PSD n K) (hpu : PSD n U)
    (h1 : Loewner n L K) (h2 : Loewner n K U) :
    Loewner n (normalizedResolvent n U s) (normalizedResolvent n K s) ∧
      Loewner n (normalizedResolvent n K s) (normalizedResolvent n L s) := by
  constructor
  · intro x
    have h:=nodeInputOrder n K U s hs hk hu hpk hpu h2 x
    unfold node nodeInv at h
    rw [quadSubMat,quadSubMat] at h
    unfold normalizedResolvent
    grind
  · intro x
    have h:=nodeInputOrder n L K s hs hl hk hpl hpk h1 x
    unfold node nodeInv at h
    rw [quadSubMat,quadSubMat] at h
    unfold normalizedResolvent
    grind

/-- Full exact finite pipeline: positivity and genuine row/column root
intervals on the original aggregate give two-sided resolvent matrices.
The finite regular-sector compression is a restriction to any test x,
not a commuting assumption about the geometry projector. -/
theorem aggregateResolventInterval (m n : Nat) (L K U : Nat→Mat) (w : Vec) (s : Rat) (hs : 0<s)
    (hw : ∀ j<m,0≤w j)
    (hsl : ∀ j<m,Sym n (L j)) (hsk : ∀ j<m,Sym n (K j)) (hsu : ∀ j<m,Sym n (U j))
    (hpl : ∀ j<m,PSD n (L j)) (hpk : ∀ j<m,PSD n (K j)) (hpu : ∀ j<m,PSD n (U j))
    (hl : ∀ j<m,Loewner n (L j) (K j)) (hu : ∀ j<m,Loewner n (K j) (U j)) :
    Loewner n (normalizedResolvent n (aggregate m U w) s) (normalizedResolvent n (aggregate m K w) s) ∧
    Loewner n (normalizedResolvent n (aggregate m K w) s) (normalizedResolvent n (aggregate m L w) s) :=
  normalizedResolventOrder n _ _ _ s hs (aggregateSym m n L w hsl) (aggregateSym m n K w hsk)
    (aggregateSym m n U w hsu) (aggregatePSD m n L w hw hpl) (aggregatePSD m n K w hw hpk)
    (aggregatePSD m n U w hw hpu) (aggregateOrder m n L K w hw hl) (aggregateOrder m n K U w hw hu)

#print axioms nodeInputOrder
#print axioms rootInputInterval
#print axioms aggregateOrder
#print axioms aggregateResolventInterval
end LQG.Canonical.CubicDustAggregateFiniteInterval
