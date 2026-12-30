import LQG.Canonical.CubicDustMatrixQuadrature

/-! Certified finite positive fourth-root integration pipeline for the
original local volume-root audit. The two finite matrices below are
computed via the exact Schur solver, with rational mesh and prefactor.
The spectral integral comparison is explicitly an analytic input. -/
namespace LQG.Canonical.CubicDustRootIntervalPipeline
open LQG.Canonical.CubicDustFiniteAuditMatrix
open LQG.Canonical.CubicDustIntervalAuditMatrix
open LQG.Canonical.CubicDustFourthRootCertificate
open LQG.Canonical.CubicDustMatrixQuadrature

def nodeScale (delta : Rat) (k : Nat) : Rat := (delta*(k:Rat))^4

def rootNode (n : Nat) (S : Mat) (delta : Rat) (k : Nat) : Mat :=
  if k=0 then eye else node n S (nodeScale delta k)

theorem nodeScalePositive (delta : Rat) (k : Nat) (hd : 0<delta) (hk : k≠0) :
    0<nodeScale delta k := by
  have h1 : 0<(k:Rat) := Rat.natCast_pos.mpr (by omega)
  have h2:=Rat.mul_pos hd h1
  have h3:=Rat.mul_pos h2 h2
  have h4:=Rat.mul_pos h3 h3
  unfold nodeScale
  grind

theorem nodeScaleMonotone (delta : Rat) (k : Nat) (hd : 0<delta) :
    nodeScale delta k≤nodeScale delta (k+1) := by
  unfold nodeScale
  apply nodeFourthMonotone
  · exact Rat.mul_nonneg (Rat.le_of_lt hd) Rat.natCast_nonneg
  · apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt hd)
    exact Rat.natCast_le_natCast.mpr (by omega)

theorem rootNodePSD (n : Nat) (S : Mat) (delta : Rat) (k : Nat)
    (hd : 0<delta) (hm : Sym n S) (hp : PSD n S) : PSD n (rootNode n S delta k) := by
  unfold rootNode
  by_cases h : k=0
  · simp [h]
    intro x
    rw [eyeQuad]
    exact normSqPos n x
  · simp [h]
    exact nodePSD n S _ (nodeScalePositive delta k hd h) hm hp

theorem rootNodeDecrease (n : Nat) (S : Mat) (delta : Rat) (k : Nat)
    (hd : 0<delta) (hm : Sym n S) (hp : PSD n S) :
    Loewner n (rootNode n S delta (k+1)) (rootNode n S delta k) := by
  have h1 : k+1≠0 := by omega
  unfold rootNode
  simp only [h1,ite_false]
  by_cases h : k=0
  · simp [h]
    exact nodeContraction n S _ (nodeScalePositive delta 1 hd (by omega)) hm hp
  · simp [h]
    exact nodeDecrease n S _ _ (nodeScalePositive delta k hd h) (nodeScaleMonotone delta k hd) hm hp

theorem rootNodeContraction (n : Nat) (S : Mat) (delta : Rat) (k : Nat)
    (hd : 0<delta) (hm : Sym n S) (hp : PSD n S) :
    Loewner n (rootNode n S delta k) eye := by
  unfold rootNode
  by_cases h : k=0
  · simp [h]
    intro x; exact Rat.le_refl
  · simp [h]
    exact nodeContraction n S _ (nodeScalePositive delta k hd h) hm hp

theorem rootSumPositive (m n : Nat) (S : Mat) (delta : Rat) (hd : 0<delta)
    (hm : Sym n S) (hp : PSD n S) :
    PSD n (quadRight m (rootNode n S delta) delta) ∧
      PSD n (quadLeft m (rootNode n S delta) delta) := by
  constructor <;> intro x <;> simp only [quadRight,quadLeft] <;> rw [scaleQuad,matrixSumQuad] <;>
    apply Rat.mul_nonneg (Rat.le_of_lt hd) <;> apply rsNonneg <;> intro j hj <;>
    exact rootNodePSD n S delta _ hd hm hp x

theorem rootQuadratureOrder (m n : Nat) (S : Mat) (delta : Rat) (hd : 0<delta)
    (hm : Sym n S) (hp : PSD n S) :
    Loewner n (quadRight m (rootNode n S delta) delta) (quadLeft m (rootNode n S delta) delta) := by
  intro x
  unfold quadRight quadLeft
  rw [scaleQuad,scaleQuad,matrixSumQuad,matrixSumQuad]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt hd)
  apply rsMono
  intro j hj
  exact rootNodeDecrease n S delta j hd hm hp x

theorem rootQuadratureWidth (m n : Nat) (S : Mat) (delta : Rat) (hd : 0<delta)
    (hm : Sym n S) (hp : PSD n S) :
    Loewner n (matSub (quadLeft m (rootNode n S delta) delta)
      (quadRight m (rootNode n S delta) delta)) (scaleMat delta eye) :=
  matrixQuadratureWidth m n _ delta (Rat.le_of_lt hd)
    (rootNodeContraction n S delta 0 hd hm hp) (rootNodePSD n S delta m hd hm hp)

/-- Rational upper bound on ∫_b^∞ S/u⁴ du, b=mδ>0. -/
def tailFactor (m : Nat) (delta : Rat) : Rat := 1/(3*(delta*(m:Rat))^3)

theorem tailFactorPositive (m : Nat) (delta : Rat) (hm : m≠0) (hd : 0<delta) :
    0<tailFactor m delta := by
  have h1 : 0<(m:Rat) := Rat.natCast_pos.mpr (by omega)
  have h2:=Rat.mul_pos hd h1
  have h3:=Rat.mul_pos (Rat.mul_pos h2 h2) h2
  have h4:=Rat.mul_pos (show (0:Rat)<3 from by decide) h3
  have h5:=Rat.inv_pos.mpr h4
  unfold tailFactor
  grind

def rootLower (m n : Nat) (S : Mat) (delta cLo : Rat) : Mat :=
  scaleMat cLo (quadRight m (rootNode n S delta) delta)

def rootUpper (m n : Nat) (S : Mat) (delta cHi : Rat) : Mat :=
  scaleMat cHi (matAdd (quadLeft m (rootNode n S delta) delta) (scaleMat (tailFactor m delta) S))

/-- Abstract exact integration pieces (at rational quadratic forms) can
be bridged without a guessed spectrum or discretized eigensystem. For an
actual real matrix use the identical inequality via the real embedding.
The hypotheses encode only the analytic integral and prefactor bounds. -/
theorem rootIntervalEnclosure (m n : Nat) (S : Mat) (pieces : Nat→Mat) (tail root : Mat)
    (delta cLo c cHi : Rat) (hd : 0<delta) (hm : Sym n S) (hp : PSD n S)
    (hcLo : 0≤cLo) (hc1 : cLo≤c) (hc2 : c≤cHi)
    (hPieces : ∀ j<m, Loewner n (scaleMat delta (rootNode n S delta (j+1))) (pieces j) ∧
      Loewner n (pieces j) (scaleMat delta (rootNode n S delta j)))
    (hTail : PSD n tail) (hTBound : Loewner n tail (scaleMat (tailFactor m delta) S))
    (hRoot : ∀ x,quad n root x = c*(quad n (matrixSum m pieces) x+quad n tail x)) :
    Loewner n (rootLower m n S delta cLo) root ∧ Loewner n root (rootUpper m n S delta cHi) := by
  have hQuad:=matrixQuadratureEnclosure m n _ pieces delta hPieces
  have hP:=rootSumPositive m n S delta hd hm hp
  have hc : 0≤c := by grind
  constructor
  · intro x
    unfold rootLower
    rw [scaleQuad,hRoot]
    have h:=hQuad.1 x
    have ha:=hP.1 x
    have ht:=hTail x
    have h1:=Rat.mul_le_mul_of_nonneg_right hc1 ha
    have h2:=Rat.mul_le_mul_of_nonneg_left (show quad n (quadRight m (rootNode n S delta) delta) x≤
        quad n (matrixSum m pieces) x+quad n tail x from by grind) hc
    exact Rat.le_trans h1 h2
  · intro x
    unfold rootUpper
    rw [scaleQuad,quadAdd,hRoot]
    have h:=hQuad.2 x
    have ha:=hQuad.1 x
    have hpa:=hP.1 x
    have ht:=hTail x
    have htu:=hTBound x
    have h1:=Rat.mul_le_mul_of_nonneg_left (show quad n (matrixSum m pieces) x+quad n tail x≤
        quad n (quadLeft m (rootNode n S delta) delta) x+quad n (scaleMat (tailFactor m delta) S) x from by grind) hc
    have h2:=Rat.mul_le_mul_of_nonneg_right hc2 (show 0≤quad n (quadLeft m (rootNode n S delta) delta) x+
      quad n (scaleMat (tailFactor m delta) S) x from by grind)
    exact Rat.le_trans h1 h2

/-- Width of the complete positive fourth-root interval can be bounded
by cHi δ I+(cHi−cLo) b I+cHi S/(3 b³). No independent error for every exact
node, no fictitious shell convergence, and no analytically hidden norm. -/
theorem rootIntervalWidth (m n : Nat) (S : Mat) (delta cLo cHi : Rat) (hd : 0<delta)
    (hm : Sym n S) (hp : PSD n S) (hcLo : 0≤cLo) (hc : cLo≤cHi) :
    Loewner n (matSub (rootUpper m n S delta cHi) (rootLower m n S delta cLo))
      (matAdd (scaleMat (cHi*delta+(cHi-cLo)*(m:Rat)*delta) eye)
      (scaleMat (cHi*tailFactor m delta) S)) := by
  intro x
  unfold rootUpper rootLower
  rw [quadSubMat,scaleQuad,scaleQuad,quadAdd,scaleQuad,quadAdd,scaleQuad,scaleQuad,eyeQuad]
  have hW:=rootQuadratureWidth m n S delta hd hm hp x
  rw [quadSubMat,scaleQuad,eyeQuad] at hW
  have hR : quad n (quadRight m (rootNode n S delta) delta) x ≤ delta*((m:Rat)*dot n x x) := by
    unfold quadRight
    rw [scaleQuad,matrixSumQuad]
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt hd)
    have h := rsMono m (fun j=>quad n (rootNode n S delta (j+1)) x) (fun _=>dot n x x) (fun j hj=>by
      have h0:=rootNodeContraction n S delta (j+1) hd hm hp x
      rw [eyeQuad] at h0
      exact h0)
    have csum (k : Nat) (z : Rat) : rs k (fun _=>z)=(k:Rat)*z := by
      induction k with
      | zero => simp [rs]
      | succ j ih =>
        rw [show rs (j+1) (fun _=>z)=rs j (fun _=>z)+z from rfl,ih]
        simp only [Rat.natCast_add,Rat.natCast_ofNat]
        grind
    have hC:=csum m (dot n x x)
    rw [hC] at h
    exact h
  have h1:=Rat.mul_le_mul_of_nonneg_left hW (show 0≤cHi from by grind)
  have h2:=Rat.mul_le_mul_of_nonneg_left hR (show 0≤cHi-cLo from by grind)
  grind

#print axioms nodeScalePositive
#print axioms nodeScaleMonotone
#print axioms rootNodePSD
#print axioms rootNodeDecrease
#print axioms rootQuadratureOrder
#print axioms rootQuadratureWidth
#print axioms rootIntervalEnclosure
#print axioms rootIntervalWidth
end LQG.Canonical.CubicDustRootIntervalPipeline
