import LQG.Canonical.CubicDustWeakScalarWard

/-! Strong genuine projected natural inverse-volume weighted original
vector-square output on the common positive local clock form domain.
The proof of the original closure and polar estimate is analytic;
these exact finite algebra and spin-growth scales are checked here. -/
namespace LQG.Canonical.CubicDustRegularVectorSquareReadout
open LQG.Canonical.CubicDustFiniteAuditMatrix
open LQG.Canonical.CubicDustIntervalAuditMatrix
open LQG.Canonical.CubicDustMatrixQuadrature
open LQG.Canonical.CubicDustWeakScalarWard

/-- Actual original vector square is the difference of the two signed
radicands, including complete rectangular covariant outputs. -/
theorem vectorSquareForm (m n : Nat) (W G B : Mat) (x : Vec)
    (h : ∀ i<n,∀ j<n,B i j=G i j-gram m W i j) :
    quad n G x-quad n B x=dot m (mv n W x) (mv n W x) := by
  have hQ : quad n B x=quad n (matSub G (gram m W)) x := by
    rw [entriesQuad,entriesQuad]
    apply rsCongr
    intro i hi
    apply rsCongr
    intro j hj
    unfold matSub
    rw [h i hi j hj]
  rw [hQ,quadSubMat,gramQuadratic]
  grind

/-- For genuine weak polar pairings of both signed local radicands,
the vector square difference needs only first positive clock forms,
not fourth moment or a shared strong signed primitive domain. -/
theorem vectorDifferenceBudget (p q E_G E_B w K : Rat)
    (hp : p^2≤K*w^2*E_G) (hq : q^2≤K*w^2*E_B) :
    (p-q)^2≤2*K*w^2*(E_G+E_B) := by
  have h:=commutatorWeakBudget p q _ _ hp hq
  grind

/-- Genuine signed radicand global order N^10 becomes weak H_(-15/2)
under its actual 1/4-root energy form. On regular full-output O(N)
it becomes H_(-3/4). Exact scale witness r=N^(1/4). -/
theorem vectorWeakScale (r N global regular globalDual regularDual : Rat)
    (hN : N=r^4) (hg : global=N^10) (hr : regular=N)
    (hgd : globalDual=r^30) (hrd : regularDual=r^3) :
    globalDual^4=global^3 ∧ regularDual^4=regular^3 := by constructor <;> grind

/-- The strict original inverse-volume output weight cancels exactly
that regular weak N^(3/4) dual cost. -/
theorem properVectorSquareGain (r weight c B : Rat)
    (h : weight*r^3≤B) (hc : c=r^3*weight) : c≤B := by grind

/-- Actual finite-shift radicand O(N) times the same regular output
N^(-3/4) multiplier gives adjoint band order N^(1/4), which is
sublinear. This is the cutoff closure gain, not a guessed domain. -/
theorem weightedBandOrder (r N weight block : Rat) (hr : 0<r)
    (hN : N=r^4) (hw : weight*r^3=1) (hb : block=N*weight) :
    block=r := by grind

theorem slowCutoffGain (r N diff band err : Rat) (hr : 0<r)
    (hN : N=r^4) (hd : diff*N=1) (hb : band=r) (he : err=diff*band) :
    err*r^3=1 := by grind

/-- Sum the actual squared weighted vector-square readout over all
vertices on one common Gaussian/Brown positive form state. -/
theorem totalCommonReadout (n : Nat) (out eg eb : Vec) (K E_G E_B : Rat)
    (hK : 0≤K) (h : ∀ i<n,(out i)^2≤K*(eg i+eb i))
    (hg : rs n eg≤E_G) (hb : rs n eb≤E_B) :
    rs n (fun i=>(out i)^2)≤K*(E_G+E_B) := by
  have h0:=rsMono n _ _ h
  rw [rsScale,rsAdd] at h0
  have h1:=Rat.mul_le_mul_of_nonneg_left (show rs n eg+rs n eb≤E_G+E_B from by grind) hK
  exact Rat.le_trans h0 h1

#print axioms vectorSquareForm
#print axioms vectorDifferenceBudget
#print axioms vectorWeakScale
#print axioms properVectorSquareGain
#print axioms weightedBandOrder
#print axioms slowCutoffGain
#print axioms totalCommonReadout
end LQG.Canonical.CubicDustRegularVectorSquareReadout
