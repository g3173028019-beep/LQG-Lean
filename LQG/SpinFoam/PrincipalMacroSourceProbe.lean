import LQG.SpinFoam.PrincipalSpectralFrame

/-! Finite mathematical nucleus of the actual macro spin-block source
test and full unmeasured Abel spectral diagnostic. The actual pressure
eigenprojector, operator square root, dilation measure and spectral
decomposition in Hilbert space are separate analytical premises.
No source-free occupation of the selected block is assumed here. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Rayleigh comparison on a supplied principal subspace: A is the
actual component map of its basis into the chosen physical block.
The maxima are premises of the finite-dimensional variational step. -/
theorem source_principal_compression_bounds {m n : Nat}
    (A : Fin m→Fin n→K) (B : (Fin m→K)→K) (c C eta d : K)
    (hc : 0≤c) (hC : 0≤C)
    (hB : ∀x,c*normSq x≤B x ∧ B x≤C*normSq x)
    (hEta : ∀v,normSq v=1→normSq (analysis A v)≤eta)
    (hD : ∀v,normSq v=1→B (analysis A v)≤d)
    (e : Fin n→K) (he : normSq e=1) (hemax : normSq (analysis A e)=eta)
    (f : Fin n→K) (hf : normSq f=1) (hfmax : B (analysis A f)=d) :
    c*eta≤d ∧ d≤C*eta := by
  have x: c*normSq (analysis A e)≤B (analysis A e):=(hB _).1
  have y:=hD e he
  rw [hemax] at x
  have z : B (analysis A f)≤C*normSq (analysis A f):=(hB _).2
  have w:=OrderedRing.mul_le_mul_of_nonneg_left (hEta f hf) hC
  rw [hfmax] at z
  constructor <;> grind

/-- No occupancy of a source block gives an actual pressure plateau:
all forms at unit vectors are bounded by rho even after adding tB. -/
theorem no_occupancy_plateau {X : Type} (unit : X→Prop)
    (T B qMass : X→K) (rho gap M t : K)
    (ht : 0≤t) (hgap : t*M≤gap)
    (hT : ∀x,unit x→T x≤rho-gap*qMass x)
    (hB : ∀x,unit x→B x≤M*qMass x)
    (hq : ∀x,unit x→0≤qMass x)
    (e : X) (he : unit e) (hTe : T e=rho) (hBe : B e=0) :
    (∀x,unit x→T x+t*B x≤rho) ∧ T e+t*B e=rho := by
  constructor
  · intro x hx
    have h1:=hT x hx
    have h2:=OrderedRing.mul_le_mul_of_nonneg_left (hB x hx) ht
    have h3:=OrderedRing.mul_le_mul_of_nonneg_right hgap (hq x hx)
    grind
  · rw [hTe,hBe]
    grind only

/-- An occupied positive principal direction forces strict increase
at every positive weighting of the genuine positive source term. -/
theorem occupied_source_increases {X : Type} (unit : X→Prop)
    (T B : X→K) (rho t : K) (ht : 0<t)
    (e : X) (he : unit e) (hTe : T e=rho) (hBe : 0<B e) :
    ∃x,unit x ∧ rho<T x+t*B x := by
  refine ⟨e,he,?_⟩
  have h:=OrderedRing.mul_pos ht hBe
  rw [hTe]
  grind

/-- A strict source-induced positive-edge shift proves actual block
weight for that (possibly perturbed) eigenstate. -/
theorem source_induced_weight (rho lam t M mass Tval Bval : K)
    (ht : 0<t) (hM : 0<M)
    (hT : Tval≤rho) (hB : Bval≤M*mass)
    (hEig : lam=Tval+t*Bval) (hshift : rho<lam) :
    0<mass ∧ (lam-rho)/(t*M)≤mass := by
  have tm:0<t*M := OrderedRing.mul_pos ht hM
  have tm0:0≤t*M := Preorder.le_of_lt tm
  have b:=OrderedRing.mul_le_mul_of_nonneg_left hB (Preorder.le_of_lt ht)
  have x : lam-rho≤(t*M)*mass := by grind
  have p : 0<mass := by
    by_cases hm:0<mass
    · exact hm
    · have hm0:mass≤0 := by grind
      have e:=OrderedRing.mul_le_mul_of_nonneg_left hm0 tm0
      rw [Semiring.mul_zero] at e
      grind
  have hi:0<(t*M)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr tm
  have ne:t*M≠0 := by grind
  have eq:(t*M)*(t*M)⁻¹=1 := Field.mul_inv_cancel ne
  have bound:=OrderedRing.mul_le_mul_of_nonneg_right x (Preorder.le_of_lt hi)
  rw [Field.div_eq_mul_inv]
  constructor <;> grind only

/-- Actual finite Birman--Schwinger whitening identity. C denotes a
faithful energy square-root map with a supplied two-sided inverse;
D is the physical positive source analysis map. -/
theorem whitened_source_condition {m n : Nat}
    (C L : Fin n→Fin n→K) (D : Fin m→Fin n→K) (t : K)
    (hLC : ∀x,analysis L (analysis C x)=x)
    (hCL : ∀x,analysis C (analysis L x)=x) :
    (∀x,t*normSq (analysis D x)≤normSq (analysis C x)) ↔
      ∀y,t*normSq (analysis (composeRows D L) y)≤normSq y := by
  constructor
  · intro h y
    have e:=h (analysis L y)
    rw [hCL y] at e
    simpa only [compose_analysis] using e
  · intro h x
    have e:=h (analysis C x)
    rw [compose_analysis,hLC x] at e
    exact e

/-- The ordinary Abel resolvent multiplier tends to the true positive
spectral projector, with an explicit upper bound off its gap. -/
def abelFactor (z l : K) : K := (1-z)/(1-z*l)

theorem abel_factor_at_top (z : K) (hz : z<1) :
    abelFactor z 1=1 := by
  unfold abelFactor
  have ne:1-z≠0 := by grind
  have e:(1-z)*(1-z)⁻¹=1 := Field.mul_inv_cancel ne
  rw [Field.div_eq_mul_inv]
  grind only

theorem abel_factor_off_top (z l delta : K)
    (hz0 : 0≤z) (hz1 : z<1) (hd : 0<delta) (hl : l≤1-delta) :
    0≤abelFactor z l ∧ abelFactor z l≤abelFactor z (1-delta) := by
  unfold abelFactor
  have h1:=OrderedRing.mul_le_mul_of_nonneg_left hl hz0
  have d1 : 0<1-z*(1-delta) := by
    have e:=OrderedRing.mul_nonneg hz0 (Preorder.le_of_lt hd)
    grind
  have d2 : 0<1-z*l := by grind
  have hd12 : 1-z*(1-delta)≤1-z*l := by grind
  let a:=1-z*(1-delta)
  let b:=1-z*l
  have pa : 0<a := d1
  have pb : 0<b := d2
  have aa : a≠0 := by grind
  have bb : b≠0 := by grind
  have ia:0<a⁻¹:=Field.IsOrdered.inv_pos_iff.mpr pa
  have ib:0<b⁻¹:=Field.IsOrdered.inv_pos_iff.mpr pb
  have aI:a*a⁻¹=1:=Field.mul_inv_cancel aa
  have bI:b*b⁻¹=1:=Field.mul_inv_cancel bb
  have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hd12
       (OrderedRing.mul_nonneg (Preorder.le_of_lt ia) (Preorder.le_of_lt ib))
  change a*(a⁻¹*b⁻¹)≤b*(a⁻¹*b⁻¹) at hmul
  have ie:b⁻¹≤a⁻¹ := by grind only
  have n0:0≤1-z := by grind
  have p:=OrderedRing.mul_nonneg n0 (Preorder.le_of_lt ib)
  have e:=OrderedRing.mul_le_mul_of_nonneg_left ie n0
  change 0≤(1-z)/b ∧ (1-z)/b≤(1-z)/a
  simp only [Field.div_eq_mul_inv]
  exact ⟨p,e⟩

#print axioms source_principal_compression_bounds
#print axioms no_occupancy_plateau
#print axioms source_induced_weight
#print axioms whitened_source_condition
#print axioms abel_factor_off_top
end LQG.SpinFoam.PrincipalGramAlgebra
