import LQG.Kinematics.RepairHeronMatrixGap
import LQG.Kinematics.RepairHalfRateNormEquivalence
import LQG.Kinematics.DiagonalFluxDomain

/-! The original sharp positive-band proper rate in the standard four-ray
recoupled magnetic coordinates of the previous analytic proof.
Any number of original finite history/multiplicity sectors may occur:
the Hilbert direct sum is not spin or graph-depth truncated. Each
local spectral weight is the concrete Heron AL volume, with its proven
nonzero gap. The physical density has the exact right sqrt(V) wing.
A chosen compatible self-adjoint extension and its compact positive
spectral band supply the standard bounded positive frequency restriction
K; no zero-volume orthogonality or compression injectivity is assumed.
The raw-magnetic-to-Heron representation and construction of the full
original graph-changing H' are distinct source-level interfaces. -/
noncomputable section
namespace LQG.Kinematics.HeronPhysicalBand
open LQG.Geometry.FourSpinLabelGap
open LQG.Kinematics.HeronMatrixGap
open LQG.Kinematics.Diagonal
open LQG.Kinematics.HilbertGraphInverse
open scoped InnerProductSpace LinearPMap

structure Cut where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  admissible : Admissible a b c d

def Cut.dimension (s : Cut) : ℕ := width s.a s.b s.c s.d + 1

variable {Hist : Type*} (cut : Hist → Cut)

abbrev Index := (s : Hist) × Fin ((cut s).dimension)
abbrev Space := lp (fun _ : Index cut => ℂ) 2

def b : HilbertBasis (Index cut) ℂ (Space cut) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

def volumeWeight (ν : ℝ) (i : Index cut) : ℝ :=
  heronVolumeWeight ν (cut i.1).a (cut i.1).b (cut i.1).c (cut i.1).d
    (cut i.1).admissible i.2

theorem volume_weight_gap (ν : ℝ) (hν : 0 < ν) (i : Index cut) :
    volumeWeight cut ν i = 0 ∨ ν/4 ≤ volumeWeight cut ν i :=
  heronVolume_positive_gap ν hν _ _ _ _ _ _

def quarterWeight (ν : ℝ) (i : Index cut) : ℝ :=
  (Real.sqrt (Real.sqrt (volumeWeight cut ν i)))⁻¹

def quarterBound (ν : ℝ) : ℝ := (Real.sqrt (Real.sqrt (ν/4)))⁻¹

theorem quarter_nonneg (ν : ℝ) (i : Index cut) : 0 ≤ quarterWeight cut ν i :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem quarter_bound (ν : ℝ) (hν : 0 < ν) (i : Index cut) :
    quarterWeight cut ν i ≤ quarterBound ν := by
  rcases volume_weight_gap cut ν hν i with h | h
  · rw [quarterWeight,h,Real.sqrt_zero,Real.sqrt_zero,inv_zero]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · have hp : 0 < Real.sqrt (Real.sqrt (ν/4)) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hh := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
    exact (inv_le_inv₀ (hp.trans_le hh) hp).2 hh

theorem volumeWeight_nonneg (ν : ℝ) (hν : 0 < ν) (i : Index cut) :
    0 ≤ volumeWeight cut ν i := by
  rcases volume_weight_gap cut ν hν i with h|h
  · simp [h]
  · exact (by positivity : 0 ≤ ν/4).trans h

def volume (ν : ℝ) : Space cut →ₗ.[ℂ] Space cut :=
  op (b cut) (volumeWeight cut ν)

theorem volume_selfadjoint (ν : ℝ) : IsSelfAdjoint (volume cut ν) :=
  selfAdjoint _ _

def quarterApply (ν : ℝ) (hν : 0 < ν) (x : Space cut) : Space cut := by
  refine ⟨fun i => (quarterWeight cut ν i : ℂ)*x i,?_⟩
  apply (x.memℓp'.norm.const_mul (quarterBound ν)).mono
  intro i
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (quarter_nonneg cut ν i)]
  exact mul_le_mul_of_nonneg_right (quarter_bound cut ν hν i) (norm_nonneg _)

@[simp] theorem quarterApply_coord (ν : ℝ) (hν : 0 < ν) (x : Space cut) (i : Index cut) :
    quarterApply cut ν hν x i = (quarterWeight cut ν i : ℂ)*x i := rfl

def quarterLinear (ν : ℝ) (hν : 0 < ν) : Space cut →ₗ[ℂ] Space cut where
  toFun := quarterApply cut ν hν
  map_add' x y := by
    ext i
    change (quarterWeight cut ν i : ℂ)*(x i+y i) = _ 
    simp [quarterApply_coord,mul_add]
  map_smul' c x := by
    ext i
    change (quarterWeight cut ν i : ℂ)*(c*x i) = _
    simp [quarterApply_coord,mul_left_comm]

theorem quarter_norm (ν : ℝ) (hν : 0 < ν) (x : Space cut) :
    ‖quarterLinear cut ν hν x‖ ≤ quarterBound ν*‖x‖ := by
  have hB : 0 ≤ quarterBound ν := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h : ‖quarterApply cut ν hν x‖ ≤ ‖(quarterBound ν : ℝ) • x‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖(quarterWeight cut ν i : ℂ)*x i‖ ≤ ‖(quarterBound ν:ℝ) • x i‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (quarter_nonneg cut ν i),
      norm_smul,Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (quarter_bound cut ν hν i) (norm_nonneg _)
  change ‖quarterApply cut ν hν x‖ ≤ quarterBound ν*‖x‖
  simpa only [norm_smul,Real.norm_of_nonneg hB] using h

def Dquarter (ν : ℝ) (hν : 0 < ν) : Space cut →L[ℂ] Space cut :=
  (quarterLinear cut ν hν).mkContinuous (quarterBound ν) (quarter_norm cut ν hν)

theorem Dquarter_matches (ν : ℝ) (hν : 0 < ν) (x : Space cut) :
    Matches (b cut) (quarterWeight cut ν) x (Dquarter cut ν hν x) := by
  intro i
  rw [← (b cut).repr_apply_apply,← (b cut).repr_apply_apply]
  rfl

theorem Dquarter_symmetric (ν : ℝ) (hν : 0 < ν) : Symmetric (Dquarter cut ν hν) := by
  let T := op (b cut) (quarterWeight cut ν)
  intro x y
  let x' : T.domain := ⟨x,⟨_,Dquarter_matches cut ν hν x⟩⟩
  let y' : T.domain := ⟨y,⟨_,Dquarter_matches cut ν hν y⟩⟩
  have hx : T x'=Dquarter cut ν hν x :=
    unique _ _ (coefficients _ _ x') (Dquarter_matches cut ν hν x)
  have hy : T y'=Dquarter cut ν hν y :=
    unique _ _ (coefficients _ _ y') (Dquarter_matches cut ν hν y)
  have hh := formal (b cut) (quarterWeight cut ν) x' y'
  change inner ℂ (T x') y = inner ℂ x (T y') at hh
  rwa [hx,hy] at hh

def Dhalf (ν : ℝ) (hν : 0 < ν) : Space cut →L[ℂ] Space cut :=
  (Dquarter cut ν hν).comp (Dquarter cut ν hν)

/-- Dhalf is actually V^{-1/2}, with zero pseudoinverse at V=0. -/
theorem Dhalf_matches (ν : ℝ) (hν : 0 < ν) (x : Space cut) :
    Matches (b cut) (fun i => (Real.sqrt (volumeWeight cut ν i))⁻¹)
      x (Dhalf cut ν hν x) := by
  intro i
  change inner ℂ (b cut i) (Dquarter cut ν hν (Dquarter cut ν hν x)) = _
  rw [Dquarter_matches cut ν hν _,Dquarter_matches cut ν hν _,← mul_assoc,
    ← Complex.ofReal_mul,quarterWeight,← mul_inv,Real.mul_self_sqrt (Real.sqrt_nonneg _)]

/-- Concrete original right sqrt(V) wing and density on the finite
recoupled history core. The unsandwiched source H' must already be
constructed on that core; the zero-column consequence follows for it
without any additional assumption. -/
def finiteCore : Submodule ℂ (Space cut) := Submodule.span ℂ (Set.range (b cut))

def finiteBasis : Module.Basis (Index cut) ℂ (finiteCore cut) :=
  Module.Basis.span (b cut).orthonormal.linearIndependent

@[simp] theorem finiteBasis_coe (i : Index cut) :
    ((finiteBasis cut i : finiteCore cut):Space cut)=b cut i := Module.Basis.coe_span_apply _ _

def wing (ν : ℝ) : finiteCore cut →ₗ[ℂ] finiteCore cut :=
  (finiteBasis cut).constr ℂ (fun i => (Real.sqrt (volumeWeight cut ν i) : ℂ) • finiteBasis cut i)

def densityCore (ν : ℝ) (B : finiteCore cut →ₗ[ℂ] finiteCore cut) :
    Space cut →ₗ.[ℂ] Space cut where
  domain := finiteCore cut
  toFun := (-2:ℂ) • ((finiteCore cut).subtype.comp ((wing cut ν).comp (B.comp (wing cut ν))))

theorem density_zero_mode (ν : ℝ) (B : finiteCore cut →ₗ[ℂ] finiteCore cut)
    (i : Index cut) (hi : volumeWeight cut ν i=0) :
    (b cut i,0) ∈ (densityCore cut ν B).graph := by
  let z := finiteBasis cut i
  have hz : wing cut ν z=0 := by
    change (finiteBasis cut).constr ℂ _ (finiteBasis cut i)=0
    rw [Module.Basis.constr_basis,hi,Real.sqrt_zero,Complex.ofReal_zero,zero_smul]
  have h := (densityCore cut ν B).mem_graph z
  change (z.val,(-2:ℂ) • (wing cut ν (B (wing cut ν z))).val) ∈ _ at h
  rw [hz,map_zero,map_zero,Submodule.coe_zero,smul_zero,show z.val=b cut i from finiteBasis_coe cut i] at h
  exact h

variable {S : Submodule ℂ (Space cut)} [CompleteSpace S]

/-- Standard compact positive spectral restriction of a chosen compatible
self-adjoint original density extension. K is its positive square-root
restriction, with the actual spectral bounds and exact squared-action
identity; no zero-kernel or inverse-rate hypothesis is included. -/
structure PositiveBand (Θ : Space cut →ₗ.[ℂ] Space cut) (S : Submodule ℂ (Space cut)) where
  K : S →L[ℂ] S
  m : ℝ
  M : ℝ
  hm : 0 < m
  hM : 0 ≤ M
  hs : Symmetric K
  lo : ∀ x : S, m*‖x‖^2 ≤ (inner ℂ x (K x)).re
  hi : ∀ x : S, (inner ℂ x (K x)).re ≤ M*‖x‖^2
  inDomain : ∀ x : S, (x : Space cut) ∈ Θ.domain
  square : ∀ x : S, Θ ⟨x.val,inDomain x⟩ = (K (K x) : Space cut)

/-- The full sharp positive band is orthogonal to every actual zero-volume
mode because the right wing annihilates it and the original density
extension is self-adjoint. -/
theorem band_zero_orthogonal (ν : ℝ) (B : finiteCore cut →ₗ[ℂ] finiteCore cut)
    (Θ : Space cut →ₗ.[ℂ] Space cut) (hΘ : IsSelfAdjoint Θ)
    (hx : densityCore cut ν B ≤ Θ) (P : PositiveBand cut Θ S)
    (x : S) (i : Index cut) (hi : volumeWeight cut ν i=0) :
    inner ℂ (b cut i) (x : Space cut)=0 := by
  have hzero := (LinearPMap.le_graph_iff.mpr hx) (density_zero_mode cut ν B i hi)
  obtain ⟨z,hz,hz0⟩ := Θ.mem_graph_iff.mp hzero
  change (z:Space cut)=b cut i at hz
  change Θ z=0 at hz0
  have hsym : Θ.IsFormalAdjoint Θ := by
    have hh := LinearPMap.adjoint_isFormalAdjoint hΘ.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hΘ] at hh
    exact hh
  have hrow (y : S) : inner ℂ (b cut i) (P.K (P.K y) : Space cut)=0 := by
    have hf := hsym z ⟨y.val,P.inDomain y⟩
    rw [hz0,hz,inner_zero_left] at hf
    rw [← P.square y]
    exact hf.symm
  have hk : Function.Injective P.K := injective_of_coercive P.K P.m P.hm P.lo
  let W := P.K.comp P.K
  have hw : Symmetric W := by
    intro x y
    change inner ℂ (P.K (P.K x)) y = inner ℂ x (P.K (P.K y))
    rw [P.hs,P.hs]
  have hd := dense_range W hw (hk.comp hk)
  exact hd.induction_on (p := fun u : S => inner ℂ (b cut i) (u:Space cut)=0) x
    (isClosed_eq ((continuous_const.inner continuous_id).comp continuous_subtype_val) continuous_const)
    hrow

/-- Actual compression C=P V^{-1/2} P on the sharp compact positive band. -/
def compression (ν : ℝ) (hν : 0 < ν) (S : Submodule ℂ (Space cut)) [CompleteSpace S] :
    S →L[ℂ] S :=
  S.orthogonalProjectionOnto.comp ((Dhalf cut ν hν).comp S.subtypeL)

theorem compression_form (ν : ℝ) (hν : 0 < ν) (x : S) :
    inner ℂ x (compression cut ν hν S x) =
      inner ℂ (Dquarter cut ν hν (x:Space cut)) (Dquarter cut ν hν (x:Space cut)) := by
  change inner ℂ x (S.orthogonalProjectionOnto
    (Dquarter cut ν hν (Dquarter cut ν hν (x:Space cut)))) = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,← Dquarter_symmetric cut ν hν]

theorem compression_symmetric (ν : ℝ) (hν : 0 < ν) :
    Symmetric (compression cut ν hν S) := by
  intro x y
  change inner ℂ (S.orthogonalProjectionOnto
    (Dquarter cut ν hν (Dquarter cut ν hν (x:Space cut)))) y =
    inner ℂ x (S.orthogonalProjectionOnto
    (Dquarter cut ν hν (Dquarter cut ν hν (y:Space cut))))
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Dquarter_symmetric cut ν hν,Dquarter_symmetric cut ν hν]

theorem compression_injective (ν : ℝ) (hν : 0 < ν) (B : finiteCore cut →ₗ[ℂ] finiteCore cut)
    (Θ : Space cut →ₗ.[ℂ] Space cut) (hΘ : IsSelfAdjoint Θ)
    (hx : densityCore cut ν B ≤ Θ) (P : PositiveBand cut Θ S) :
    Function.Injective (compression cut ν hν S) := by
  have hker (x : S) (hz : compression cut ν hν S x=0) : x=0 := by
    have hq := compression_form cut ν hν x
    rw [hz,inner_zero_right] at hq
    have hd : Dquarter cut ν hν (x:Space cut)=0 := inner_self_eq_zero.mp hq.symm
    apply Subtype.ext
    apply (b cut).repr.injective
    ext i
    change (b cut).repr (x:Space cut) i=0
    by_cases hi : volumeWeight cut ν i=0
    · rw [(b cut).repr_apply_apply]
      exact band_zero_orthogonal cut ν B Θ hΘ hx P x i hi
    · have hh := Dquarter_matches cut ν hν (x:Space cut) i
      rw [hd,inner_zero_right] at hh
      have hn : 0 < volumeWeight cut ν i :=
        lt_of_le_of_ne (volumeWeight_nonneg cut ν hν i) (Ne.symm hi)
      have hq0 : quarterWeight cut ν i ≠ 0 :=
        ne_of_gt (inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn)))
      rw [(b cut).repr_apply_apply]
      exact (mul_eq_zero.mp hh.symm).resolve_left (by exact_mod_cast hq0)
  intro x y he
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub,he,sub_self]

/-- Original true instantaneous proper-rate operator R=(CKC)^-1.
This is an actual unbounded positive self-adjoint operator on the band,
not a finite-volume clamped matrix. -/
def rate (ν : ℝ) (hν : 0 < ν) {Θ : Space cut →ₗ.[ℂ] Space cut}
    (P : PositiveBand cut Θ S) : S →ₗ.[ℂ] S :=
  inverseOp (sandwich (compression cut ν hν S) P.K)

theorem rate_isSelfAdjoint (ν : ℝ) (hν : 0 < ν) (B : finiteCore cut →ₗ[ℂ] finiteCore cut)
    (Θ : Space cut →ₗ.[ℂ] Space cut) (hΘ : IsSelfAdjoint Θ)
    (hx : densityCore cut ν B ≤ Θ) (P : PositiveBand cut Θ S) :
    IsSelfAdjoint (rate cut ν hν P) :=
  rate_selfadjoint _ _ (compression_symmetric cut ν hν)
    (compression_injective cut ν hν B Θ hΘ hx P) P.hs P.m P.hm P.lo

/-- Exact first-rate quadratic-form domain used for the true cumulative
proper-time criterion. No invariance under scalar-time evolution is
inferred from this identification. -/
theorem half_rate_domain (ν : ℝ) (hν : 0 < ν) (B : finiteCore cut →ₗ[ℂ] finiteCore cut)
    (Θ : Space cut →ₗ.[ℂ] Space cut) (hΘ : IsSelfAdjoint Θ)
    (hx : densityCore cut ν B ≤ Θ) (P : PositiveBand cut Θ S) (x : S) :
    x ∈ (halfRate (compression cut ν hν S) P.K).domain ↔
      ∃ y : S, compression cut ν hν S y=x :=
  halfRate_domain _ _ (compression_symmetric cut ν hν)
    (compression_injective cut ν hν B Θ hΘ hx P) P.hs P.m P.M P.hm P.hM P.lo P.hi x

theorem rate_nonnegative (ν : ℝ) (hν : 0 < ν) (B : finiteCore cut →ₗ[ℂ] finiteCore cut)
    (Θ : Space cut →ₗ.[ℂ] Space cut) (hΘ : IsSelfAdjoint Θ)
    (hx : densityCore cut ν B ≤ Θ) (P : PositiveBand cut Θ S)
    (x : (rate cut ν hν P).domain) :
    0 ≤ (inner ℂ (x:S) (rate cut ν hν P x)).re := by
  let C := compression cut ν hν S
  have hc := compression_symmetric cut ν hν (S:=S)
  have hci := compression_injective cut ν hν B Θ hΘ hx P
  have hj := sandwich_injective C P.K hci (injective_of_coercive P.K P.m P.hm P.lo)
  have hp : Positive (sandwich C P.K) := by
    intro y
    rw [sandwich_form C P.K hc]
    exact (mul_nonneg P.hm.le (sq_nonneg _)).trans (P.lo _)
  exact inverse_positive _ hj (sandwich_symmetric C P.K hc P.hs) hp x

#print axioms rate_nonnegative

#print axioms volume_weight_gap
#print axioms Dhalf_matches
#print axioms density_zero_mode
#print axioms band_zero_orthogonal
#print axioms compression_injective
#print axioms rate_isSelfAdjoint
#print axioms half_rate_domain
end LQG.Kinematics.HeronPhysicalBand
