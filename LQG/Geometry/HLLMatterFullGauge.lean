import LQG.Geometry.HLLMatterFiniteCoframe
import LQG.Geometry.HLLMatterVectorGauge
import LQG.Canonical.HLLActualGaussRestriction

/-! Actual original finite-graph HLL §7 current is Gauss invariant.
Both independently constructed coframe and raw vector words use the
same verified SU(2) adjoint coefficients; their true ordered
contraction and its adjoint are invariant on the full Haar spin core. -/
namespace LQG.Geometry.HLLMatterFullGauge
open Matrix Finset
open scoped Matrix InnerProductSpace
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.ALStarVolume
open LQG.Kinematics.ALStarGauge
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualHaarHolonomyWord
open LQG.Canonical.HLLActualVertexVolumeGauge LQG.Canonical.HLLActualSpinReorientation
open LQG.Canonical.HLLActualCoreGaugeAction LQG.Canonical.HLLFiniteCoreStarAlgebra
open LQG.Canonical.HLLActualGaussRestriction LQG.Canonical.HLLActualCloverCovariance
open LQG.Canonical.HLLOriginalScalarGauge LQG.Canonical.HLLOriginalPositiveRealization
open LQG.Geometry.HLLActualCurrentMeter LQG.Geometry.HLLMatterBlockGauge
open LQG.Geometry.HLLMatterFiniteCoframe LQG.Geometry.HLLMatterVectorGauge
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
local notation "Rcoeff" => LQG.Geometry.HLLMatterAdjointCoefficients.coeff
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] (Γ : Graph V E)

theorem blockLinear (B : Fin 3→(n:E→ℕ)→Mat (SpinBasis n)) (c : Fin 3→ℂ) (x : preCore (E:=E)) :
    (blockWord (fun n=>∑ b,c b • B b n)).forward x=
      ∑ b,c b • (blockWord (B b)).forward x := by
  have he : (blockWord (fun n=>∑ b,c b • B b n)).forward=
      ∑ b,c b • (blockWord (B b)).forward := by
    apply (spinBasis (basis E)).ext
    intro j
    let q := unlabel E j
    have hlabel : label E q=j := (labelEquiv E).right_inv j
    rw [←hlabel]
    rcases q with ⟨n,t,a⟩
    change (blockWord (fun n=>∑ b,c b • B b n)).forward (rawCore n t a)=
      (∑ b,c b • (blockWord (B b)).forward) (rawCore n t a)
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,block_rawCore,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,Finset.sum_smul,Finset.smul_sum,smul_smul]
    exact Finset.sum_comm
  exact congrArg (fun f : preCore (E:=E) →ₗ[ℂ] preCore (E:=E)=>f x) he

theorem coframeWord_sym (T : VertexTangents Γ) (p : Params) (v : V)
    (s : StarArms Γ v) (μ c : ℝ) (r : ℝ→ℝ) (i a : Fin 3) :
    (coframeWord Γ v s T p μ c r i (physAxis a)).backward=
      (coframeWord Γ v s T p μ c r i (physAxis a)).forward := by
  let B := fun n : E→ℕ=>actualCoframeMat n s.arms
    (LQG.Canonical.HLLActualVolumeScale.alScale p.beta p.lp2) μ c (T.tangent v) r i (physAxis a)
  let U := (reoCore (revAt Γ v)).toLinearMap
  have he : (blockWord B).backward=(blockWord B).forward :=
    blockWord_sym B (fun n=>coframeMatHerm n s.arms _ μ c (T.tangent v) r i (physAxis a))
  change U.comp ((blockWord B).backward.comp U)=U.comp ((blockWord B).forward.comp U)
  rw [he]

theorem coframe_core_covariance (T : VertexTangents Γ) (p : Params) (v : V)
    (s : StarArms Γ v) (μ c : ℝ) (r : ℝ→ℝ) (hr : Continuous r)
    (i a : Fin 3) (g : V→SU2) (x : preCore (E:=E)) :
    gaugeCore Γ g ((coframeWord Γ v s T p μ c r i (physAxis a)).forward x)=
      ∑ b,Rcoeff (g v).val a b •
        (coframeWord Γ v s T p μ c r i (physAxis b)).forward (gaugeCore Γ g x) := by
  let rev := revAt Γ v
  let Γ' := reoGraph Γ rev
  let U := reoCore rev
  let B := fun (a : Fin 3) (n : E→ℕ)=>
    actualCoframeMat n s.arms (LQG.Canonical.HLLActualVolumeScale.alScale p.beta p.lp2)
      μ c (T.tangent v) r i (physAxis a)
  have hs (j : Fin 6) : Γ'.source (s.arms j)=v := by
    have he := s.incident j
    by_cases ht : Γ.target (s.arms j)=v
    · simp [Γ',rev,reoGraph,revAt,ht]
    · have h := he.resolve_right ht
      simp [Γ',rev,reoGraph,revAt,ht,h]
  have hT (e : E) (he : T.tangent v e≠0) : Γ'.source e=v :=
    rooted_tangent Γ T v e he
  have hmat (n : E→ℕ) : sourceMatrix Γ' n g*B a n =
      (∑ b,Rcoeff (g v).val a b • B b n)*sourceMatrix Γ' n g :=
    coframeTransport Γ' n s.arms v hs g _ μ c i a (T.tangent v) hT r hr
  have hU : gaugeCore Γ' g (U x)=U (gaugeCore Γ g x) := by
    have he := reoCore_intertwine Γ rev g (U x)
    rw [reoCore_involution] at he
    have hh := congrArg U he
    rw [reoCore_involution] at hh
    exact hh.symm
  change gaugeCore Γ g (U ((blockWord (B a)).forward (U x))) =
    ∑ b,Rcoeff (g v).val a b • U ((blockWord (B b)).forward (U (gaugeCore Γ g x)))
  rw [reoCore_intertwine,blockWord_gauge Γ' (B a) (fun n=>∑ b,Rcoeff (g v).val a b • B b n) g hmat,
    hU,blockLinear B (fun b=>Rcoeff (g v).val a b),map_sum]
  simp only [map_smul]
  rfl

private theorem algCovariance (g : V→SU2) (R : Fin 3→Fin 3→ℂ)
    (W : Fin 3→Word (basis E)) (a : Fin 3)
    (h : ∀ x : preCore (E:=E),gaugeCore Γ g ((W a).forward x)=
      ∑ b,R a b • (W b).forward (gaugeCore Γ g x)) :
    gaugeAlg Γ g (ofWord (basis E) (W a)) =
      ∑ b,R a b • ofWord (basis E) (W b) := by
  let Z := sumW (fun b=>LQG.Canonical.HLLNativeFiniteWords.scale (R a b) (W b))
  have hZ : ofWord (basis E) Z = ∑ b,R a b • ofWord (basis E) (W b) := by
    simp [Z,ofWord_sum,ofWord_scale]
  rw [←hZ]
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [gaugeAlg_apply]
  change gaugeCore Γ g ((W a).forward ((gaugeCoreEquiv Γ g).symm x))=Z.forward x
  rw [h]
  change (∑ b,R a b • (W b).forward ((gaugeCoreEquiv Γ g) ((gaugeCoreEquiv Γ g).symm x)))=Z.forward x
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp [Z,sumW,LQG.Canonical.HLLNativeFiniteWords.scale,LinearMap.sum_apply,LinearMap.smul_apply]

theorem coframe_alg_covariance (T : VertexTangents Γ) (p : Params) (v : V)
    (s : StarArms Γ v) (μ c : ℝ) (r : ℝ→ℝ) (hr : Continuous r)
    (i a : Fin 3) (g : V→SU2) :
    gaugeAlg Γ g (ofWord (basis E) (coframeWord Γ v s T p μ c r i (physAxis a))) =
      ∑ b,Rcoeff (g v).val a b • ofWord (basis E) (coframeWord Γ v s T p μ c r i (physAxis b)) :=
  algCovariance Γ g (Rcoeff (g v).val) (fun b=>coframeWord Γ v s T p μ c r i (physAxis b)) a
    (coframe_core_covariance Γ T p v s μ c r hr i a g)

/-- The contraction uses ordinary scalar adjoint orthogonality;
all noncommutative E_b C_d products retain their original order. -/
private theorem contract {A : Type*} [Ring A] [Algebra ℂ A]
    (q : LQG.Canonical.HLLGaugeMatrixAlgebra.C2) (hl : star q*q=1) (hr : q*star q=1)
    (E C : Fin 3→A) :
    (∑ a : Fin 3,(∑ b,Rcoeff q a b • E b)*(∑ d,Rcoeff q a d • C d)) =
      ∑ b : Fin 3,E b*C b := by
  calc
    _ = ∑ a,∑ b,∑ d,(Rcoeff q a b*Rcoeff q a d) • (E b*C d) := by
      simp only [Finset.sum_mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (Rcoeff q _ _) (Rcoeff q _ _)]
    _ = ∑ b,∑ a,∑ d,(Rcoeff q a b*Rcoeff q a d) • (E b*C d) := Finset.sum_comm
    _ = ∑ b,∑ d,∑ a,(Rcoeff q a b*Rcoeff q a d) • (E b*C d) := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [←Finset.sum_smul,column_orth q hl hr]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_eq_single b]
      · simp
      · intro d _ hd; simp [Ne.symm hd]
      · simp

private theorem wordContractInvariant (g : V→SU2) (q : LQG.Canonical.HLLGaugeMatrixAlgebra.C2)
    (hl : star q*q=1) (hr : q*star q=1) (W D : Fin 3→Word (basis E))
    (hW : ∀ a,gaugeAlg Γ g (ofWord (basis E) (W a))=∑ b,Rcoeff q a b • ofWord (basis E) (W b))
    (hD : ∀ a,gaugeAlg Γ g (ofWord (basis E) (D a))=∑ b,Rcoeff q a b • ofWord (basis E) (D b))
    (z : ℂ) :
    gaugeAlg Γ g (ofWord (basis E) (LQG.Canonical.HLLNativeFiniteWords.scale z
      (sumW (fun a=>LQG.Canonical.HLLNativeFiniteWords.add (comp (W a) (D a)) (adj (comp (W a) (D a))))))) =
      ofWord (basis E) (LQG.Canonical.HLLNativeFiniteWords.scale z
      (sumW (fun a=>LQG.Canonical.HLLNativeFiniteWords.add (comp (W a) (D a)) (adj (comp (W a) (D a)))))) := by
  let X := fun a=>ofWord (basis E) (W a)
  let Y := fun a=>ofWord (basis E) (D a)
  have hC : gaugeAlg Γ g (∑ a,X a*Y a)=∑ a,X a*Y a := by
    simp only [X,Y,map_sum,map_mul,hW,hD]
    exact contract q hl hr X Y
  simp only [ofWord_scale,ofWord_sum,ofWord_add,ofWord_comp,ofWord_star]
  change gaugeAlg Γ g (z • (∑ a,(X a*Y a+star (X a*Y a)))) =
    z • (∑ a,(X a*Y a+star (X a*Y a)))
  simp only [Finset.sum_add_distrib,←star_sum,map_smul,map_add,gaugeAlg_star,hC]

theorem currentWord_invariant (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (s : StarArms Γ v) (ς μ c : ℝ) (r : ℝ→ℝ) (hr : Continuous r)
    (i : Fin 3) (g : V→SU2) :
    gaugeAlg Γ g (ofWord (basis E) (currentWord Γ C T p v s ς μ c r i)) =
      ofWord (basis E) (currentWord Γ C T p v s ς μ c r i) :=
  wordContractInvariant Γ g (g v).val (specialUnitary_left (g v)) (specialUnitary_right (g v))
    (fun a=>coframeWord Γ v s T p μ c r i (physAxis a))
    (fun a=>vectorRaw Γ C T p v a)
    (fun a=>coframe_alg_covariance Γ T p v s μ c r hr i a g)
    (fun a=>originalVectorCovariant Γ C T p v g a) ((ς/(4*μ^3):ℝ):ℂ)

/-- Exact Gauss restriction, not just the compressed observable. -/
theorem currentWord_gauss_exact (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (s : StarArms Γ v) (ς μ c : ℝ) (r : ℝ→ℝ) (hr : Continuous r)
    (i : Fin 3) (z : invariantCore Γ) :
    J Γ ((physicalCurrentWord Γ C T p v s ς μ c r i).forward z) =
      (currentWord Γ C T p v s ς μ c r i).forward (J Γ z) :=
  gauss_word_exact Γ _ (currentWord_invariant Γ C T p v s ς μ c r hr i) z

#print axioms coframeWord_sym
#print axioms coframe_core_covariance
#print axioms coframe_alg_covariance
#print axioms currentWord_invariant
#print axioms currentWord_gauss_exact
end
end LQG.Geometry.HLLMatterFullGauge
