import LQG.Kinematics.DiagonalFluxDomain
import LQG.Kinematics.FluxSpinSpectrum

/-! The finite magnetic superpositions are an actual core for the self-adjoint
Cartan endpoint flux, with its graph norm, not merely a dense symmetric
test domain. The eigenmode derivative is the derivative of the Haar pullback. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.PW
open LQG.Kinematics.Diagonal
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [Fintype E] [DecidableEq E]
def weightAt (e : E) (s : E → Label) : ℝ := magneticWeight (s e).twiceJ (s e).src
def electric (e : E) := op (basis E) (weightAt e)
def finiteElectric (e : E) := core (basis E) (weightAt e)
theorem electric_selfAdjoint (e : E) : IsSelfAdjoint (electric e) :=
  selfAdjoint (basis E) (weightAt e)
theorem flux_graph_closure (e : E) :
    (finiteElectric e).graph.topologicalClosure = (electric e).graph :=
  core_graph_closure (basis E) (weightAt e)
theorem electric_domain (e : E) (x : Space E) :
    x ∈ (electric e).domain ↔ Memℓp (fun s => (weightAt e s : ℂ)*inner ℂ (state E s) x) 2 := by
  simpa only [electric,HilbertBasis.repr_apply_apply,basis_apply] using weighted_domain (basis E) (weightAt e) x

theorem finite_derivative (e : E) (x : (finiteElectric e).domain) :
    HasDerivAt (fun t => flow e t x.val) (Complex.I • finiteElectric e x) 0 := by
  let b := basis E
  let w := weightAt e
  have all : ∀ z ∈ Submodule.span ℂ (Set.range b),
      ∃ y : Space E, Matches b w z y ∧ HasDerivAt (fun t => flow e t z) (Complex.I • y) 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z h =>
        obtain ⟨s,rfl⟩ := h
        refine ⟨_,mode b w s,?_⟩
        simpa only [b,w,basis_apply,weightAt,smul_smul,mul_comm Complex.I] using fourierMode_derivative e s
    | zero => exact ⟨0,fun s => by simp,by simpa using hasDerivAt_const (0:ℝ) (0 : Space E)⟩
    | add v v' _ _ h k =>
        obtain ⟨y,hy,hu⟩ := h; obtain ⟨z,hz,hv⟩ := k
        exact ⟨_,add_graph b w hy hz,by simpa only [map_add,smul_add] using hu.fun_add hv⟩
    | smul c v _ h =>
        obtain ⟨y,hy,hu⟩ := h
        exact ⟨_, smul_graph b w hy c,by simpa only [map_smul,smul_comm Complex.I c,Pi.smul_def] using hu.const_smul c⟩
  obtain ⟨y,hy,hu⟩ := all x.val (by have h := x.property; change x.val ∈ (core b w).domain at h; rwa [core_domain] at h)
  have hle : finiteElectric e ≤ electric e := LinearPMap.domRestrict_le
  have hz : finiteElectric e x = y := (LinearPMap.apply_comp_inclusion hle x).trans
    (unique b w (coefficients b w _) hy)
  rwa [hz]

theorem oscillator_norm (w t : ℝ) : ‖Flux.oscillator w t‖ = 1 := by
  simp [Flux.oscillator,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
theorem flow_coefficients (e : E) (t : ℝ) (x : Space E) (s : E → Label) :
    inner ℂ (state E s) (flow e t x) = Flux.oscillator (weightAt e s) t * inner ℂ (state E s) x := by
  let c := Flux.oscillator (weightAt e s) t
  have h := (flow e t).inner_map_map (state E s) x
  rw [fourierMode_flow,inner_smul_left] at h
  change (starRingEnd ℂ) c * _ = _ at h
  have hc : c * (starRingEnd ℂ) c = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,oscillator_norm]; norm_num
  rw [← h,← mul_assoc]; change _ = (c * (starRingEnd ℂ) c) * _
  rw [hc,one_mul]

#print axioms electric_selfAdjoint
#print axioms flux_graph_closure
#print axioms finite_derivative
#print axioms flow_coefficients
end LQG.Kinematics.Graph.Spin.PW
