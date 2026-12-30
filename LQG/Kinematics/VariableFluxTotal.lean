import LQG.Kinematics.PunctureFourier
import LQG.Kinematics.StrongFluxGenerator
/-! Finite-puncture Fourier reduction implies spectral purity for *every*
real spatial smearing, including infinitely many and incommensurate
amplitudes. No separability or common period is required. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Spectrum
open MeasureTheory SpinAxis Spatial
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable (n:Plane) (d:Point→Direction) (a:Point→ℝ)
def grade (r:ℝ) : Submodule ℂ GlobalH where
  carrier:={v|∀t:ℝ,weighted n d a t v=Flux.oscillator r t • v}
  zero_mem' t:=by simp
  add_mem' {x y} hx hy t:=by rw [map_add,hx,hy,smul_add]
  smul_mem' c x hx t:=by rw [map_smul,hx,smul_comm]
theorem closed_grade (r:ℝ) : IsClosed (grade n d a r:Set GlobalH) := by
  have eq:(grade n d a r:Set GlobalH)=⋂t:ℝ,{v:GlobalH|weighted n d a t v=Flux.oscillator r t • v}:=by ext;simp [grade]
  rw [eq];exact isClosed_iInter (fun t=>isClosed_eq (weighted n d a t).continuous (by fun_prop))
instance grade_complete (r:ℝ) : CompleteSpace (grade n d a r) := (closed_grade n d a r).completeSpace_coe

theorem detects (z:GlobalH) (h:∀ r:ℝ,∀ v:grade n d a r,inner ℂ z v.val=0) : z=0 := by
  let Z:=innerSL ℂ z
  have kin : finiteAction n≤Z.ker := by
    rintro v ⟨S,hs⟩
    apply Joint.fourier_detect n d S z v;intro m
    exact h (Joint.weight a S m) ⟨_,Joint.component_evolves n d a S m v hs⟩
  have all:=(finiteAction n).topologicalClosure_minimal kin Z.isClosed_ker
  rw [finite_action_dense] at all
  exact inner_self_eq_zero.mp (all (show z∈(⊤:Submodule ℂ GlobalH) from trivial))

theorem total : (⨆r:ℝ,grade n d a r).topologicalClosure=⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff];apply eq_bot_iff.mpr;intro z hz
  apply detects n d a;intro r v
  exact inner_eq_zero_symm.mp (hz _ (le_iSup (grade n d a) r v.property))

theorem weighted_zero (v:GlobalH) : weighted n d a 0 v=v := by
  simp only [weighted,mul_zero,curve_zero,pull_one]
theorem eigen_coeff (r:ℝ) (u:grade n d a r) (t:ℝ) (v:GlobalH) :
    inner ℂ u.val (weighted n d a t v)=Flux.oscillator r t * inner ℂ u.val v := by
  have neg:weighted n d a t (weighted n d a (-t) u.val)=u.val:=by rw [←weighted_add,add_neg_cancel,weighted_zero]
  have adj:=(weighted n d a t).inner_map_map (weighted n d a (-t) u.val) v
  rw [neg,u.property,inner_smul_left] at adj
  have c : starRingEnd ℂ (Flux.oscillator r (-t))=Flux.oscillator r t := by
    simp [Flux.oscillator,←Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I]
  simpa only [c] using adj

theorem orthogonal {r s:ℝ} (ne:r≠s) (x:grade n d a r) (y:grade n d a s) : inner ℂ x.val y.val=0 := by
  by_contra nz
  have e : Flux.oscillator r=Flux.oscillator s := by
    funext t;have h:=eigen_coeff n d a r x t y.val
    rw [y.property,inner_smul_right] at h;exact mul_right_cancel₀ nz h.symm
  have der:=Flux.oscillator_tangent r
  rw [e] at der
  have scal:=der.unique (Flux.oscillator_tangent s)
  exact ne (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero scal))
#print axioms total
#print axioms orthogonal
end LQG.Kinematics.Graph.PL.Surface.Spectrum
