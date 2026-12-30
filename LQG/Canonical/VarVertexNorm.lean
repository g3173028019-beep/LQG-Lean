import LQG.Canonical.VarInverseMetric
import LQG.Geometry.ActualAL

/-! Source (3.1) is not unit Euclidean norm at a vertex: for four
fundamental spins the squared intertwiner norm is 4. Renormalization of
a nonzero physical eigenstate preserves every grasp and the Gauss law. -/
namespace LQG.Canonical.VarTetra.VertexNorm
open Matrix Finset LQG.Geometry.ALFinite
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]
def mag (w:I→ℂ):ℝ:=∑i,‖w i‖^2
theorem positive {w:I→ℂ} (hw:w≠0): 0 < mag w:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hw
  exact sum_pos' (fun a _=>sq_nonneg _) ⟨i,mem_univ i,pow_pos (norm_pos_iff.mpr hi) _⟩
def normalize (w:I→ℂ):I→ℂ:=((2/Real.sqrt (mag w):ℝ):ℂ) •w
theorem convention {w:I→ℂ} (hw:w≠0):mag (normalize w)=4:=by
  have h:=positive hw
  have hs:=Real.sqrt_pos.mpr h
  let c:ℝ:=2/Real.sqrt (mag w)
  have hc:0<c:=div_pos (by norm_num) hs
  have hn:‖(c:ℂ)‖=c:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  change ∑i,‖(c:ℂ)*w i‖^2=4
  simp_rw [norm_mul,hn,mul_pow];rw [←Finset.mul_sum]
  change c^2*mag w=4;unfold c;rw [div_pow,Real.sq_sqrt h.le];field_simp [h.ne'];norm_num
theorem magnetic_nonzero {w:I→ℂ} (hw:w≠0):normalize w≠0:=by
  intro h;have t:=convention hw;rw [h] at t;norm_num [mag] at t
theorem preserves (A:Mat I) {w:I→ℂ} {z:ℂ} (he:A*ᵥw=z •w):
    A*ᵥnormalize w=z •normalize w:=by unfold normalize;rw [mulVec_smul,he,smul_comm]
theorem preserves_gauss {n:ℕ} (J:Legs (Fin n) I) {w:I→ℂ} (hg:gauss J w):
    gauss J (normalize w):=by
  intro a;unfold normalize;rw [mulVec_smul,hg a,smul_zero]
#print axioms convention
#print axioms preserves_gauss
end
end LQG.Canonical.VarTetra.VertexNorm
