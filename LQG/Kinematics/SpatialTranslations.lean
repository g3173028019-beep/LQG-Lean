import LQG.Kinematics.NonseparableGauss
import Mathlib.Analysis.Calculus.Deriv.Basic
/-! In contrast to internal surface fluxes, a smooth spatial translation
is represented discontinuously on the polygonal AL Hilbert space. A single
gauge-invariant loop has distance √2 from each of its nontrivial vertical
translates. There cannot be a dense domain of vectors differentiable for
this *geometric* unitary action, even before Hamiltonian reduction. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Wilson
open MeasureTheory Matrix
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def shiftZ (s:ℝ) : Point ≃ᵃ[ℝ] Point := AffineEquiv.constVAdd ℝ Point (![0,0,s]:Point)
def moved (s:ℝ) (a:Segment→SU2) (e:Segment) := a (shiftZ s e.1,shiftZ s e.2)
def trans (s:ℝ) : Hilbert →ₗᵢ[ℂ] Hilbert := Lp.compMeasurePreservingₗᵢ ℂ _ (affine_invariance (shiftZ s))

theorem on_face (s z:ℝ) (a:Segment→SU2) : face z (moved s a)=face (s+z) a := by
  have hv₀ : shiftZ s (p₀ z)=p₀ (s+z) := by ext i; fin_cases i <;> simp [shiftZ,p₀,Pi.add_apply]
  have hv₁ : shiftZ s (p₁ z)=p₁ (s+z) := by ext i; fin_cases i <;> simp [shiftZ,p₁,Pi.add_apply]
  have hv₂ : shiftZ s (p₂ z)=p₂ (s+z) := by ext i; fin_cases i <;> simp [shiftZ,p₂,Pi.add_apply]
  simp [face,moved,hv₀,hv₁,hv₂]

theorem trans_loop (s z:ℝ) : trans s (loopState z)=loopState (s+z) := by
  apply Lp.ext
  have q := affine_invariance (shiftZ s)
  have a := Lp.coeFn_compMeasurePreserving (loopState z) q
  have b := q.quasiMeasurePreserving.ae_eq_comp (representative z)
  filter_upwards [a,b,representative (s+z)] with x ha hb hc
  exact ha.trans (hb.trans ((congrArg χ (on_face s z x)).trans hc.symm))

theorem trans_fixed (s:ℝ) {u:Hilbert} (hu:u∈fixedSpace) : trans s u∈fixedSpace := by
  intro g
  have compat : spatialGauge g (trans s u)=trans s (spatialGauge (g ∘ shiftZ s) u) := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)
    rw [← Lp.compMeasurePreserving_comp_apply,← Lp.compMeasurePreserving_comp_apply]; rfl
  rw [compat,hu]

def transGauss (s:ℝ) : fixedSpace →ₗᵢ[ℂ] fixedSpace where
  toFun u := ⟨trans s u.val,trans_fixed s u.property⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c v := Subtype.ext (map_smul _ _ _)
  norm_map' u := (trans s).norm_map u.val

theorem translated_distance (z:ℝ) {r s:ℝ} (ne:r≠s) :
    dist (transGauss r (gaugeLoop z)) (transGauss s (gaugeLoop z))^2=2 := by
  change dist (trans r (loopState z)) (trans s (loopState z))^2=2
  have nd : r+z≠s+z := fun eq=>ne (add_right_cancel eq)
  rw [trans_loop,trans_loop,dist_eq_norm,norm_sub_sq (𝕜:=ℂ),loops_orthonormal.norm_eq_one,loops_orthonormal.norm_eq_one,
    orthonormal_iff_ite.mp loops_orthonormal,ite_eq_right nd]; norm_num

theorem gauss_translation_discontinuous (z:ℝ) : ¬ContinuousAt (fun s=>transGauss s (gaugeLoop z)) 0 := by
  intro h
  obtain ⟨δ,pos,close⟩ := Metric.continuousAt_iff.mp h 1 zero_lt_one
  have nz : δ/2≠0 := by positivity
  have small := close (x:=δ/2) (by rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
  have sq := translated_distance z (s:=0) nz
  nlinarith [sq,dist_nonneg (x:=transGauss (δ/2) (gaugeLoop z)) (y:=transGauss 0 (gaugeLoop z))]

theorem continuity_from_dense {X : Type*} [PseudoMetricSpace X] (T:ℝ→X→X) (iso:∀t,Isometry (T t))
    {D:Set X} (hd:Dense D) (h:∀v∈D,ContinuousAt (fun t=>T t v) 0) (x:X) :
    ContinuousAt (fun t=>T t x) 0 := by
  apply Metric.continuousAt_iff.mpr; intro ε he
  obtain ⟨w,hw,close⟩ := hd.exists_dist_lt x (show 0<ε/3 by positivity)
  obtain ⟨δ,p,q⟩ := Metric.continuousAt_iff.mp (h w hw) (ε/3) (by positivity)
  refine ⟨δ,p,?_⟩; intro s hs
  calc dist (T s x) (T 0 x)
      ≤ dist (T s x) (T s w)+dist (T s w) (T 0 w)+dist (T 0 w) (T 0 x) := dist_triangle4 _ _ _ _
    _ < ε := by rw [(iso s).dist_eq,(iso 0).dist_eq,dist_comm w x]; linarith [q hs]

theorem no_dense_translation_generator {D:Set fixedSpace} (hd:Dense D) :
    ¬∀v∈D, DifferentiableAt ℝ (fun s=>transGauss s v) 0 := by
  intro der; apply gauss_translation_discontinuous 0
  exact continuity_from_dense _ (fun t=>(transGauss t).isometry) hd (fun v hv=>(der v hv).continuousAt) _

#print axioms translated_distance
#print axioms no_dense_translation_generator
end LQG.Kinematics.Graph.PL.Wilson
