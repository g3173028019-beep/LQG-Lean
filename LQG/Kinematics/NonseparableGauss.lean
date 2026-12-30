import LQG.Kinematics.ParallelWilsonHolonomies
import LQG.Kinematics.GaussHilbert
import Mathlib.Analysis.Real.Cardinality
/-! The continuum polygonal kinematical space and even its closed Gauss-
invariant subspace are nonseparable. This is exhibited by concrete Wilson
characters of disjoint triangles indexed by the continuous height z, not
inferred merely from uncountably many path labels. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Wilson
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open LQG.Kinematics.Graph.Infinite (edgeLaw)
open scoped InnerProductSpace
abbrev Hilbert := Lp ℂ 2 law

theorem faceLaw (z:ℝ) : MeasurePreserving (face z) law H :=
  (measurePreserving_eval_infinitePi (fun _:ℝ=>H) z).comp continuum_faces

def χ : C(SU2,ℂ) := ⟨Spin.character 1,(Spin.Dc 1).matrix_trace⟩
def χ₂ : Lp ℂ 2 H := ContinuousMap.toLp 2 H ℂ χ
def loopState (z:ℝ) : Hilbert := Lp.compMeasurePreserving (face z) (faceLaw z) χ₂

theorem representative (z:ℝ) : loopState z =ᵐ[law] fun a=>χ (face z a) := by
  have h := (faceLaw z).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H χ)
  exact (Lp.coeFn_compMeasurePreserving χ₂ (faceLaw z)).trans h

theorem pairLaw {s t:ℝ} (h:s≠t) : MeasurePreserving (fun a=> (face s a,face t a)) law (H.prod H) := by
  have m : MeasurePreserving (fun v : ℝ→SU2=>(v s,v t)) (edgeLaw ℝ) (H.prod H) :=
    ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _),infinitePi_map_eval_prod h⟩
  exact m.comp continuum_faces

theorem loops_orthonormal : Orthonormal ℂ loopState := by
  classical
  rw [orthonormal_iff_ite]; intro t s; rw [L2.inner_def]
  have hi : (∫ a, inner ℂ (loopState t a) (loopState s a) ∂law)=
      ∫ a, χ (face s a)*star (χ (face t a)) ∂law := by
    apply integral_congr_ae; filter_upwards [representative t,representative s] with a h k
    simp only [h,k,RCLike.inner_apply]; rfl
  rw [hi]
  by_cases h:t=s
  · subst s; rw [ite_eq_left rfl]
    have hm := integral_map (faceLaw t).measurable.aemeasurable
      ((χ.continuous.mul χ.continuous.star).aestronglyMeasurable (μ:=law.map (face t)))
    rw [(faceLaw t).map_eq] at hm
    have ht : (∫ y, χ y * star (χ y) ∂H) = 1 := by
      change (∫ g, Spin.character 1 g * star (Spin.character 1 g) ∂H) = 1
      simpa using Spin.character_orthonormal 1 1
    exact hm.symm.trans ht
  · rw [ite_eq_right h]
    have pres := pairLaw (Ne.symm h)
    have hc : Continuous (fun v : SU2×SU2 => χ v.1*star (χ v.2)) :=
      (χ.continuous.comp continuous_fst).mul (χ.continuous.comp continuous_snd).star
    have hm := integral_map pres.measurable.aemeasurable (hc.aestronglyMeasurable (μ:=law.map (fun a=>(face s a,face t a))))
    rw [pres.map_eq] at hm; rw [← hm,integral_prod_mul (μ:=H) (ν:=H) (fun u : SU2=>χ u) (fun u : SU2=>star (χ u))]
    have hz : ∫ g, χ g ∂H = 0 := by
      change (∫ g, Spin.character 1 g ∂H)=0; simpa using Spin.single_leg_selection 1
    rw [hz,zero_mul]

def spatialGauge (g : Point→SU2) : Hilbert →ₗᵢ[ℂ] Hilbert := Lp.compMeasurePreservingₗᵢ ℂ _ (gauge_invariance g)
def fixedSpace : Submodule ℂ Hilbert where
  carrier := {x | ∀ g,spatialGauge g x=x}
  zero_mem' := by intro g; exact map_zero _
  add_mem' := by intro x y hx hy g; rw [map_add,hx g,hy g]
  smul_mem' := by intro c x hx g; rw [map_smul,hx g]

theorem fixed_closed : IsClosed (fixedSpace:Set Hilbert) := by
  have eq : (fixedSpace:Set Hilbert)=⋂ g : Point→SU2,{x:Hilbert | spatialGauge g x=x} := by ext; simp [fixedSpace]
  rw [eq]; exact isClosed_iInter (fun g=>isClosed_eq (spatialGauge g).continuous continuous_id)

theorem fixed_loop (z : ℝ) : loopState z∈fixedSpace := by
  intro g; apply Lp.ext
  have A := Lp.coeFn_compMeasurePreserving (loopState z) (gauge_invariance g)
  have B := (gauge_invariance g).quasiMeasurePreserving.ae_eq_comp (representative z)
  filter_upwards [A,B,representative z] with a ha hb hc
  exact ha.trans (hb.trans ((character_gauge g z a 1).trans hc.symm))

def gaugeLoop (z:ℝ) : fixedSpace := ⟨loopState z,fixed_loop z⟩
theorem invariant_orthonormal : Orthonormal ℂ gaugeLoop := by
  rw [orthonormal_iff_ite]; exact orthonormal_iff_ite.mp loops_orthonormal

private theorem no_separable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (f:ℝ→X) (h : Orthonormal ℂ f) : ¬SeparableSpace X := by
  classical
  intro hs
  letI : SeparableSpace X := hs
  obtain ⟨S,hS,dS⟩ := exists_countable_dense X
  letI : Countable S := hS.to_subtype
  have choose_ball (t:ℝ) : ∃ p:S, dist (f t) p.val<1/3 := by
    obtain ⟨x,hx,hh⟩ := dS.exists_dist_lt (f t) (by norm_num : (0:ℝ)<1/3)
    exact ⟨⟨x,hx⟩,hh⟩
  choose near hn using choose_ball
  have inj : Function.Injective near := by
    intro t s he; by_contra ne
    have ds : dist (f t) (f s)^2=2 := by
      rw [dist_eq_norm,norm_sub_sq (𝕜:=ℂ),h.norm_eq_one,h.norm_eq_one,orthonormal_iff_ite.mp h,ite_eq_right ne]; norm_num
    have ht := hn t; have hs := hn s
    rw [← he] at hs
    have b := dist_triangle (f t) (near t).val (f s); rw [dist_comm (near t).val] at b
    have hu : dist (f t) (f s)<1 := by linarith
    have hd : 0 ≤ dist (f t) (f s)+1 := by positivity
    nlinarith [mul_nonneg (show 0≤1-dist (f t) (f s) by linarith) hd]
  exact not_countable inj.countable

theorem gauss_nonseparable : ¬SeparableSpace fixedSpace := no_separable gaugeLoop invariant_orthonormal
theorem kinematic_nonseparable : ¬SeparableSpace Hilbert := no_separable loopState loops_orthonormal

#print axioms loops_orthonormal
#print axioms gauss_nonseparable
#print axioms kinematic_nonseparable
end LQG.Kinematics.Graph.PL.Wilson
