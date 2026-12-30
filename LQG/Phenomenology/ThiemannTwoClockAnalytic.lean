import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! One analytic leg of the mLQC-I two-clock obstruction. The hypotheses
on F and G are precisely the two strip continuations supplied by the
weighted true volume-basis estimates (proved analytically in the note).
The given relation is only Lebesgue-a.e. on positive *real* k, with an
arbitrary common nonzero calibration, not on complex k or k=0. Reflected
phase separation is proved at an actual imaginary point of the strip.
Mathlib target pending until the pinned dependency cache is available. -/
namespace LQG.Phenomenology.TRTwoClockAnalytic
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def strip (a:ℝ) : Set ℂ := {z | -a < z.im} ∩ {z | z.im < a}

theorem strip_connected (a:ℝ) : IsPreconnected (strip a) :=
  ((convex_halfSpace_im_gt (-a)).inter (convex_halfSpace_im_lt a)).isPreconnected

theorem real_mem_strip {a:ℝ} (ha:0<a) (x:ℝ) : (x:ℂ) ∈ strip a := by
  change -a < (x:ℂ).im ∧ (x:ℂ).im < a
  simpa using (And.intro (neg_lt_zero.mpr ha) ha)

theorem neg_mem_strip {a:ℝ} {z:ℂ} (h:z∈strip a) : -z∈strip a := by
  change -a<z.im ∧ z.im<a at h
  change -a<(-z).im ∧ (-z).im<a
  rw [Complex.neg_im]
  constructor <;> linarith

def phase (τ:ℝ)(z:ℂ) : ℂ := Complex.exp (I*(τ:ℂ)*z)

theorem phase_analytic (τ:ℝ) (s:Set ℂ) : AnalyticOnNhd ℂ (phase τ) s :=
  (analyticOnNhd_const.mul analyticOnNhd_id).cexp

theorem phase_reflect (τ:ℝ) (z:ℂ) : phase τ (-z)=phase (-τ) z :=by
  unfold phase
  congr 1
  push_cast
  ring

theorem imaginary_separates {τ y:ℝ} (ht:τ≠0) (hy:0<y) :
    phase τ (I*(y:ℂ)) ≠ phase (-τ) (I*(y:ℂ)) :=by
  have ev (t:ℝ) : phase t (I*(y:ℂ))=(Real.exp (-(t*y)):ℂ) :=by
    rw [phase, Complex.ofReal_exp]
    congr 1
    push_cast
    calc I*(t:ℂ)*(I*(y:ℂ)) = (I*I)*((t:ℂ)*(y:ℂ)) := by ring
         _ = -((t:ℂ)*(y:ℂ)) := by simp [Complex.I_mul_I]
  intro same
  rw [ev,ev] at same
  have hh : Real.exp (-(τ*y))=Real.exp (-((-τ)*y)) :=by exact_mod_cast same
  have e:=Real.exp_injective hh
  exact (mul_ne_zero ht hy.ne') (by linarith)

/-- The calibration need not be bounded away from zero at 0. No evaluation
of N(0) is used. The first strip is the narrower of the two moment strips. -/
theorem no_second_clock {a τ:ℝ} (ha:0<a) (ht:τ≠0)
    {F G:ℂ→ℂ} (hF:AnalyticOnNhd ℂ F (strip a)) (hG:AnalyticOnNhd ℂ G (strip a))
    (evenF:∀z∈strip a,F (-z)=F z) (evenG:∀z∈strip a,G (-z)=G z)
    (N:ℝ→ℂ) (nonzero:∀ k>0,N k≠0)
    (physical:∀ᵐ k:ℝ ∂volume.restrict (Ioi 0),
      N k*G (k:ℂ)=phase τ (k:ℂ)*(N k*F (k:ℂ))) :
    ∀z∈strip a,F z=0 :=by
  let Q : ℂ→ℂ := fun z=>phase τ z*F z
  have hQ : AnalyticOnNhd ℂ Q (strip a) := (phase_analytic τ _).mul hF
  have realMap : MapsTo (fun k:ℝ => (k:ℂ)) (Ioi 0) (strip a) :=
    fun k _ => real_mem_strip ha k
  have cleaned :
      (fun k:ℝ=>G (k:ℂ)) =ᵐ[volume.restrict (Ioi 0)] (fun k:ℝ=>Q (k:ℂ)) :=by
    filter_upwards [physical,ae_restrict_mem (μ:=volume) measurableSet_Ioi] with k hk hkpos
    apply mul_left_cancel₀ (nonzero k hkpos)
    exact hk.trans (by dsimp [Q]; ring)
  have along : EqOn (fun k:ℝ=>G (k:ℂ)) (fun k:ℝ=>Q (k:ℂ)) (Ioi 0) :=
    eqOn_open_of_ae_eq cleaned isOpen_Ioi
      (hG.continuousOn.comp continuous_ofReal.continuousOn realMap)
      (hQ.continuousOn.comp continuous_ofReal.continuousOn realMap)
  let seq (n:ℕ) : ℝ := 1/((n:ℝ)+1)
  have seq_pos (n:ℕ):0<seq n:=by dsimp [seq]; positivity
  have seq_lim : Tendsto (fun n:ℕ=>(seq n:ℂ)) atTop (𝓝 0) :=by
    have r : Tendsto seq atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Complex.ofReal_zero] using (continuous_ofReal.tendsto (0:ℝ)).comp r
  have ext : EqOn G Q (strip a) := by
    apply hG.eqOn_of_preconnected_of_mem_closure hQ (strip_connected a)
      (by simpa using real_mem_strip ha (0:ℝ))
    apply mem_closure_of_tendsto seq_lim
    refine .of_forall (fun n => ⟨along (seq_pos n),?_⟩)
    have nz : (seq n:ℂ)≠0 := by exact_mod_cast (seq_pos n).ne'
    simpa using nz
  have product : ∀ z∈strip a,(phase τ z - phase (-τ) z)*F z=0 :=by
    intro z hz
    have a₁ : G z=phase τ z*F z :=ext hz
    have a₂ : G (-z)=phase τ (-z)*F (-z) :=ext (neg_mem_strip hz)
    rw [evenF z hz,evenG z hz,phase_reflect] at a₂
    rw [sub_mul,← a₁,← a₂,sub_self]
  have zero := ((phase_analytic τ _).sub (phase_analytic (-τ) _)).eq_zero_or_eq_zero_of_mul_eq_zero
    hF product (strip_connected a)
  rcases zero with bad|done
  · have hy:0<a/2:=by linarith
    have point : I*((a/2:ℝ):ℂ) ∈ strip a := by
      change -a< (I*((a/2:ℝ):ℂ)).im ∧ (I*((a/2:ℝ):ℂ)).im<a
      simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,
        Complex.ofReal_re,zero_mul,one_mul,zero_add]
      constructor <;> linarith
    exact False.elim (imaginary_separates ht hy (sub_eq_zero.mp (bad _ point)))
  · exact done

end
end LQG.Phenomenology.TRTwoClockAnalytic
#print axioms LQG.Phenomenology.TRTwoClockAnalytic.no_second_clock
