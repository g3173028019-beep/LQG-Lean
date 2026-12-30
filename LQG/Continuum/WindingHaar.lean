import LQG.Continuum.Weyl
import LQG.Continuum.Winding
/-! Explicit SU(2) Haar cutoff for the winding face g^p from the ported
Lightlike cell-complex API. Charge label k=2j; K_N includes 0 ≤ k < N.
The pullback of the one-holonomy delta can diverge although its distribution on
fixed test functions converges. This has only one face, not two coincident faces. -/
noncomputable section
open Polynomial MeasureTheory Real intervalIntegral
open scoped Interval BigOperators
namespace LQG.Continuum.Winding
open Weyl

def av (f : ℝ → ℝ) : ℝ := (2/Real.pi)*(∫ t in 0..Real.pi, f t*(Real.sin t)^2)
def mode (p k : ℕ) : ℝ := av (fun t => char k ((p:ℝ)*t))
def windingZ (p N : ℕ) : ℝ := av (fun t => kernel N ((p:ℝ)*t))

private theorem av_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    av (fun t => f t+g t) = av f+av g := by
  unfold av
  simp only [add_mul]
  rw [intervalIntegral.integral_add (f := fun x => f x*(Real.sin x)^2) (g := fun x => g x*(Real.sin x)^2)
    ((hf.mul (Real.continuous_sin.pow 2)).intervalIntegrable ..)
    ((hg.mul (Real.continuous_sin.pow 2)).intervalIntegrable ..)]
  ring

private theorem av_scale (c : ℝ) (f : ℝ → ℝ) :
    av (fun t => c*f t) = c*av f := by
  unfold av
  simp only [mul_assoc,intervalIntegral.integral_const_mul]
  ring

private theorem bare_cos (z : ℤ) (hz : z≠0) :
    (∫ t in 0..Real.pi, Real.cos ((z:ℝ)*t)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos (by exact_mod_cast hz : (z:ℝ)≠0)]
  simp [integral_cos,Real.sin_int_mul_pi]

/-- Weyl density has only frequencies 0 and ±2; all higher cosine modes vanish. -/
theorem high_cos (z : ℕ) (hz : 2<z) : av (fun t => Real.cos ((z:ℝ)*t)) = 0 := by
  have h (t : ℝ) : Real.cos ((z:ℝ)*t)*(Real.sin t)^2 =
      (2*Real.cos ((z:ℝ)*t)-Real.cos (((z:ℤ)-2:ℤ)*t)-Real.cos (((z:ℤ)+2:ℤ)*t))/4 := by
    have hh := Real.two_mul_cos_mul_cos ((z:ℝ)*t) (2*t)
    rw [← sub_mul, ← add_mul, Real.cos_two_mul_eq_one_sub] at hh
    push_cast
    linear_combination -hh / 4
  unfold av
  rw [intervalIntegral.integral_congr (fun t _ => h t),intervalIntegral.integral_div,
    intervalIntegral.integral_sub,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul]
  · have ha := bare_cos (z:ℤ) (by omega)
    simp only [Int.cast_natCast] at ha
    rw [ha, bare_cos ((z:ℤ)-2) (by omega),bare_cos ((z:ℤ)+2) (by omega)]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem mode_succ_two (p k : ℕ) (hp : 3≤p) : mode p (k+2) = mode p k := by
  have he (t : ℝ) : char (k+2) ((p:ℝ)*t) =
     char k ((p:ℝ)*t)+ 2*Real.cos ((((k+2)*p:ℕ):ℝ)*t) := by
    have h := congrArg (fun q : ℝ[X] => q.eval (Real.cos ((p:ℝ)*t)))
      (Chebyshev.two_mul_T_eq_U_sub_U ℝ (k:ℤ))
    simp only [eval_mul,eval_ofNat,eval_sub,Chebyshev.T_real_cos] at h
    unfold char
    push_cast at h ⊢
    rw [mul_assoc (((k:ℝ)+2))] 
    linarith
  unfold mode
  rw [funext he, av_add, av_scale, high_cos ((k+2)*p) (by nlinarith)]
  · ring
  · exact (char_continuous k).comp (continuous_const.mul continuous_id)
  · fun_prop

theorem modes_at_winding (p : ℕ) (hp : 3≤p) (q : ℕ) :
    mode p (2*q)=1 ∧ mode p (2*q+1)=0 := by
  induction q with
  | zero =>
    constructor
    · simpa [mode,av,pair,char] using char_orthogonal 0 0
    · have h := av_scale 2 (fun t => Real.cos ((p:ℝ)*t))
      rw [high_cos p (by omega)] at h
      simpa [mode,char,Chebyshev.U_one] using h
  | succ q h =>
    have h1 : 2*(q+1) = 2*q+2 := by omega
    have h2 : 2*(q+1)+1 = (2*q+1)+2 := by omega
    rw [h1,mode_succ_two p (2*q) hp]
    have hb : 2*q+2+1 = (2*q+1)+2 := by omega
    rw [hb,mode_succ_two p (2*q+1) hp]
    exact h

private theorem cutoff_step (p N : ℕ) : windingZ p (N+1) =
    windingZ p N + ((N:ℝ)+1)*mode p N := by
  unfold windingZ kernel
  simp only [Finset.sum_range_succ]
  rw [av_add, av_scale]
  · rfl
  · exact (kernel_continuous N).comp (continuous_const.mul continuous_id)
  · exact continuous_const.mul ((char_continuous N).comp (continuous_const.mul continuous_id))

/-- No 4D continuum claim. This genuinely radial integral grows quadratically;
its exact even/odd sequence follows from the winding Haar indicator at every spin. -/
theorem cutoff_exact (p : ℕ) (hp : 3≤p) (q : ℕ) :
    windingZ p (2*q) = (q:ℝ)^2 ∧ windingZ p (2*q+1)=((q:ℝ)+1)^2 := by
  induction q with
  | zero =>
    have h0 : windingZ p 0 = 0 := by simp [windingZ,kernel,av]
    have h1 := cutoff_step p 0
    have hm := (modes_at_winding p hp 0).1
    norm_num at hm h1 ⊢ <;> constructor <;> linarith
  | succ q h =>
    have he : 2*(q+1) = (2*q+1)+1 := by omega
    have hh := modes_at_winding p hp q
    have hh' := modes_at_winding p hp (q+1)
    have hfirst : windingZ p (2*(q+1))=((q:ℝ)+1)^2 := by
      rw [he,cutoff_step,h.2,hh.2]
      ring
    constructor
    · simpa using hfirst
    · rw [cutoff_step,hfirst,hh'.1]
      push_cast
      ring

#print axioms modes_at_winding
#print axioms cutoff_exact
end LQG.Continuum.Winding
