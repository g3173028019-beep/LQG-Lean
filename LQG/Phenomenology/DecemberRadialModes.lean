import LQG.Phenomenology.DecemberTransverseGeometry

/-!
# Finite radial Fourier tapes with their actual first derivatives
The angular arguments are shifted along t↦(B+t d₁,B+t d₂,B+t d₃).
Each of the 24 cosines carries its signed coefficient and its displacement.
This lets the trigonometric signs, rather than fitted samples, enter the
small- and large-radius estimates. The two sets of modes are kept separate.
-/
namespace LQG.Phenomenology.December2026

noncomputable section

structure Tone where
  coeff : ℝ
  base : ℝ
  step : ℝ

def total (xs : List Tone) (f : Tone → ℝ) : ℝ := (xs.map f).sum
def val (t : ℝ) (s : Tone) := s.coeff*Real.cos (s.base+t*s.step)
def jet (t : ℝ) (s : Tone) := -s.coeff*s.step*Real.sin (s.base+t*s.step)
def quad (s : Tone) := |s.coeff| * s.step^2
def linEnv (s : Tone) := |s.coeff| * |s.step|

def trpl (f : ℝ→ℝ→ℝ→ℝ) (a b d : ℝ) := [f a b d,f b d a,f d a b]
def band (c B : ℝ) (xs : List ℝ) := xs.map fun x => Tone.mk c B x

def fixedTape (k c a b d : ℝ) : List Tone :=
  band (k/8) 0 (trpl (fun x y _ => 2*x-2*y) a b d) ++
  band (k/8) 0 (trpl (fun x y z => 2*x-y-z) a b d) ++
  band (k/4-c/2) 0 (trpl (fun x y _ => x-y) a b d)

def rotTape (k c B a b d : ℝ) : List Tone :=
  band (-k/8) (4*B) (trpl (fun x y _ => 2*x+2*y) a b d) ++
  band (-3*k/8) (4*B) (trpl (fun x y z => 2*x+y+z) a b d) ++
  band (k/8) (2*B) (trpl (fun x y z => 2*x+y-z) a b d ++ trpl (fun x y z => 2*x+y-z) a d b) ++
  band (-k/4+c/2) (2*B) (trpl (fun x y _ => x+y) a b d)

theorem tape_values (k c B a b d t : ℝ) :
    total (fixedTape k c a b d) (val t) = zeroModes k c (B+t*a) (B+t*b) (B+t*d) ∧
    total (rotTape k c B a b d) (val t) = rotatingModes k c (B+t*a) (B+t*b) (B+t*d) := by
  constructor <;> simp [total,fixedTape,rotTape,band,trpl,val,zeroModes,rotatingModes,symSix,cyc] <;> ring_nf

theorem tape_deriv (xs : List Tone) (t : ℝ) :
    HasDerivAt (fun u => total xs (val u)) (total xs (jet t)) t := by
  induction xs with
  | nil => simpa [total] using (hasDerivAt_const t (0:ℝ))
  | cons x xs ih =>
    have hp := (((hasDerivAt_id t).mul_const x.step).const_add x.base)
    have hc := ((Real.hasDerivAt_cos _).comp t hp).const_mul x.coeff
    have hv : HasDerivAt (fun u => val u x) (jet t x) t := by
      apply hc.congr_deriv
      simp [jet];ring
    exact hv.add ih

private theorem total_le {xs : List Tone} {f g : Tone→ℝ} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    exact add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem total_sub (xs : List Tone) (f g : Tone → ℝ) :
    total xs (fun x => f x-g x)=total xs f-total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    change f a-g a+total xs _ = f a+total xs f-(g a+total xs g)
    rw [ih];ring

theorem total_const (xs : List Tone) (A : ℝ) (g : Tone→ℝ) :
    total xs (fun x => A*g x)=A*total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    change A*g a+total xs _=A*(g a+total xs g)
    rw [ih];ring

theorem total_zero (xs : List Tone) : total xs (fun _ => 0) = 0 := by simp [total]

private theorem single_tone_quad (x : Tone) : jet 1 x-jet 0 x ≤ quad x := by
  have h : |Real.sin (x.base+x.step)-Real.sin x.base| ≤ |x.step| := by
    simpa using (Real.abs_sin_sub_sin_le (x.base+x.step) x.base)
  have he : jet 1 x-jet 0 x= (-x.coeff*x.step)*(Real.sin (x.base+x.step)-Real.sin x.base) := by
    simp [jet];ring
  rw [he]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_neg]
  calc
    _ ≤ |x.coeff| * |x.step| * |x.step| := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by unfold quad; rw [mul_assoc,← sq,sq_abs]

theorem rotating_quad_bound (xs : List Tone) :
    total xs (jet 1)-total xs (jet 0) ≤ total xs quad := by
  rw [← total_sub]; exact total_le (fun x _ => single_tone_quad x)

theorem rotating_linear_bound (xs : List Tone) : total xs (jet 1) ≤ total xs linEnv := by
  apply total_le; intro x _
  unfold jet linEnv
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_neg]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

theorem fixed_global_bound (xs : List Tone) (h : ∀ x∈xs, x.base=0 ∧ 0≤x.coeff) :
    total xs (jet 1) ≤ (2/9:ℝ)*total xs quad := by
  rw [← total_const]
  apply total_le
  intro x hx
  obtain ⟨hb,hc⟩ := h x hx
  simp only [jet,hb,zero_add,one_mul,quad,abs_of_nonneg hc]
  nlinarith [mul_le_mul_of_nonneg_left (single_mode_radial x.step) hc]

private theorem radial_nonpositive {x : ℝ} (h : |x|≤Real.pi) : -x*Real.sin x ≤ 0 := by
  have hh := abs_le.mp h
  rcases le_total x 0 with h'|h'
  · have hs := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h') (by linarith [hh.1] : -x ≤ Real.pi)
    rw [Real.sin_neg] at hs
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi h' hh.2)

theorem fixed_small_bound (xs : List Tone) (h : ∀ x∈xs, x.base=0 ∧ 0≤x.coeff ∧ |x.step|≤Real.pi) :
    total xs (jet 1) ≤ 0 := by
  rw [← total_zero xs]
  apply total_le
  intro x hx
  obtain ⟨hb,hc,hs⟩ := h x hx
  simp only [jet,hb,zero_add,one_mul]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hc (radial_nonpositive hs)]

end
end LQG.Phenomenology.December2026

#print axioms LQG.Phenomenology.December2026.tape_deriv
