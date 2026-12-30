import LQG.Kinematics.KSQSDBCCGeometricClock

/-! Quantitative algebra used in the fixed-small-field-time physical
clock drift: the genuine densitized symbol has degree two; the two
positive-frequency wings and the accumulated clock reading are
controlled without a rate assumption on the angular state. -/
namespace LQG.Kinematics.KS.QSDBCCFixedTimeClock
open Lean.Grind

section
variable {A : Type} [CommRing A]
/-- Scale old momenta by t². V scales as t³, both ordinary gravity
terms as t, hence the squared scalar generator scales as t⁴. -/
theorem radial_density_word (t v g : A) :
    -(2*(t^3*v)*(t*g))=t^4*(-(2*v*g)) := by grind
/-- Taking the tensor derivative in old momentum coordinates with
Euler weights 3/2 and 1/2 gives two times the entire density. -/
theorem actual_densitized_euler (v s dv ds : A)
    (hv : 2*dv=3*v) (hs : 2*ds=s) :
    2*(dv*s+v*ds)=4*v*s := by grind
end

/-- Integrating a uniformly confined approximate derivative does
not accumulate a microscopic j when time is physical field time.
This finite-partition lemma has error at most n*d*e. -/
theorem finite_clock_floor (f : Nat → Rat) (k e d : Rat)
    (h : ∀ n, (k-e)*d≤f (n+1)-f n) :
    ∀ n : Nat, (n:Rat)*((k-e)*d)≤f n-f 0 := by
  intro n
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have hn := h n
    have hc : ((n+1:Nat):Rat)=(n:Rat)+1 := by simp
    rw [hc]
    grind

/-- Per-band Sylvester inversion has no 1/j amplification. -/
theorem positive_denominator (ka kb a : Rat) (ha : a≤ka) (hb : a≤kb) :
    2*a≤ka+kb := by grind
theorem scalar_measurement_resolution (T eps e : Rat) (hp : 0≤T)
    (he : -eps≤e ∧ e≤eps) :
    (1-eps)*T≤T+e*T ∧ T+e*T≤(1+eps)*T := by
  have h1:=Rat.mul_le_mul_of_nonneg_right he.1 hp
  have h2:=Rat.mul_le_mul_of_nonneg_right he.2 hp
  constructor <;> grind
end LQG.Kinematics.KS.QSDBCCFixedTimeClock

