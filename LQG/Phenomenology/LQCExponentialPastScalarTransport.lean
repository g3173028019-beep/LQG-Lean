import Std.Tactic

/-! Scalar-clock scaling of the exact physical optical basis.
The clipped change of optical angle at two large finite-age ratios
is kinematic. Translating a true scalar wave through the same ages
instead moves its footprint in the other direction at a=c. -/
namespace LQG.Phenomenology.ExponentialPastScalarTransport
open Lean.Grind

def ceilingOne (x : Rat) : Rat := if x≤1 then x else 1
def positivePart (x : Rat) : Rat := if 0≤x then x else 0
def squeezed (R x : Rat) := positivePart (1-R*(1-x))

/-- Two approximations to the same physical b pull back compatibly
even for the modes on the portion clipped below zero optical angle. -/
theorem nested_angular_cut (R z u : Rat) (hR : 1≤R) (scale : R*u=z) :
    squeezed R (1-ceilingOne u)=1-ceilingOne z := by
  by_cases hu : u≤1
  · by_cases hz : z≤1
    · have a : 0≤1-R*(1-(1-u)) := by grind
      simp [squeezed,positivePart,ceilingOne,hu,hz,a]; grind
    · have a : ¬0≤1-R*(1-(1-u)) := by grind
      simp [squeezed,positivePart,ceilingOne,hu,hz,a]; grind
  · have Rpos : 0<R := by grind
    have greater := Rat.mul_lt_mul_of_pos_left (show 1<u by grind) Rpos
    have hz : ¬z≤1 := by grind
    simp only [squeezed,ceilingOne,hu,hz,ite_false,positivePart]
    split <;> grind

/-- The affine d'Alembert solution retains both characteristics and
the original scaled speed v=c/a in the volume-logarithmic variable. -/
theorem free_clock_jet (v lp rp : Rat) :
    (-v)^2*lp+v^2*rp=v^2*(lp+rp) := by grind

/-- In the prelimit exact optical PDE the source caused by using a
free solution comprises the coefficient defect and its original half
derivative. No derivative acting on the scalar clock is suppressed. -/
theorem original_clock_residual (v A Az fzz fz fσσ : Rat) (wave : fσσ=v^2*fzz) :
    fσσ-v^2*(A*fzz+Az*fz/2)= -v^2*((A-1)*fzz+Az*fz/2) := by grind

/-- A truly outgoing pulse z=z0+v(σ-1) stays behind the moving
wall z=σ for the whole prescribed age ratio, with the same margin
throughout if v≤1, including the critical value v=1. -/
theorem causal_margin (v σ z z0 η : Rat) (v1 : v≤1) (hs : 1≤σ)
    (inside : z0≤1-η) (trajectory : z=z0+v*(σ-1)) : z≤σ-η := by
  have cmp := Rat.mul_le_mul_of_nonneg_right v1 (show 0≤σ-1 by grind)
  grind

/-- At critical v=1: same-state (kinematic) angle and actual
scalar-wave angle differ even though both use the exact physical
instantaneous eigenbasis at both readouts. -/
theorem critical_angle_motion (R z0 y0 yKin yWave : Rat)
    (initial : y0=1-z0)
    (same : R*yKin=R-z0)
    (outgoing : R*yWave=R-(z0+R-1)) :
    R*yKin=(R-1)+y0 ∧ R*yWave=y0 ∧ R*(yKin-yWave)=R-1 := by grind

/-- Off-resonance closed overlap after integrating the two product
sines. d1 and d2 are signed inverse difference and sum frequencies.
All factors in the resonance denominator are retained. -/
theorem overlap_recombination (i j R d1 d2 : Rat)
    (hd1 : (i-j*R)*d1=1) (hd2 : (i+j*R)*d2=1) :
    (d1-d2)*(i^2-j^2*R^2)=2*j*R := by
  calc
    _ = ((i-j*R)*d1)*(i+j*R)-((i+j*R)*d2)*(i-j*R) := by grind
    _ = _ := by rw [hd1,hd2]; grind

structure Sample where
  phase : Rat
  real : Rat
  imag : Rat

def before (s : Sample) := s.real^2+s.imag^2
def resonant (z : Rat) (s : Sample) := (z*s.phase*s.real)^2+(z*s.phase*s.imag)^2

/-- Every integer age dilation puts a fraction 1/R into the
sublattice of resonant angular labels for *any* finite preparation,
not just for a chosen basis vector. z is the inverse square root of R. -/
theorem resonance_probability (R z : Rat) (iz : R*z^2=1) (s : List Sample)
    (hp : ∀b∈s,b.phase^2=1) :
    R*(s.map (resonant z)).sum=(s.map before).sum := by
  induction s with
  | nil => simp <;> grind
  | cons h s ih =>
    have tail := ih (by intro b hb; exact hp b (List.mem_cons_of_mem _ hb))
    have p := hp h (by simp)
    simp only [List.map_cons,List.sum_cons]
    have row : R*resonant z h=before h := by
      unfold resonant before
      calc
        _ = (R*z^2)*h.phase^2*(h.real^2+h.imag^2) := by grind
        _ = _ := by rw [iz,p]; grind
    grind

end LQG.Phenomenology.ExponentialPastScalarTransport
