import LQG.Kinematics.GraphHolonomy
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
/-! A closed analytic carrier cannot be represented by independent endpoint
frames alone. On the universal covering of a genuine spatial circle the
frame has deck holonomy M. It gives an exact, noncommutative transport on
the entire winding groupoid. Paths are recorded by oriented lifts (s,t)
modulo simultaneous integer shift, not merely by their two spatial ends. -/
noncomputable section
namespace LQG.Kinematics.Graph.ClosedCircle
open Set

abbrev Phase := Ico (0:ℝ) 1
def phase (s : ℝ) : Phase := ⟨Int.fract s,Int.fract_nonneg _,Int.fract_lt_one _⟩
theorem phase_deck (s : ℝ) (n : ℤ) : phase (s+n)=phase s := by
  apply Subtype.ext; exact Int.fract_add_intCast _ _
theorem phase_on_cut (x : Phase) : phase x.val = x := by
  apply Subtype.ext;exact Int.fract_eq_self.mpr x.property

/-- A polynomial-in-sine/cosine analytic embedding of the clock circle
in the horizontal spatial plane, with period one. -/
def point (s : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (s*(2*Real.pi)),Real.sin (s*(2*Real.pi)),0)
theorem point_deck (s : ℝ) (n : ℤ) : point (s+n)=point s := by
  simp only [point,add_mul,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
theorem point_on_circle (s : ℝ) : (point s).1^2 + (point s).2.1^2=1 := Real.cos_sq_add_sin_sq _
abbrev Sample := (Phase → SU2) × SU2
def lifted (w : Sample) (s : ℝ) : SU2 := w.2 ^ (⌊s⌋ : ℤ) * w.1 (phase s)
def transport (w : Sample) (s t : ℝ) : SU2 := (lifted w s)⁻¹ * lifted w t

theorem frame_deck (w : Sample) (s : ℝ) (n : ℤ) : lifted w (s+n)=w.2^n*lifted w s := by
  simp only [lifted,Int.floor_add_intCast,phase_deck]
  rw [add_comm, zpow_add, mul_assoc]
theorem deck (w : Sample) (s t : ℝ) (n : ℤ) : transport w (s+n) (t+n)=transport w s t := by
  simp [transport,frame_deck,mul_assoc]
theorem constant (w : Sample) (s : ℝ) : transport w s s=1 := by simp [transport]
theorem cut (w : Sample) (s r t : ℝ) : transport w s r * transport w r t = transport w s t := by
  simp [transport,mul_assoc]
theorem reverse (w : Sample) (s t : ℝ) : transport w t s=(transport w s t)⁻¹ := by
  simp [transport]
theorem winding (w : Sample) (s : ℝ) (n : ℤ) :
    transport w s (s+n)=(w.1 (phase s))⁻¹*w.2^n*w.1 (phase s) := by
  unfold transport
  rw [frame_deck]
  have h : Commute (w.2 ^ (⌊s⌋:ℤ)) (w.2^n) := (Commute.refl w.2).zpow_zpow _ _
  unfold lifted
  calc
    _=(w.1 (phase s))⁻¹ * (((w.2 ^ (⌊s⌋:ℤ))⁻¹ * (w.2^n * w.2 ^ (⌊s⌋:ℤ))) * w.1 (phase s)) := by group
    _=_ := by rw [←h.eq,inv_mul_cancel_left,mul_assoc]

def rotateFrame (g : Phase → SU2) (w : Sample) : Sample :=
  (fun p=>w.1 p*(g p)⁻¹,w.2)
theorem gauge (g : Phase → SU2) (w : Sample) (s t : ℝ) :
    transport (rotateFrame g w) s t = g (phase s) * transport w s t * (g (phase t))⁻¹ := by
  simp only [transport,lifted,rotateFrame]
  group
theorem flat_cycle_iff (w : Sample) (s : ℝ) : transport w s (s+1)=1 ↔ w.2=1 := by
  rw [show s+1=s+((1:ℤ):ℝ) by norm_num,winding,zpow_one]
  group
#print axioms cut
#print axioms winding
#print axioms gauge
end LQG.Kinematics.Graph.ClosedCircle
