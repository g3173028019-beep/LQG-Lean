import Std
namespace LQG.Phenomenology.ThiemannClockFarVolumeTail
open Std Lean.Grind
def horner (z : Nat → Rat) : List Rat → Nat → Rat → Rat
| [], _, _ => 0
| a::c, i, x => a+(x-z i)*horner z c (i+1) x

theorem no_hidden_tape (z : Nat → Rat) (sep : ∀ i j, i<j → z j ≠ z i)
    (c : List Rat) (i : Nat)
    (h : ∀ j, j<c.length → horner z c i (z (i+j))=0) :
    ∀ x, horner z c i x=0 := by
  induction c generalizing i with
  | nil => intro x; rfl
  | cons a c ih =>
    have hh := h 0 (by simp)
    have ha : a=0 := by simp only [horner,Nat.add_zero] at hh; grind
    have ht : ∀ j, j<c.length → horner z c (i+1) (z ((i+1)+j))=0 := by
      intro j hj
      have hjj := h (j+1) (by simpa using hj)
      have e : i+(j+1)=(i+1)+j := by omega
      rw [e] at hjj
      have ns := sep i ((i+1)+j) (by omega)
      have dz : z ((i+1)+j)-z i ≠ 0 := by grind
      have inv := Field.mul_inv_cancel dz
      simp only [horner,ha] at hjj
      grind
    intro x
    have hx := ih (i+1) ht x
    simp [horner,ha,hx] <;> grind

def num (s : Rat) : List Rat → Rat
| [] => 1
| j::l => (s-j)*num s l
def den (s : Rat) : List Rat → Rat
| [] => 1
| j::l => (s+j+3)*den s l

theorem cauchy_reflection (s : Rat) (l : List Rat) :
    num (-s-3) l * num s l = den (-s-3) l * den s l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [num,den]
    calc
      _ = ((-s-3)-j)*(s-j)*(num (-s-3) l*num s l) := by grind
      _ = _ := by rw [ih];grind

def edge (d a : Rat) := 4*d^2/5-96*d*a/7+64*a^2
theorem finite_detector_tuning (d a : Rat) :
    edge d a = (4/5)*(d-60*a/7)^2+(256/49)*a^2 := by unfold edge;grind
theorem dark_ray_floor (a : Rat) :
    49*edge (60*a/7) a=4*edge 0 a := by unfold edge;grind

def p3 (x t : Rat) := 3*t^2*x+3*t*x^2-t+x^3
def p5 (x t : Rat) := 5*t^2*x^3-5*t^2*x+5*t*x^4-10*t*x^2+t+x^5-5*x^3
def lin (x t : Rat) := (5*x^2+1)*t+x^5+5*x^3
theorem jet_remainder (x t : Rat) :
    3*p5 x t-5*(x^2-1)*p3 x t= -2*lin x t := by unfold p3 p5 lin;grind
theorem cannot_cancel_three (x t : Rat) :
    (5*x^2+1)^2*p3 x t-
    lin x t*(3*x*(5*x^2+1)*t+(3*x^2-1)*(5*x^2+1)-3*x*(x^5+5*x^3))=
    3*x^3*(x^2+1)^3*(x^2+2) := by unfold p3 lin;grind
theorem critical_discriminant (x t : Rat) :
    12*x*p3 x t-(6*x*t+3*x^2-1)^2=3*x^4+6*x^2-1 := by unfold p3;grind
end LQG.Phenomenology.ThiemannClockFarVolumeTail
#print axioms LQG.Phenomenology.ThiemannClockFarVolumeTail.no_hidden_tape
#print axioms LQG.Phenomenology.ThiemannClockFarVolumeTail.cauchy_reflection
#print axioms LQG.Phenomenology.ThiemannClockFarVolumeTail.cannot_cancel_three
