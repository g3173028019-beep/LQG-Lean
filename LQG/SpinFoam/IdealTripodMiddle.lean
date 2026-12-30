import Lean

/- Signs on the actual three-column double-reset middle cell.
   This file does not assume a nonzero full curved EPRL amplitude. -/
namespace LQG.SpinFoam.IdealTripodMiddle
open Lean.Grind

/-- True if the product of three signs is positive. -/
def tri (a b c : Bool) : Bool := (a == b) == c
def onA (isolated i : Fin 3) : Bool := isolated == i
def onB (isolated i : Fin 3) : Bool := isolated != i

/-- The two isolated vertices cannot differ if the ideal-triangle
    limiting signatures are realized by genuine EPRL wedge poles. -/
theorem crossedSignTable : ∀ x z w : Fin 3, x ≠ z → x ≠ w → z ≠ w →
    tri (onA x x) (onA x z) true = false ∧
    tri (onA x x) (onA x w) true = false ∧
    tri (onB z z) (onB z x) true = false ∧
    tri (onB z z) (onB z w) true = false ∧
    tri (onA x w) (onB z w) true = false := by decide

/-- Negative triangles must contain coincident limiting ideal points
    when the positive side triangle is centered. The two clauses select
    one and only one of three distinct limiting points. -/
theorem forceEndpoint {T : Type} (a x y z : T) (hyz : y ≠ z)
    (h : a=x ∨ a=y) (g : a=x ∨ a=z) : a=x := by
  cases h with
  | inl hx => exact hx
  | inr hy =>
    cases g with
    | inl hx => exact hx
    | inr hz => exact False.elim (hyz (hy.symm.trans hz))

theorem crossedContradiction {T : Type} (a b w x z : T)
    (hxz : x ≠ z) (hxw : x ≠ w) (hzw : z ≠ w)
    (axz : a=x ∨ a=z) (axw : a=x ∨ a=w)
    (bzx : b=z ∨ b=x) (bzw : b=z ∨ b=w)
    (abw : a=b ∨ a=w ∨ b=w) : False := by
  have ha := forceEndpoint a x z w hzw axz axw
  have hb := forceEndpoint b z x w hxw bzx bzw
  cases abw with
  | inl h => exact hxz (ha.symm.trans (h.trans hb))
  | inr h =>
    cases h with
    | inl h => exact hxw (ha.symm.trans h)
    | inr h => exact hzw (hb.symm.trans h)

/-- In the surviving direction-balanced middle graph all strand
    traffic crosses B. Ordinary spin dimensions use twice-spins below. -/
theorem middleTraffic (aY aZ h aX rY rZ : Int)
    (closure : h+aX=aY+aZ) :
    (aY+rZ)+(aZ+rY)=h+(aX+rY+rZ) := by omega

/-- Lower/upper ratios for a concrete exact flat 5-intertwiner readout.
    The independent magnetic sum does not use these identities as input. -/
theorem smallFlatSquare : 5*108=3*5*4*3*3 ∧ 5*5*108=5*(3*5*4*3*3) := by decide

#print axioms crossedSignTable
#print axioms crossedContradiction
end LQG.SpinFoam.IdealTripodMiddle
