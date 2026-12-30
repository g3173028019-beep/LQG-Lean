import Std
/-! The winding group of a closed one-dimensional carrier is the
additive integers. This file gives the part of its representation theory
needed by the path transport without a Mathlib cache. The target is any
ordinary group, in particular SU(2); no commutativity of distinct
holonomies is assumed. -/
namespace LQG.Kinematics.ClosedCarrier

universe u
class Laws (G : Type u) [One G] [Mul G] [Inv G] : Prop where
  assoc : ∀ x y z : G, (x*y)*z=x*(y*z)
  unitL : ∀ x : G, 1*x=x
  unitR : ∀ x : G, x*1=x
  inverseL : ∀ x : G, x⁻¹*x=1
  inverseR : ∀ x : G, x*x⁻¹=1

section Group
variable {G : Type u} [One G] [Mul G] [Inv G] [Laws G]
open Laws
theorem inv_left (x y : G) : x⁻¹*(x*y)=y := by rw [←assoc,inverseL,unitL]
theorem inv_right (x y : G) : x*(x⁻¹*y)=y := by rw [←assoc,inverseR,unitL]
theorem cancelR {x y z : G} (e : x*z=y*z) : x=y := by
  have h:=congrArg (fun w=>w*z⁻¹) e
  simpa only [assoc,inverseR,unitR] using h
theorem inverse_of_product_one {x y : G} (h : x*y=1) : x⁻¹=y := by
  rw [←inv_left x y,h,unitR]
theorem inv_unit : (1:G)⁻¹=1 := inverse_of_product_one (unitL _)
theorem inv_inv (x : G) : x⁻¹⁻¹=x := inverse_of_product_one (inverseL _)
theorem inv_mul (x y : G) : (x*y)⁻¹=y⁻¹*x⁻¹ := by
  apply inverse_of_product_one
  simp only [assoc,inv_right,inverseR]
def natPower (g : G) : Nat → G
  | 0=>1
  | n+1=>g*natPower g n
theorem succR (g : G) (n : Nat) : natPower g (n+1)=natPower g n*g := by
  induction n with
  | zero=>simp only [natPower,unitL,unitR]
  | succ n ih=>change g*natPower g (n+1)=(g*natPower g n)*g;rw [ih,assoc]
def deckPower (g : G) : Int → G
  | .ofNat n=>natPower g n
  | .negSucc n=>(natPower g (n+1))⁻¹
theorem power_zero (g : G) : deckPower g 0=1 := rfl
theorem power_one (g : G) : deckPower g 1=g := unitR g
theorem power_step (g : G) (n : Int) : deckPower g (n+1)=deckPower g n*g := by
  cases n with
  | ofNat n=>exact succR g n
  | negSucc n=>
    cases n with
    | zero=>
      change 1=(g*1)⁻¹*g
      rw [unitR,inverseL]
    | succ n=>
      have step : (Int.negSucc (n+1))+1=Int.negSucc n := by omega
      rw [step]
      change (natPower g (n+1))⁻¹=(g*natPower g (n+1))⁻¹*g
      rw [inv_mul,assoc,inverseL,unitR]
/-- Recurrence on both positive and negative windings. Negative
steps are forced by cancellation, not by an extra boundary condition. -/
theorem steps_determine (g : G) {f h : Int → G} (base : f 0=h 0)
    (sf : ∀n,f (n+1)=f n*g) (sh : ∀n,h (n+1)=h n*g) (z : Int) : f z=h z := by
  have next (k:Int) : f k=h k → f (k+1)=h (k+1) := fun e=>by rw [sf,sh,e]
  have prev (k:Int) (e : f (k+1)=h (k+1)) : f k=h k := by
    rw [sf,sh] at e;exact cancelR e
  cases z with
  | ofNat n=>
    induction n with
    | zero=>exact base
    | succ n ih=>exact next (Int.ofNat n) ih
  | negSucc n=>
    induction n with
    | zero=>exact prev (-1) (by simpa using base)
    | succ n ih=>apply prev;simpa only [show (Int.negSucc (n+1))+1=Int.negSucc n by omega] using ih
theorem power_add (g : G) (m n : Int) : deckPower g (m+n)=deckPower g m*deckPower g n := by
  let f:=fun k=>deckPower g (m+k)
  let h:=fun k=>deckPower g m*deckPower g k
  apply steps_determine g (f:=f) (h:=h) _ _ _ n
  · simp only [f,h,Int.add_zero,power_zero,unitR]
  · intro k;change deckPower g (m+(k+1))=deckPower g (m+k)*g
    rw [←Int.add_assoc,power_step]
  · intro k;change deckPower g m*deckPower g (k+1)=(deckPower g m*deckPower g k)*g
    rw [power_step,assoc]
theorem conjugate_power (k g : G) (n : Int) :
    deckPower (k*g*k⁻¹) n=k*deckPower g n*k⁻¹ := by
  apply steps_determine (k*g*k⁻¹) (h:=fun n=>k*deckPower g n*k⁻¹) _ (power_step _) _ n
  · simp only [power_zero,unitR,inverseR]
  · intro n;simp only [power_step,assoc,inv_left]
#print axioms steps_determine
#print axioms power_add
#print axioms conjugate_power
end Group
end LQG.Kinematics.ClosedCarrier
