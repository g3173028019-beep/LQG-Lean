import Std
namespace LQG.Phenomenology.ThiemannHalfOffsetAffineCap
open Std Lean.Grind
/-- Bare volume Laplace-Jacobi moments. -/
theorem three_volume_mellin (q : Rat) :
    let a:=4*q
    let b:=4*q*a/3+1
    let c:=4*q*b/5+a
    let d:=4*q*c/7+b
    105*(7-3*b+d)=525-832*q^2+256*q^4 := by grind
/-- [L,J²-r/8]-2(J²-r/8)=r/8. -/
theorem square_defect (r j2 jr rj : Rat) :
    (2*j2-(jr+rj)/8)-(r-(jr+rj))/8-2*(j2-r/8)=r/8 := by grind
private def base (j : Nat) : Rat :=
  match j with
  | 0 => 7
  | 2 => -3
  | 4 => 1
  | _ => 0
private def n (j : Nat) : Rat := (2*(j : Rat)+1)/2
private def g : Rat := 361/6400
private def density (j : Nat) : Rat :=
  let k:=n j
  (1/2-3*g/2+(if j=0 then (1+g)/(16*k*k) else 0))*base j+
  g*(k+1/2)/k*base (j+1) +
  (if j=0 then 0 else g*(k-1/2)/k*base (j-1)) -
  (1+g)*(k+1)/(4*k)*base (j+2) -
  (if j<2 then 0 else (1+g)*(k-1)/(4*k)*base (j-2))
private def moment (a b : Nat → Rat) : Rat :=
  ((List.range 7).map (fun j => n j*a j*b j)).sum
theorem raw_three_volume_certificate :
    moment base base=103/2 ∧
    moment base density/(moment base base)=2562439/2636800 ∧
    moment density density/(moment base base)-(2562439/2636800 : Rat)^2=
      1064662764366391/104395004313600000 := by decide +kernel
theorem physical_margin :
    let d : Rat := 2562439/2636800
    let e : Rat := 13942/1000000
    1/(4*(1+g))<24218/100000 ∧
       4*(24218/100000 : Rat)<d-2*e*(101/1000)-(d+5*g)*e^2 := by decide +kernel
end LQG.Phenomenology.ThiemannHalfOffsetAffineCap
#print axioms LQG.Phenomenology.ThiemannHalfOffsetAffineCap.raw_three_volume_certificate
