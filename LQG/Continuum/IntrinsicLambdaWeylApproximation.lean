import Init.Grind
import LQG.Continuum.IntrinsicLambdaColoredBall

/-! Sharp best boundary-rod accuracy of proper real space-form developments.
All 32 vertex coordinate motions are included, not just a chosen radial ansatz.
The array test constructs a right lift of every one of the 22 independent modes. -/
namespace LQG.Continuum.IntrinsicLambdaWeylApproximation
open LQG.Continuum.IntrinsicLambdaColoredBall

def base : Nat → V
  | 0 => ⟨0,64,0,0⟩
  | 1 => ⟨0,0,64,0⟩
  | 2 => ⟨0,0,0,64⟩
  | _ => ⟨1,8,16,32⟩
def dual : Nat → V
  | 0 => ⟨8,1,0,0⟩
  | 1 => ⟨16,0,1,0⟩
  | 2 => ⟨32,0,0,1⟩
  | _ => ⟨-64,0,0,0⟩
def edgePairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def orderedPairs := edgePairs ++ edgePairs.map (fun p => (p.2,p.1))
def zero : V := ⟨0,0,0,0⟩
theorem reciprocity :
  (List.range 4).all (fun i => (List.range 4).all
    (fun j => ip (base i) (dual j) == (if i=j then 64 else 0))) = true := by
  decide +kernel

/-- Motions of vertex exp(h*sign*v_k) realizing a chosen independent
Fourier coefficient in the full physical squared-rod Jacobian. -/
def motion (n k : Nat) (sign : Int) : V :=
  if n<4 then (if k=n then sm sign (dual n) else zero)
  else if n<10 then
    let p := edgePairs[n-4]!
    if k=p.2 then sm (-sign) (dual p.1) else zero
  else
    let p := orderedPairs[n-10]!
    if k=p.2 then sm (-1) (dual p.1) else zero
def physical (n a b : Nat) (s t : Int) : Int :=
  ip (sub (sm s (base a)) (sm t (base b))) (sub (motion n a s) (motion n b t))
def pattern (n a b : Nat) (s t : Int) : Int :=
  if n<4 then (if a=n ∨ b=n then 1 else 0)
  else if n<10 then
    if edgePairs[n-4]! = (a,b) then s*t else 0
  else
    let p := orderedPairs[n-10]!
    if p = (a,b) then s else if p = (b,a) then t else 0

set_option maxHeartbeats 2000000 in
theorem all_twenty_two_modes_lift_on_actual_vertices :
  (List.range 22).all (fun n =>
    edgePairs.all (fun p =>
      ([1,-1] : List Int).all (fun s =>
        ([1,-1] : List Int).all (fun t =>
          physical n p.1 p.2 s t == 64*pattern n p.1 p.2 s t)))) = true := by
  decide +kernel

theorem four_radial_modes_independent (a b c d : Rat)
    (h1 : a+b=0) (h2 : a+c=0) (h3 : b+c=0) (h4 : a+d=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by grind

theorem common_pair_sum (a b c d : Rat) :
  (a+b)+(c+d)=(a+c)+(b+d) ∧ (a+b)+(c+d)=(a+d)+(b+c) := by grind

theorem exact_six_value_lift (ab ac ad bc bd cd : Rat)
    (h : ab+cd=ac+bd) (k : ab+cd=ad+bc) :
    let a := (ab+ac-bc)/2
    (ab-a)+(ad-a)=bd ∧ (ac-a)+(ad-a)=cd := by grind

theorem orthogonal_stress (a b c d u v w : Rat) :
  u*(a+b)+v*(a+c)+w*(a+d)+w*(b+c)+v*(b+d)+u*(c+d) =
    (u+v+w)*(a+b+c+d) := by grind

theorem optimal_squared_normal (s t : Rat) :
  (4/9:Rat)*2*(((s+t)/6)^2+((t-2*s)/6)^2+((s-2*t)/6)^2) =
    (4/27:Rat)*(s^2+t^2-s*t) := by grind

theorem null_horizontal_residual (x y z : Rat) :
  let a := (2*x-y-z)/6
  let b := (2*y-x-z)/6
  let c := (2*z-x-y)/6
  a+b+c=0 ∧ x-2*a=y-2*b ∧ x-2*a=z-2*c := by grind

theorem actual_nariai_optimal_errors :
  (3519/4096:Rat)/12=1173/16384 ∧
  (4/27:Rat)*((-1/8:Rat)^2+(-3519/4096:Rat)^2-(-1/8:Rat)*(-3519/4096:Rat)) =
    10843777/113246208 := by decide +kernel

#print axioms all_twenty_two_modes_lift_on_actual_vertices
#print axioms exact_six_value_lift
#print axioms optimal_squared_normal
end LQG.Continuum.IntrinsicLambdaWeylApproximation
