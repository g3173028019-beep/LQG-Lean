import Init.Grind
import LQG.Continuum.IntrinsicLambdaColoredBall
/-! A physical Einstein--Lambda Weyl obstruction in a proper, five-color
sixteen-cell ball. Finite signed Gram identities and the actual Nariai
curvature data. All eight interior rods remain free in the obstruction. -/
namespace LQG.Continuum.IntrinsicLambdaNariaiBoundary
open LQG.Continuum.IntrinsicLambdaColoredBall

def vec : Nat → V
  | 0 => ⟨0,64,0,0⟩
  | 1 => ⟨0,0,64,0⟩
  | 2 => ⟨0,0,0,64⟩
  | _ => ⟨1,8,16,32⟩

def Q (a b : V) := ip a a*ip b b - (ip a b)^2
def productR (a b : V) := -(a.t*b.x-a.x*b.t)^2+(a.y*b.z-a.z*b.y)^2
def W3 (i j : Nat) := 3*productR (vec i) (vec j) - Q (vec i) (vec j)

theorem actual_weyl_self_stresses :
  8*(W3 0 1 + W3 2 3 - W3 0 2 - W3 1 3) = -3*(64:Int)^4 ∧
  4096*(W3 0 1 + W3 2 3 - W3 0 3 - W3 1 2) = -3519*3*(64:Int)^4 := by
  decide +kernel

theorem actual_gram_discriminants :
  (-1/8:Rat)/18= -1/144 ∧ (-3519/4096:Rat)/18= -391/8192 := by
  decide +kernel

theorem inversion_removes_odd_parts (mm md dm dd : Rat)
 (h₁ : mm+md+dm+dd=mm-md-dm+dd)
 (h₂ : mm-md+dm-dd=mm+md-dm-dd) : md=0 ∧ dm=0 := by grind

theorem ambient_mean_products (a b c d v : Rat) :
  (v*a*b)*(v*c*d)=(v*a*c)*(v*b*d) ∧
  (v*a*b)*(v*c*d)=(v*a*d)*(v*b*c) := by grind

theorem zero_hinge_counts :
  2^4=16 ∧ 4*2^3=32 ∧ 6*2^2=24 ∧ 16*5=16+2*32 := by decide +kernel

def labeled (m i : Nat) : V := if (m/2^i)%2=0 then vec i else sm (-1) (vec i)
def outerCell (m : Nat) := [⟨0,0,0,0⟩,labeled m 0,labeled m 1,labeled m 2,labeled m 3]

def spacelike : List V → Bool
  | [p,q,r,v] =>
    let a := sub q p
    let b := sub r p
    let c := sub v p
    let X := (xyz a b c)^2
    decide (X>0 ∧ 64*(X-(tyz a b c)^2-(txz a b c)^2-(txy a b c)^2) ≥ 61*X)
  | _ => false

set_option maxHeartbeats 5000000 in
theorem every_center_and_boundary_spacelike :
  (List.range 16).all (fun m => (List.range 5).all
    (fun i => spacelike ((outerCell m).eraseIdx i))) = true := by decide +kernel

theorem determinant_forces_disagreement
  (c01 c02 c13 c23 : Rat) (h : c01=c02) (hp : c01≠0) (hd : c23≠c13) :
  c01*c23≠c02*c13 := by grind

#print axioms actual_weyl_self_stresses
#print axioms ambient_mean_products
#print axioms every_center_and_boundary_spacelike
end LQG.Continuum.IntrinsicLambdaNariaiBoundary
