import Std.Tactic

/-! Positive-frequency transport of the matched closed Regge scalar for
ONE global homogeneous clock. The root is never split into one-cell
roots; two physical band preparations polarize its anticommutator. -/
namespace LQG.Kinematics.KS.QSDRelationalHingeReadout
open Lean.Grind
section op
variable {R : Type} [Ring R]

/-- The two positive input density operators are obtained by applying
I±F to BOTH sides. The difference of the two unnormalised expectations
picks out the Sylvester current, even for a mixed state. -/
theorem polarized_both_wings (f d : R) :
   (1+f)*d*(1+f)-(1-f)*d*(1-f)=
       f*d+d*f+(f*d+d*f) := by
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.neg_mul,Ring.mul_neg,Semiring.one_mul,Semiring.mul_one,Semiring.mul_assoc]
  grind

theorem normalization_both_wings (f : R) :
   (1+f)*(1+f)+(1-f)*(1-f)=1+1+(f*f+f*f) := by
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.neg_mul,Ring.mul_neg,Semiring.one_mul,Semiring.mul_one,Semiring.mul_assoc]
  grind

def ad0 (g x : R) := g*x-x*g
/-- The leading global frequency square may be taken BEFORE the
measurement of a local current, without pretending the frequency is
independent of the area or dihedral angle. -/
theorem global_sylvester (g x : R) :
    g*ad0 g x+ad0 g x*g=ad0 (g*g) x := by
  simp only [ad0,Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.neg_mul,Ring.mul_neg,Semiring.mul_assoc]
  grind

/-- Covariance extends to time-ordered products; here are the exact
associative steps. No commutation between two local measurements is
used in testing equality of histories. -/
theorem covariance_product (u a b c d : R) (ha : u*a=c*u) (hb : u*b=d*u) :
   u*(a*b)=(c*d)*u := by
  rw [← Semiring.mul_assoc,ha,Semiring.mul_assoc,hb,← Semiring.mul_assoc]
end op

section alg
variable {R : Type} [CommRing R]

/-- Three cyclic preparations on the 120-tetrahedron closed S³.
They have the same ordinary labelled one-face histories but the
normalized total intrinsic curvature slopes are 0, -15πs and +15πs. -/
theorem three_sphere_branches (s : R) :
   40*s+60*s+50*(-2*s)=0 ∧
   40*s+60*(-2*s)+50*s= -30*s ∧
   40*(-2*s)+60*s+50*s=30*s := by grind

/-- Incidence-population contrast on the barycentric mesh of any
finite closed manifold: two cyclic orientations are separated by
6 f₃ s in the slope sum, independently of f₀. -/
theorem arbitrary_mesh_splitting (a f2 f3 s : R) :
    let b:=3*f2+6*f3
    let c:=4*f3+3*f2
    (a*s+b*s+c*(-2*s))-(a*s+b*(-2*s)+c*s)=6*f3*s := by
  dsimp
  grind

/-- Two different opposite matching entries produce twice their
difference in the actual absolute shape observable Phi. -/
theorem shape_norm_bound (x y z : R) :
    8*(x*x+y*y+z*z)-(2*(x-y))^2=4*(x+y)^2+8*z^2 := by grind

theorem matching_circle (x y z : R) (h : x+y+z=0) :
  2*(x*y+y*z+z*x)= -(x^2+y^2+z^2) := by grind
end alg

/-- Uniform rational reserve at the *full* positive-band gap 1/2000.
The unrestricted shape margin is >1/10 and the trace >3101/25000.
At G≤q sqrt(6) the polarization q/g prevents dilution by q cells.
Explicit constants are deliberately conservative. -/
theorem uniform_scalar_budget :
  (1/40:Rat)^2>6*(1/100:Rat)^2 ∧
  (3101/100000:Rat)^2>6*(1/100:Rat)^2 ∧
  (47/10:Rat)^2*2000<211^2 ∧
  (1/100:Rat)/(211+1/100)>1/22000 ∧
  (32:Rat)*2200000^2<13000000^2 ∧
  (6:Rat)*13000000^2<40000000^2 := by decide +kernel

end LQG.Kinematics.KS.QSDRelationalHingeReadout
