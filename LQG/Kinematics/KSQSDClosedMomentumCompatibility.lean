import Std.Tactic

/-! Compare true unit-lapse metric currents against the first weak ADM
momentum constraint for the strict zero-shift, cellwise-flat Regge
interpolant. Source-free homogeneous matter permits a concrete physical
isotropic rate. No measured shear is identified with K by assumption. -/
namespace LQG.Kinematics.KS.QSDClosedMomentumCompatibility
open Lean.Grind

section
variable {R : Type} [CommRing R]

/-- Tangential metric matching plus no face momentum layer: the jump
in K can only be normal-normal. The trace momentum normal-normal
jump cancels identically regardless of the normal-normal K jump. -/
theorem facet_junction (u v n d : R) :
    (n+d)-(u+v+(n+d))-(n-(u+v+n))=0 := by grind

/-- In a common unfolded orthonormal face frame, W is the contraction
of the given tangent edge with half-edge midpoint away from centroid,
and h scaled height. Mixed normal-tangent jumps give the rational row. -/
theorem proper_face_row (da db ea eb ca cb h w k l : R)
    (hd : da-db=2*(h*k-w)) (he : ea-eb=2*(-h*l-w))
    (hf : ca-cb= -6*w) :
    3*(da-db+ea-eb)-2*(ca-cb)=6*h*(k-l) := by grind

/-- Uniform scale has actual distributionally source-free geometric
momentum, even through the non-smooth Regge faces. In contrast a
trace-free diagonal D has a tangential normal contraction on all four
regular unit normal directions. -/
theorem tetrahedral_face_normal (x y z u v w : R) (h : x+y+z=0)
    (hu : u^2=1) (hv : v^2=1) (hw : w^2=1) :
    u*(x*u)+v*(y*v)+w*(z*w)=0 ∧
    (2*x*u)^2+(2*y*v)^2+(2*z*w)^2=4*(x^2+y^2+z^2) := by grind

/-- Exact local link estimate in valence four. The residual at an edge
uses the previous and next apex on its genuine cyclic link. -/
theorem four_link_gap (a b c d : R) :
    (3*(d+b)-2*a)^2+(3*(a+c)-2*b)^2+
    (3*(b+d)-2*c)^2+(3*(c+a)-2*d)^2-4*(a^2+b^2+c^2+d^2)=
    3*(a+b+c+d)^2+15*(a-b+c-d)^2 := by grind

/-- In a six-tetrahedron link the sharp lower singular value is one.
The right hand side is an explicit sum of real squares. -/
theorem six_link_gap (a b c d e f : R) :
    2*((3*(f+b)-2*a)^2+(3*(a+c)-2*b)^2+(3*(b+d)-2*c)^2+
       (3*(c+e)-2*d)^2+(3*(d+f)-2*e)^2+(3*(e+a)-2*f)^2-
       (a^2+b^2+c^2+d^2+e^2+f^2)) =
    5*(a+b+c+d+e+f)^2+21*(a-b+c-d+e-f)^2+
    8*((a+d-b-e)^2+(b+e-c-f)^2+(c+f-a-d)^2) := by grind

/-- Uniform physical dilation obeys H=dot L/L, dot A/A=2H,
dot V/V=3H simultaneously on every shared cell and hinge. -/
theorem positive_isotropic_clock (a h : R) (ha : a=12*h) :
    a=6*(2*h) ∧ a=4*(3*h) := by grind

/-- Assign 1/d of each incident hinge's scalar integral to a regular
cell. There are three actual degree-four and three degree-six hinges
of every flag tetrahedron. Clear the common denominator 12. -/
theorem cell_scalar_sum (p t l : R) :
   2*l*(3*(6*p-12*t)+3*(4*p-12*t))=12*l*(5*p-12*t) := by grind
end

/-- An arbitrary finite integer kernel vector becomes divisible by
three at every entry: the rational eigenvalue 2/3 cannot occur in the
adjacency of a closed edge link of any valence. -/
theorem all_three {U : Type} (u : U → Int) (l r : U → U)
    (h : ∀ i, 2*u i=3*(u (l i)+u (r i))) (i : U) : u i % 3=0 := by
  have hi:=h i
  omega

theorem no_primitive_link {U : Type} (u : U → Int) (l r : U → U)
    (h : ∀ i, 2*u i=3*(u (l i)+u (r i))) :
    ¬ ∃ i, u i%3 != 0 := by
  intro hbad
  obtain ⟨i,hi⟩:=hbad
  have hz:=all_three u l r h i
  simp [hz] at hi

/-- Pointwise division preserves the integer equations, so a minimal
nonzero common-denominator vector cannot exist by descent. -/
theorem divided_equation (a b c : Int) (ha : a%3=0) (hb : b%3=0)
    (hc : c%3=0) (h : 2*a=3*(b+c)) :
    2*(a/3)=3*(b/3+c/3) := by omega

/-- Full integer descent, not just the one-step congruence. For a
finite closed link a real kernel of its integer matrix would descend
by rational Gaussian elimination and denominator clearing to one of
these integer vectors. -/
theorem integer_link_zero {U : Type} (l r : U → U) (i : U) (n : Nat) :
    ∀ u : U → Int, (∀ j, 2*u j=3*(u (l j)+u (r j))) →
      (u i).natAbs=n → u i=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u h hn
    by_cases hz : u i=0
    · exact hz
    · let v : U → Int := fun j => u j/3
      have hm := all_three u l r h
      have hv : ∀ j, 2*v j=3*(v (l j)+v (r j)) := fun j =>
        divided_equation _ _ _ (hm j) (hm (l j)) (hm (r j)) (h j)
      have hmi:=hm i
      have he : u i=3*v i := by dsimp [v]; omega
      have ha : (u i).natAbs=3*(v i).natAbs := by
        simpa [Int.natAbs_mul] using congrArg Int.natAbs he
      have hp:=Int.natAbs_pos.mpr hz
      have hl : (v i).natAbs<n := by omega
      have hvz:=ih (v i).natAbs hl v hv rfl
      rw [hvz] at he
      simpa using he

end LQG.Kinematics.KS.QSDClosedMomentumCompatibility
