import Init.Grind
/-! Equal transverse widths, distinct longitudinal Kasner direction.
Frozen raw 24-simplex coefficient identity and two-time TT shape witness. -/
namespace LQG.Continuum.ReggeKasnerHelicity
def raw (a b A B C D E : Rat) :=
    (-a-b)*(A^2+B^2)+2*a*(A+B)*C-2*a*C^2+2*b*(A*D+B*E)-b*(D^2+E^2)
theorem square_split (a b A B C D E : Rat) :
    raw a b A B C D E =
      -(a/2)*((A-B)^2+(2*C-A-B)^2)-b*((D-A)^2+(E-B)^2) := by
  unfold raw
  grind
theorem cross_noncommuting (p q r s : Rat) :
    p*s-q*r-(r*q-s*p)=2*(p*s-q*r) := by grind
theorem common_frame_symplectic (a b c d x y u v : Rat) :
    (a*x+b*y)*(c*u+d*v)-(a*u+b*v)*(c*x+d*y)
      = (a*d-b*c)*(x*v-u*y) := by grind
theorem no_conjugacy_margin :
    (13/10:Rat)^4<(71/50:Rat)^3 ∧
    (71/50:Rat)*(2*(3/4:Rat)*(21/50:Rat))^2<1 := by decide +kernel
#print axioms square_split
#print axioms common_frame_symplectic
end LQG.Continuum.ReggeKasnerHelicity
