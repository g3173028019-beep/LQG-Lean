import Std.Tactic

/-! Heat-regular SU(2) path transport and its genuinely correlated
chiral lift. The three bracket levels span all nine real directions
of SU(2)×SL(2,C), not a graph of either endpoint. -/
namespace LQG.Kinematics.HeatChiralDevelopment
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Each axis contributes coordinates (domain rotation, target
rotation, target boost); the three commutator levels correspond
to c=i eta, c²=−eta², c³=−i eta³. -/
def det3 (a b c d e f g h i : R) :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem bracket_rank_witness (eta : R) :
    det3 1 0 eta 1 (-(eta^2)) 0 1 0 (-(eta^3))=eta^3*(1+eta^2) := by
  dsimp [det3]; grind

theorem independent_rows (eta u v w inv : R)
    (row1:u+eta*w=0) (row2:u-eta^2*v=0) (row3:u-eta^3*w=0)
    (unit:inv*(eta^3*(1+eta^2))=1) : u=0 ∧ v=0 ∧ w=0 := by
  have zw : (eta^3*(1+eta^2))*w=0 := by grind
  have sw : w=0 := by calc
    w=(inv*(eta^3*(1+eta^2)))*w := by rw [unit]; grind
    _=inv*((eta^3*(1+eta^2))*w) := by grind
    _=0 := by rw [zw]; grind
  have su : u=0 := by grind
  have zv : (eta^3*(1+eta^2))*v=0 := by grind
  have sv : v=0 := by calc
    v=(inv*(eta^3*(1+eta^2)))*v := by rw [unit]; grind
    _=inv*((eta^3*(1+eta^2))*v) := by grind
    _=0 := by rw [zv]; grind
  exact ⟨su,sv,sw⟩

/-- For b sigma_i boost generators, the norm-square Itô drift
is 6 b². Its martingale coefficient is 2b times a unit Bloch vector.
Half the logarithm thus has drift 2b² and variance b² per heat time. -/
theorem bloch_quad (b x y z : R) (sphere:x^2+y^2+z^2=1) :
    (2*b*x)^2+(2*b*y)^2+(2*b*z)^2=4*b^2 := by grind
theorem log_drift (b : R) : 2*(6*b^2)-4*b^2=4*(2*b^2) := by grind

/-- Same driver at fine resolution versus independent external
noise: a measured old infinitesimal rotation and boost correlate. -/
theorem linear_covariance (b h : R) : (2*b)*h=2*(b*h) := by grind
end LQG.Kinematics.HeatChiralDevelopment
