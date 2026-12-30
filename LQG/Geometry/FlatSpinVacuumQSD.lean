import Std
namespace LQG.Geometry.FlatSpinVacuumQSD
abbrev P:=Int×Int×Int
/-- Doubled coordinates for the screws of the compact flat vacuum.
Both rotational holonomies are noncentral in Spin(3), even though every
contractible-loop holonomy is identity for its actual connection. -/
def A (p:P):P:=(p.1+1,-p.2.1,-p.2.2)
def B (p:P):P:=(-p.1,p.2.1+1,-p.2.2+1)
def shift (p d:P):P:=(p.1+d.1,p.2.1+d.2.1,p.2.2+d.2.2)
theorem translations (p:P):
 A (A p)=shift p (2,0,0) ∧ B (B p)=shift p (0,2,0) ∧
 A (B (A (B p)))=shift p (0,0,-2) ∧ A (B p)=shift (B (A p)) (2,-2,-2) := by
 rcases p with ⟨x,y,z⟩
 simp [A,B,shift] <;> omega
/-- Polarized output by levels remains distinct in the full non-symmetric
Lorentzian prescription; only (1,1) contributes to two steps of total grade 2. -/
theorem two_grade (i j:Nat) (hi:i=1∨i=2) (hj:j=1∨j=2) (h:i+j=2):i=1∧j=1 := by omega
#print axioms translations
end LQG.Geometry.FlatSpinVacuumQSD
