import Std
namespace LQG.Canonical.HusainKucharPhysicalVolume
abbrev Spin := Bool → Bool → Bool → Bool → Int
def eps (a b:Bool):Int := if a=b then 0 else if a then -1 else 1
def pair12 : Spin := fun a b c d=>eps a b*eps c d
def pair13 : Spin := fun a b c d=>eps a c*eps b d
def cycleDiff (f:Spin):Spin := fun a b c d=>f b c a d-f c a b d
theorem chiralitySquare : ∀ a b c d:Bool,
 cycleDiff (cycleDiff pair12) a b c d= -3*pair12 a b c d ∧
 cycleDiff (cycleDiff pair13) a b c d= -3*pair13 a b c d := by decide +kernel
theorem independentWitness : pair12 false true false true=1 ∧ pair13 false true false true=0 ∧ pair12 false false true true=0 ∧ pair13 false false true true=1 := by decide +kernel
abbrev V := Int×Int×Int
def det (a b c:V):Int := a.1*(b.2.1*c.2.2-b.2.2*c.2.1)-a.2.1*(b.1*c.2.2-b.2.2*c.1)+a.2.2*(b.1*c.2.1-b.2.1*c.1)
def ray (i:Fin 4):V := if i=0 then (1,0,0) else if i=1 then (0,1,0) else if i=2 then (0,0,1) else (-1,-1,-1)
theorem orientation : det (ray 0) (ray 1) (ray 2)=1 ∧ det (ray 0) (ray 1) (ray 3)= -1 ∧ det (ray 0) (ray 2) (ray 3)=1 ∧ det (ray 1) (ray 2) (ray 3)= -1 := by decide +kernel
#print axioms chiralitySquare
#print axioms orientation
end LQG.Canonical.HusainKucharPhysicalVolume
