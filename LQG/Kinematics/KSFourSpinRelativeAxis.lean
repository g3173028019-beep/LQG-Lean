import LQG.Kinematics.KSFourSpinLittleGroups
/-! Genuine SU(2) torus action on the four charged slots when a
single scalar reference selects an *oriented* direction on spatial
S³. One rational unit phase distinguishes every nonzero magnetic
weight; all unit phases fix each of the six weight-zero entries.
The central-only case uses the actual fourfold centre sign. -/
namespace LQG.Kinematics.KS.MagneticFour.AxisReference
abbrev C (R:Type):=R×R
variable {R:Type}[Lean.Grind.CommRing R]
def mul (u v:C R):C R:=(u.1*v.1-u.2*v.2,u.1*v.2+u.2*v.1)
def con (u:C R):C R:=(u.1,-u.2)
def n2 (u:C R):R:=u.1*u.1+u.2*u.2
def diag (z:C R):Bool→C R | false=>z | true=>con z
def tetrad (u:C R)(w:Word):C R:=
 mul (mul (diag u w.a) (diag u w.b)) (mul (diag u w.c) (diag u w.d))
def ones (w:Word):Nat:=w.a.toNat+w.b.toNat+w.c.toNat+w.d.toNat
theorem true_zero_weight (z:C R)(w:Word)(weight:ones w=2):
 tetrad z w=(n2 z*n2 z,0):=by
 obtain ⟨a,b,c,d⟩:=w
 cases a <;> cases b <;> cases c <;> cases d <;>
   simp [ones,Bool.toNat] at weight <;> apply Prod.ext <;>
   dsimp [tetrad,mul,diag,con,n2] <;> grind
theorem every_axis_rotation (z:C R)(un:n2 z=1)(w:Word)(weight:ones w=2):
 tetrad z w=(1,0):=by rw [true_zero_weight z w weight,un];apply Prod.ext <;> grind
/-- The determinant-one rational rotation diag((3+4i)/5,(3−4i)/5).
625 times its four-slot eigenvalue, with no trigonometric approximation. -/
def num (w:Word):C Int:=tetrad (3,4) w
def deficit (w:Word):Int:=n2 ((num w).1-625,(num w).2)
theorem exact_separation (w:Word):
 deficit w=(if ones w=2 then 0 else if ones w=1 ∨ ones w=3 then 1000000 else 1440000):=by
 obtain ⟨a,b,c,d⟩:=w
 cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem fixed_modes (w:Word):num w=(625,0) ↔ ones w=2:=by
 obtain ⟨a,b,c,d⟩:=w
 cases a <;> cases b <;> cases c <;> cases d <;> decide
def support:List Word:=[⟨false,false,true,true⟩,⟨false,true,false,true⟩,
 ⟨false,true,true,false⟩,⟨true,false,false,true⟩,⟨true,false,true,false⟩,⟨true,true,false,false⟩]
theorem six_polarizations (w:Word):ones w=2 ↔ w∈support:=by
 obtain ⟨a,b,c,d⟩:=w
 cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem counts:support.Nodup ∧ support.length=6:=by decide
theorem central_spin_rotation (w:Word):tetrad ((-1:R),0) w=(1,0):=by
 obtain ⟨a,b,c,d⟩:=w
 cases a <;> cases b <;> cases c <;> cases d <;>
   apply Prod.ext <;> dsimp [tetrad,mul,diag,con] <;> grind
#print axioms every_axis_rotation
#print axioms exact_separation
#print axioms six_polarizations
#print axioms central_spin_rotation
end LQG.Kinematics.KS.MagneticFour.AxisReference
