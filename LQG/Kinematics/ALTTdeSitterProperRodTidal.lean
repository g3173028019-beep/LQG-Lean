import LQG.Kinematics.ALTTdeSitterUVSoftGraph
import LQG.Kinematics.WilsonFrickeCharacterBody

/-! Proper-area SU(2) loops on a tensor-perturbed spatially flat de Sitter slice.
The spin-two pair contains both independent transverse polarizations. We compute
the coordinate curvature and the change of proper area bivector separately.
Consequently an undifferentiated frozen perturbation is absent from the local
proper-loop coefficient, although it is present in the coordinate connection. -/
namespace LQG.Kinematics.TTProperDeSitter
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R : Type} [CommRing R]

/-- The xy tensor block [[u,v],[v,-u]] for propagation along z.
The same pair type represents real/imaginary parts in the helicity calculation. -/
@[ext] structure Pair2 (R : Type) where
  u : R
  v : R

def add (s t : Pair2 R) : Pair2 R := ⟨s.u+t.u,s.v+t.v⟩
def mul (c : R) (s : Pair2 R) : Pair2 R := ⟨c*s.u,c*s.v⟩
def rot (s : Pair2 R) : Pair2 R := ⟨-s.v,s.u⟩
def nil2 : Pair2 R := ⟨0,0⟩

/-- Background-orthonormal coordinate components of the real connection
variation: rot(Du) + gamma * (dot u + H u), with u = h/2. -/
def coordA (g H : R) (u du vel : Pair2 R) : Pair2 R :=
  add (rot du) (mul g (add vel (mul H u)))

/-- Curl of the connection and the non-Abelian background commutator. -/
def coordB (g H : R) (u du ddu vel dvel : Pair2 R) : Pair2 R :=
  add (rot (coordA g H du ddu dvel)) (mul (-(g*H)) (coordA g H u du vel))

/-- The same magnetic curvature, evaluated using the actual proper area
bivector. At first order det(e) has no TT variation, but e changes. -/
def properB (g H : R) (u du ddu vel dvel : Pair2 R) : Pair2 R :=
  add (coordB g H u du ddu vel dvel) (mul ((g*H)^2) u)

/-- This is an identity of independent spatial jets, not a statement
that assumes a mode equation or sets derivatives to zero. -/
theorem physical_jet (g H : R) (u du ddu vel dvel : Pair2 R) :
    properB g H u du ddu vel dvel =
    add (mul (-1) ddu) (add (mul g (rot dvel)) (mul (-(g^2*H)) vel)) := by
  apply Pair2.ext <;> dsimp [properB,coordB,coordA,add,mul,rot] <;> grind

theorem frozen_coordinate_vs_proper (g H : R) (u : Pair2 R) :
    coordB g H u nil2 nil2 nil2 nil2 = mul (-(g*H)^2) u ∧
    properB g H u nil2 nil2 nil2 nil2 = nil2 := by
  constructor <;> apply Pair2.ext <;> dsimp [properB,coordB,coordA,add,mul,rot,nil2] <;> grind

/-- Complex helicity mode: remove the common phase and constant mode
normalization; x = k/(a H). The time derivative in proper time is
-H*x^2 times the same common phase. -/
def bdMetric (x : R) : Pair2 R := ⟨1,-x⟩
def bdVelocity (H x : R) : Pair2 R := ⟨-H*x^2,0⟩
def helicityReadout (g H s p : R) (h vel : Pair2 R) : Pair2 R :=
  add (mul (p^2) h) (mul (g*s*p-g^2*H) vel)

theorem tidal_transfer (g H s x : R) :
    helicityReadout g H s (H*x) (bdMetric x) (bdVelocity H x) =
    mul ((H*x)^2) ⟨1+g^2-g*s*x,-x⟩ := by
  apply Pair2.ext <;> dsimp [helicityReadout,bdMetric,bdVelocity,add,mul] <;> grind

def reducedPower (g s x : R) : R := (1+g^2-g*s*x)^2+x^2
theorem helicity_sum (g x : R) :
    reducedPower g 1 x + reducedPower g (-1) x =
    2*(1+g^2)*(1+g^2+x^2) := by
  dsimp [reducedPower]; grind
theorem helicity_diff (g x : R) :
    reducedPower g 1 x - reducedPower g (-1) x =
    -4*(1+g^2)*g*x := by
  dsimp [reducedPower]; grind

/-- A finite homogeneous Wilson rectangle: for arbitrary unit edge
holonomies p,q of physical rods, the actual SU(2) commutator trace depends
only on the two edge-vector norms and their relative angle. -/
theorem finite_rectangle (p q : Q R) (hp : p.norm=1) (hq : q.norm=1) :
    (Fricke.commutator p q).tr =
    2-4*(p.v.dot p.v*(q.v.dot q.v)-(p.v.dot q.v)^2) := by
  rw [Fricke.actual_commutator p q hp hq,Fricke.true_defect p q hp hq]
  unfold Fricke.normCross
  rw [V.cross_gram,V.dot_comm q.v p.v]
  grind

#print axioms physical_jet
#print axioms frozen_coordinate_vs_proper
#print axioms tidal_transfer
#print axioms helicity_sum
#print axioms helicity_diff
#print axioms finite_rectangle
end LQG.Kinematics.TTProperDeSitter
