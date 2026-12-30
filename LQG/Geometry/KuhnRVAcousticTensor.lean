import Std
namespace LQG.Geometry.KuhnRVAcousticTensor
abbrev V:=Int × Int × Int
def ex : V := (1,0,0)
def ey : V := (0,1,0)
def ez : V := (0,0,1)
def body : V := (1,1,1)
def add (v w : V) : V := (v.1+w.1,v.2.1+w.2.1,v.2.2+w.2.2)
def mul (a : Int) (v : V) : V := (a*v.1,a*v.2.1,a*v.2.2)
def sub (v w:V) : V := add v (mul (-1) w)
def dot (v w:V) : Int := v.1*w.1+v.2.1*w.2.1+v.2.2*w.2.2
def ord : Array (V×V×V) := #[(ex,ey,ez),(ex,ez,ey),(ey,ex,ez),(ey,ez,ex),(ez,ex,ey),(ez,ey,ex)]
def normal : Array V := #[ex,ey,ez,sub ex ey,sub ex ez,sub ey ez]
def centre (t : Nat) : V :=
  let (a,b,c):=ord[t]!
  add (add (mul 3 a) (mul 2 b)) c
def across (t face : Nat) : V :=
  let (a,b,c):=ord[t]!
  let ports := #[add body a, mul (-1) (add body c), sub b a, sub c b]
  ports[face]!
/-- A crossed integer hyperplane; centroids are represented in quarter lattice units. -/
def jump (t face n : Nat) : Int :=
  (dot normal[n]! (add (centre t) (across t face)))/4 - (dot normal[n]! (centre t))/4
def one (t f : Nat) : Int := ((List.range 6).map fun n => (jump t f n)^2).sum
def covector (t f : Nat) : V :=
  ((List.range 6).map fun n => mul (jump t f n) normal[n]!).foldl add (0,0,0)
def divergence (t : Nat) : V := ((List.range 4).map (covector t)).foldl add (0,0,0)
theorem one_wall : ∀ t : Fin 6, ∀ f : Fin 4, one t.val f.val=1 := by decide +kernel
theorem balanced : ∀ t : Fin 6, divergence t.val=((0,0,0):V) := by decide +kernel
theorem two_faces_per_direction : ∀ n : Fin 6,
  ((List.range 6).map fun t => ((List.range 4).map fun f => (jump t f n.val)^2).sum).sum=4 := by decide +kernel
section Tensor
open Lean.Grind
variable {R:Type} [CommRing R]
/-- Inverse of the observed acoustic tensor is linear in all six face resistances. -/
def applyResistance (a b c xy xz yz u v w:R) : R×R×R :=
  (a*u+xy*(u-v)+xz*(u-w), b*v+xy*(v-u)+yz*(v-w), c*w+xz*(w-u)+yz*(w-v))
theorem inverseSix (a b c xy xz yz:R) :
  let s:=applyResistance a b c xy xz yz
  s 1 1 1=(a,b,c) ∧ (s 0 1 0).1= -xy ∧ (s 0 0 1).1= -xz ∧ (s 0 0 1).2.1= -yz := by
  dsimp [applyResistance]; simp <;> grind
/-- Effective energy of the harmonic corrector; the common two faces per family are external. -/
theorem energy (a b c xy xz yz u v w:R) :
  let s:=applyResistance a b c xy xz yz u v w
  u*s.1+v*s.2.1+w*s.2.2=a*u^2+b*v^2+c*w^2+xy*(u-v)^2+xz*(u-w)^2+yz*(v-w)^2 := by
  dsimp [applyResistance]; grind
/-- Twice the Cartesian S has eigenvalues 2 on the body diagonal and 5 transversely. -/
theorem cartesian_anisotropy (u v : R) :
  applyResistance 2 2 2 1 1 1 u u u=(2*u,2*u,2*u) ∧
  applyResistance 2 2 2 1 1 1 u v (-u-v)=(5*u,5*v,5*(-u-v)) := by
  simp [applyResistance,Prod.mk.injEq] <;> grind
end Tensor
#print axioms one_wall
#print axioms balanced
#print axioms inverseSix
end LQG.Geometry.KuhnRVAcousticTensor
