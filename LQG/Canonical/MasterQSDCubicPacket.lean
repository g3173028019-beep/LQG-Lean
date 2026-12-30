import Std
namespace LQG.Canonical.MasterQSDCubicPacket
open Lean.Grind Std
structure H (R : Type) where
 a : R
 b : R
 c : R
 d : R
variable {R : Type} [Field R]
def mul (u v : H R) : H R := ⟨u.a*v.a-u.b*v.b-u.c*v.c-u.d*v.d,
 u.a*v.b+u.b*v.a+u.c*v.d-u.d*v.c,u.a*v.c-u.b*v.d+u.c*v.a+u.d*v.b,
 u.a*v.d+u.b*v.c-u.c*v.b+u.d*v.a⟩
def star (u : H R) : H R := ⟨u.a,-u.b,-u.c,-u.d⟩
def loop (u v : H R) := mul (mul (mul u v) (star u)) (star v)
theorem plaquette (c s : R) (h : c^2+s^2=1) :
 (loop (⟨c,s,0,0⟩ : H R) ⟨c,0,s,0⟩).a=1-2*s^4 := by
 have hh:=congrArg (fun z : R => z^2) h
 dsimp [loop,mul,star]; grind
abbrev V3 := Int × Int × Int
def rays : List V3 := [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def det (u v w : V3) : Int := u.1*(v.2.1*w.2.2-v.2.2*w.2.1) - u.2.1*(v.1*w.2.2-v.2.2*w.1)+u.2.2*(v.1*w.2.1-v.2.1*w.1)
def cubic : Int := (rays.map fun u => (rays.map fun v => (rays.map fun w => (det u v w)^2).sum).sum).sum
theorem signedAL : cubic=48 := by decide +kernel
def Hiso (k : R) := k^2+k^2+k^2-(k+k+k)^2
theorem masterSymbol (v k : R) : v*(Hiso k)^2=36*v*k^4 := by unfold Hiso; grind
#print axioms signedAL
#print axioms plaquette
#print axioms masterSymbol
end LQG.Canonical.MasterQSDCubicPacket
