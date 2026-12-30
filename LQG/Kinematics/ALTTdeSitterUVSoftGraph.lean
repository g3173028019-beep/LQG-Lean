import LQG.Kinematics.ALTTTimeWindowTomography
/-! Torsion-free real Barbero tensors on the expanding vacuum de
Sitter torus. Physical holonomies can retain a common soft traceless
strain even when the local high-frequency TT heat is universal.
The true non-Abelian quartic rectangle is a cross of matrix rows. -/
namespace LQG.Kinematics.TTdeSitter
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.TTAreaWindow
variable {R:Type}[CommRing R]
/-- Normalizations remove exp(-ikη)√(k/2)/a. -/
def realB (σ γ z:R):R:=σ-γ*z
def imagB (σ γ z:R):R:= -γ-σ*z+γ*z^2
def power (σ γ z:R):R:=(realB σ γ z)^2+(imagB σ γ z)^2
theorem physical_BD (σ γ z:R)(hel:σ^2=1):
 power σ γ z=1+γ^2+(1-γ^2)*z^2-2*σ*γ*z^3+γ^2*z^4:=by
 dsimp [power,realB,imagB];grind
theorem Wronskian (σ γ z:R)(hel:σ^2=1):
 power σ γ z*(1+z^2)-(σ*(1+z^2)-γ*z^3)^2=γ^2:=by
 rw [physical_BD σ γ z hel];grind
theorem helicity_difference (γ z:R):
 power 1 γ z-power (-1) γ z= -4*γ*z^3:=by
 dsimp [power,realB,imagB];grind
theorem unit_immirzi (γ z:R)(unit:γ^2=1):
 power 1 γ z+power (-1) γ z=4+2*z^4:=by
 dsimp [power,realB,imagB];grind
def rowA (b:R)(S:Traceless R):V R:=⟨b+S.a,S.d,S.e⟩
def rowB (b:R)(S:Traceless R):V R:=⟨S.d,b+S.b,S.f⟩
def rowC (b:R)(S:Traceless R):V R:=⟨S.e,S.f,b-S.a-S.b⟩
def c2 (u v:V R):R:=(u.cross v).dot (u.cross v)
def s2 (S:Traceless R):R:=S.a^2+S.b^2+(S.a+S.b)^2+2*(S.d^2+S.e^2+S.f^2)
theorem three_real_rectangles (b:R)(S:Traceless R):
 4*(c2 (rowA b S) (rowB b S)+c2 (rowB b S) (rowC b S)+c2 (rowC b S) (rowA b S))=
 12*b^4-24*b*det S+(s2 S)^2:=by
 dsimp [c2,rowA,rowB,rowC,s2,det,V.cross,V.dot];grind
/-- Five independent standard Gaussian channels have fourth radial
moment 5*3+2*choose(5,2)=35. In particular no b²c survives in the
orientation average of the genuine commutator-Wilson coefficient. -/
theorem five_soft_modes (b c avg:R)
 (h:12*avg=12*b^4+(5*3+2*10)*c^2):
 12*(avg-b^4)=35*c^2:=by grind
#print axioms Wronskian
#print axioms physical_BD
#print axioms unit_immirzi
#print axioms three_real_rectangles
end LQG.Kinematics.TTdeSitter
