import LQG.Canonical.QRLGSpinPacket
namespace LQG.Canonical.QRLGCurvature
open Lean.Grind Std
variable {R:Type}[Field R]
def den(m:R):R:=(m+1)*(m+2)*(m+3)*(m+4)
/-- Exactly the unnormalized stencil 8⟨s⁴⟩ at θ=0, not the classical fourth power. -/
theorem flat(m c₀ c₁ c₂ c₃ c₄:R)(h₁:(m+1)*c₁=m*c₀)(h₂:(m+2)*c₂=(m-1)*c₁)(h₃:(m+3)*c₃=(m-2)*c₂)(h₄:(m+4)*c₄=(m-3)*c₃):
 den m*(3*c₀-4*c₂+c₄)=24*(2*m+1)*(2*m+3)*c₀:=by
 have a:(m+1)*(m+2)*c₂=m*(m-1)*c₀:=by
   have p:=congrArg (fun z:R=>(m+1)*z) h₂;have q:=congrArg (fun z:R=>(m-1)*z) h₁;grind
 have b:(m+1)*(m+2)*(m+3)*c₃=m*(m-1)*(m-2)*c₀:=by
   have p:=congrArg (fun z:R=>(m+1)*(m+2)*z) h₃;have q:=congrArg (fun z:R=>(m-2)*z) a;grind
 have d:den m*c₄=m*(m-1)*(m-2)*(m-3)*c₀:=by
   have p:=congrArg (fun z:R=>(m+1)*(m+2)*(m+3)*z) h₄;have q:=congrArg (fun z:R=>(m-3)*z) b;dsimp [den];grind
 have e:=congrArg (fun z:R=>(m+3)*(m+4)*z) a
 dsimp [den] at *;grind
theorem leading(m:R):12*den m-m^2*(3*(2*m+1)*(2*m+3))=96*m^3+411*m^2+600*m+288:=by dsimp [den];grind
/-- Total reduced symbol times β²/(N√J) at equal fluxes. u=sin²θ. -/
def aligned(k u:R):R:= -(3*(4*u*(1-u)))-16*(1+k)*(3*u^2)
def opposite(k u:R):R:=4*u*(1-u)-16*(1+k)*(2*u^2)
theorem two_symbols(k u:R):aligned k u= -12*u*(1+(3+4*k)*u) ∧ opposite k u=4*u*(1-(9+8*k)*u):=by dsimp [aligned,opposite];constructor <;>grind
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
theorem signs(k u:R)(k0:0≤k)(pos:0<u)(chosen:2*(9+8*k)*u=1):aligned k u<0 ∧ opposite k u>0:=by
 have m:=OrderedRing.mul_nonneg (show 0≤3+4*k by grind) (Std.le_of_lt pos)
 have t:=OrderedRing.mul_pos pos (show 0<1+(3+4*k)*u by grind)
 have y:=congrArg (fun z:R=>u*z) chosen
 rw [(two_symbols k u).1,(two_symbols k u).2];constructor <;>grind
/-- Flux weights for both (4.8) and (4.11) lie within 5δ of their centre
in relative units when their roots lie between 1−δ and 1+δ. -/
theorem frozen(delta:R)(lo:0≤delta)(hi:3*delta≤1):
 (1-3*delta)*(1+delta)≤(1-delta)^2 ∧ (1+delta)^2≤(1+5*delta)*(1-delta):=by
 have s:0≤delta^2:=OrderedRing.sq_nonneg
 have p:=OrderedRing.mul_nonneg lo (show 0≤1-3*delta by grind)
 constructor <;>grind
#print axioms flat
#print axioms signs
#print axioms frozen
end LQG.Canonical.QRLGCurvature
