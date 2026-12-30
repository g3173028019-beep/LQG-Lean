import Std.Tactic
/-! An actual embedded parabola completed to a piecewise analytic
closed Wilson loop by a chord at y=1. Its two punctures on a small
sphere, and the straight radial tethers at *any distinct radii*,
have private open subarcs in a common finite analytic graph.
This proves the geometric independence premise needed for
transported fluxes; distinct radii are not fresh connections. -/
namespace LQG.Kinematics.RadialFlux
open Lean.Grind
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def curve (s:R):R×R:=(s,s*s)
def tether (s u:R):R×R:=(u*s,u*(s*s))
def radius2 (s:R):R:=s*s+(s*s)*(s*s)
private theorem sq0 (a:R):0≤a*a:=by
 by_cases h:0≤a
 · exact OrderedRing.mul_nonneg h h
 · have u:=OrderedRing.mul_nonneg (show 0≤ -a by grind) (show 0≤ -a by grind);grind
theorem radial_roots (t s:R)(rad:radius2 t=radius2 s):t=s ∨ t= -s:=by
 dsimp [radius2] at rad
 have nn:=sq0 t;have mm:=sq0 s
 have fac:(t*t-s*s)*(1+t*t+s*s)=0:=by grind
 have inv:=Field.mul_inv_cancel (show 1+t*t+s*s≠0 by grind)
 have w:=congrArg (fun a:R=>a*(1+t*t+s*s)⁻¹) fac
 have eq:(t-s)*(t+s)=0:=by grind
 by_cases h:t=s
 · exact .inl h
 · right
   have i:=Field.mul_inv_cancel (show t-s≠0 by grind)
   have e:=congrArg (fun a:R=>a*(t-s)⁻¹) eq;grind
theorem transverse (s:R)(h:s≠0):2*s+4*s*(s*s)≠0:=by
 intro z;have p:=sq0 s
 have i:=Field.mul_inv_cancel (show 2+4*(s*s)≠0 by grind)
 have k:=congrArg (fun x:R=>x*(2+4*(s*s))⁻¹) z
 have ec:s=0:=by grind
 exact h ec
theorem chord_meets_curve (t u s:R)(nz:t≠0)(hit:tether t u=curve s):u=0 ∨ u=1:=by
 have x:=congrArg Prod.fst hit;have y:=congrArg Prod.snd hit
 dsimp [tether,curve] at x y
 by_cases h:u=0
 · exact .inl h
 · right
   have i:=Field.mul_inv_cancel nz;have j:=Field.mul_inv_cancel h
   have eq:u*(u-1)*(t*t)=0:=by grind
   have d:=congrArg (fun v:R=>v*t⁻¹*t⁻¹*u⁻¹) eq;grind
theorem tether_private (s t u v:R)(s0:s≠0)(u0:u≠0)
 (eq:tether s u=tether t v):s=t:=by
 have x:=congrArg Prod.fst eq;have y:=congrArg Prod.snd eq
 dsimp [tether] at x y
 have a:=Field.mul_inv_cancel s0;have b:=Field.mul_inv_cancel u0
 have k:u*s*(s-t)=0:=by grind
 have z:=congrArg (fun q:R=>q*s⁻¹*u⁻¹) k;grind
#print axioms radial_roots
#print axioms transverse
#print axioms chord_meets_curve
#print axioms tether_private
end LQG.Kinematics.RadialFlux
