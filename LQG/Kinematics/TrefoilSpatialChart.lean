import LQG.Kinematics.TrefoilPhaseEquation
/-! Exact stereographic coordinates of the trefoil carrier: the spatial
point determines two complex phase pairs and conversely. No omitted
point on the knot, and no extra branch introduced by clearing a zero
denominator. Real coordinates are used throughout, not a sampled mesh. -/
namespace LQG.Kinematics.Trefoil
universe u
open Lean.Grind
abbrev Space (R:Type u):=R×R×R
abbrev SpherePair (R:Type u):=Z R×Z R
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def spatialNorm (p:Space R):R:=p.1*p.1+p.2.1*p.2.1+p.2.2*p.2.2
def den (p:Space R):R:=1+spatialNorm p
def znum (p:Space R):Z R:=⟨2*p.1,2*p.2.1⟩
def wnum (p:Space R):Z R:=⟨2*p.2.2,spatialNorm p-1⟩
def unproject (p:Space R):SpherePair R:=(Z.scale (den p)⁻¹ (znum p),Z.scale (den p)⁻¹ (wnum p))
def project (p:SpherePair R):Space R:=
  let s:=(1-p.2.im)⁻¹;(s*p.1.re,s*p.1.im,s*p.2.re)
theorem positive_den (p:Space R):0<den p:=by
  have a:=OrderedRing.sq_nonneg (a:=p.1);have b:=OrderedRing.sq_nonneg (a:=p.2.1)
  have c:=OrderedRing.sq_nonneg (a:=p.2.2);unfold den spatialNorm;grind
theorem den_unit (p:Space R):den p*(den p)⁻¹=1:=Field.mul_inv_cancel (by have h:=positive_den p;grind)
theorem sphere (p:Space R):(unproject p).1.norm+(unproject p).2.norm=1:=by
  have d:=den_unit p
  have n:(znum p).norm+(wnum p).norm=den p*den p:=by dsimp [znum,wnum,den,spatialNorm,Z.norm];grind
  dsimp only [unproject];rw [Z.scale_norm,Z.scale_norm];grind
theorem north_not_hit (p:Space R):1-(unproject p).2.im≠0:=by
  have d:=den_unit p;dsimp [unproject,Z.scale,wnum,den] at *;intro bad;grind
theorem unproject_left (p:Space R):project (unproject p)=p:=by
  have d:=den_unit p;have s:=Field.mul_inv_cancel (north_not_hit p)
  have dc:den p*(1-(unproject p).2.im)=2:=by
    dsimp [unproject,Z.scale,wnum,den] at *;grind
  have ident:2*(den p)⁻¹*(1-(unproject p).2.im)⁻¹=1:=by
    calc _=(den p*(1-(unproject p).2.im))*(den p)⁻¹*(1-(unproject p).2.im)⁻¹:=by rw [dc]
         _=1:=by grind
  apply Prod.ext
  · change (1-(unproject p).2.im)⁻¹*((den p)⁻¹*(2*p.1))=p.1;grind
  · apply Prod.ext
    · change (1-(unproject p).2.im)⁻¹*((den p)⁻¹*(2*p.2.1))=p.2.1;grind
    · change (1-(unproject p).2.im)⁻¹*((den p)⁻¹*(2*p.2.2))=p.2.2;grind
theorem unproject_right (p:SpherePair R) (unit:p.1.norm+p.2.norm=1) (nn:1-p.2.im≠0):
    unproject (project p)=p:=by
  let t:=1-p.2.im
  have h:t*t⁻¹=1:=Field.mul_inv_cancel nn
  have x:t*(project p).1=p.1.re:=by change t*(t⁻¹*p.1.re)=_;grind
  have y:t*(project p).2.1=p.1.im:=by change t*(t⁻¹*p.1.im)=_;grind
  have z:t*(project p).2.2=p.2.re:=by change t*(t⁻¹*p.2.re)=_;grind
  have n:spatialNorm (project p)*t*t=1-p.2.im*p.2.im:=by
    dsimp only [Z.norm] at unit;dsimp only [spatialNorm];grind
  have dd:den (project p)*t*t=2*t:=by dsimp [den,t] at *;grind
  have d:den (project p)*t=2:=by
    have a:=congrArg (fun v:R=>v*t⁻¹) dd;grind
  have iv:=den_unit (project p)
  have s:2*(den (project p))⁻¹=t:=by rw [←d];grind
  apply Prod.ext
  · apply Z.ext
    · change (den (project p))⁻¹*(2*(project p).1)=_;grind
    · change (den (project p))⁻¹*(2*(project p).2.1)=_;grind
  · apply Z.ext
    · change (den (project p))⁻¹*(2*(project p).2.2)=_;grind
    · change (den (project p))⁻¹*(spatialNorm (project p)-1)=_
      have e:spatialNorm (project p)-1=den (project p)-2:=by dsimp [den];grind
      rw [e];dsimp [t] at s;grind
#print axioms sphere
#print axioms unproject_left
#print axioms unproject_right
end LQG.Kinematics.Trefoil
