import LQG.Canonical.ChangingSpinFullWallWord
import LQG.Canonical.ChangingSpinWallWindow
/-! Uniform compact-band bound for the original, fully attached
two-step vertex. Only the original bare-spine disk is needed, not a
separate upper bound on the isolated spin-3/2 daughter. -/
namespace LQG.Canonical.FullWallWord
open Lean.Grind Std ConeHP
variable {K:Type} [Field K]
theorem reconstruct (A D C u m w B p:K)(ha:A≠0)(hd:D≠0)(wall:D*u=m)
    (word:A*D^2*p=A*D*m+C*m^2*dressedPlus w m m B):
    p=u+(C*A⁻¹)*(u*u)*dressedPlus w m m B:=by
  rw [←wall] at word
  let q:=dressedPlus w (D*u) (D*u) B
  change A*D^2*p=A*D*(D*u)+C*(D*u)^2*q at word
  have av:=Field.inv_mul_cancel ha
  have dv:=Field.inv_mul_cancel hd
  have recovery (t:K): (A⁻¹*(D⁻¹*D⁻¹))*(A*(D*D)*t)=t:=by
    calc
      _=(A⁻¹*A)*(D⁻¹*D)*(D⁻¹*D)*t:=by grind
      _=_:=by rw [av,dv];grind
  rw [←wall]
  change p=u+(C*A⁻¹)*(u*u)*q
  calc
    _=(A⁻¹*(D⁻¹*D⁻¹))*(A*(D*D)*p):=(recovery p).symm
    _=(A⁻¹*(D⁻¹*D⁻¹))*(A*(D*D)*(u+(C*A⁻¹)*(u*u)*q)):=by
      apply congrArg
      calc
        _=A*D*(D*u)+C*(D*u)^2*q:=by rw [←word];grind
        _=A*(D*D)*(u+(C*A⁻¹)*(u*u)*q):=by
          have e:=congrArg (fun t:K=>C*(D*u)^2*q*t) av;grind
    _=_:=recovery _

variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem prod_bound {a b c d:R}(ha:a≤c)(hb:b≤d)(bnn:0≤b)(cnn:0≤c):a*b≤c*d:=
  Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right ha bnn) (OrderedRing.mul_le_mul_of_nonneg_left hb cnn)

theorem band_majorant (N:Magnitude K R)(u m w B C p:K)(M S W:R)
    (hu:N.norm u≤S)(hm:N.norm m≤M)(hw:N.norm w≤W)
    (word:p=u+C*(u*u)*dressedPlus w m m B):
    let H:=W+N.norm B*M
    N.norm p≤S+N.norm C*(S*S)*(H*H*M+H):=by
  let v:=w-B*m;let H:=W+N.norm B*M
  have hn:N.norm v≤H:=by
    have tr:=N.triangle w (-(B*m))
    rw [N.neg,N.product] at tr
    have e:=OrderedRing.mul_le_mul_of_nonneg_left hm (N.nn B)
    change N.norm (w-B*m)≤W+N.norm B*M
    rw [show w-B*m=w+ -(B*m) by grind];grind
  have h0:=Std.le_trans (N.nn _) hn
  have s0:=Std.le_trans (N.nn _) hu
  have uv:=prod_bound hu hu (N.nn _) s0
  have vv:=prod_bound hn hn (N.nn _) h0
  have vvm:=prod_bound vv hm (N.nn _) (OrderedRing.mul_nonneg h0 h0)
  have packet:N.norm (dressedPlus w m m B)≤H*H*M+H:=by
    have tr:=N.triangle (v*v*m) (-v)
    rw [N.neg,N.product,N.product] at tr
    rw [show dressedPlus w m m B=v*v*m+ -v by unfold dressedPlus;dsimp only [v];grind]
    grind
  have cs:=OrderedRing.mul_le_mul_of_nonneg_left uv (N.nn C)
  have cs0:=OrderedRing.mul_nonneg (N.nn C) (OrderedRing.mul_nonneg s0 s0)
  have b:=prod_bound cs packet (N.nn _) cs0
  have t:=N.triangle u (C*(u*u)*dressedPlus w m m B)
  simp only [N.product] at t
  rw [word];change _≤S+N.norm C*(S*S)*(H*H*M+H);grind
#print axioms reconstruct
#print axioms band_majorant
end LQG.Canonical.FullWallWord
