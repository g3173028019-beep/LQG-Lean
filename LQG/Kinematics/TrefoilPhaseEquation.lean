import LQG.Kinematics.ClosedCarrierDeckGroup
/-! A genuine (3,2) torus-knot phase chart. Its defining equations are
exactly alpha²=beta³ and the two unit-radius constraints. The inverse
phase is alpha / beta, so no root choices, extra components, missed
finite-order cases or doubled covering are present. This is algebra on a
carrier, not the claim that its ambient isotopy class has been classified. -/
namespace LQG.Kinematics.Trefoil
universe u
variable {R:Type u} [Lean.Grind.CommRing R]
structure Z (R:Type u) where
  re:R
  im:R
namespace Z
theorem ext {a b:Z R} (r:a.re=b.re) (i:a.im=b.im):a=b:=by cases a;cases b;grind
def norm (a:Z R):R:=a.re*a.re+a.im*a.im
def one:Z R:=⟨1,0⟩
def mul (a b:Z R):Z R:=⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def bar (a:Z R):Z R:=⟨a.re,-a.im⟩
def scale (r:R) (a:Z R):Z R:=⟨r*a.re,r*a.im⟩
theorem mul_norm (a b:Z R):(a.mul b).norm=a.norm*b.norm:=by dsimp [norm,mul];grind
theorem bar_norm (a:Z R):a.bar.norm=a.norm:=by dsimp [norm,bar];grind
theorem scale_norm (v:R) (a:Z R):(scale v a).norm=v*v*a.norm:=by dsimp [norm,scale];grind
theorem scales (r s:R) (z:Z R):scale r (scale s z)=scale (r*s) z:=by apply ext <;> dsimp [scale] <;> grind
theorem scale_one (z:Z R):scale 1 z=z:=by apply ext <;> dsimp [scale] <;> grind
theorem scaled_mul (r s:R) (a b:Z R):(scale r a).mul (scale s b)=scale (r*s) (a.mul b):=by
  apply ext <;> dsimp [mul,scale] <;> grind
end Z
abbrev Phase (R:Type u) [Lean.Grind.CommRing R]:={z:Z R // z.norm=1}
instance : One (Phase R):=⟨⟨Z.one,by dsimp [Z.one,Z.norm];grind⟩⟩
instance : Mul (Phase R):=⟨fun x y=>⟨x.val.mul y.val,by rw [Z.mul_norm,x.property,y.property];grind⟩⟩
instance : Inv (Phase R):=⟨fun x=>⟨x.val.bar,by rw [Z.bar_norm,x.property]⟩⟩
open ClosedCarrier ClosedCarrier.Laws
instance : Laws (Phase R) where
  assoc a b c:=by apply Subtype.ext;change (a.val.mul b.val).mul c.val=a.val.mul (b.val.mul c.val);apply Z.ext <;> dsimp [Z.mul] <;> grind
  unitL a:=by apply Subtype.ext;change Z.one.mul a.val=a.val;apply Z.ext <;> dsimp [Z.one,Z.mul] <;> grind
  unitR a:=by apply Subtype.ext;change a.val.mul Z.one=a.val;apply Z.ext <;> dsimp [Z.one,Z.mul] <;> grind
  inverseL a:=by have n:=a.property;dsimp [Z.norm] at n;apply Subtype.ext;change a.val.bar.mul a.val=Z.one;apply Z.ext <;> dsimp [Z.one,Z.mul,Z.bar] <;> grind
  inverseR a:=by have n:=a.property;dsimp [Z.norm] at n;apply Subtype.ext;change a.val.mul a.val.bar=Z.one;apply Z.ext <;> dsimp [Z.one,Z.mul,Z.bar] <;> grind
theorem comm (x y:Phase R):x*y=y*x:=by apply Subtype.ext;change x.val.mul y.val=y.val.mul x.val;apply Z.ext <;> dsimp [Z.mul] <;> grind
def square (t:Phase R):Phase R:=t*t
def cube (t:Phase R):Phase R:=t*t*t
def torus (t:Phase R):Phase R×Phase R:=(cube t,square t)
def recover (p:Phase R×Phase R):Phase R:=p.1*p.2⁻¹
def linked (p:Phase R×Phase R):Prop:=p.1*p.1=p.2*p.2*p.2
theorem lies (t:Phase R):linked (torus t):=by dsimp [linked,torus,cube,square];simp only [assoc]
theorem left_inverse (t:Phase R):recover (torus t)=t:=by
  dsimp [recover,torus,cube,square];simp only [inv_mul,assoc,inv_right,inverseR,unitR]
theorem right_inverse (p:Phase R×Phase R) (h:linked p):torus (recover p)=p:=by
  obtain ⟨a,b⟩:=p
  change a*a=b*b*b at h
  have sq:square (recover (a,b))=b:=by
    change (a*b⁻¹)*(a*b⁻¹)=_
    have m:b⁻¹*a=a*b⁻¹:=comm ..
    calc (a*b⁻¹)*(a*b⁻¹)=(a*a)*(b⁻¹*b⁻¹):=by simp only [assoc,←assoc b⁻¹ a b⁻¹,m]
         _=b:=by rw [h];simp only [assoc,inv_right,inverseR,unitR]
  apply Prod.ext
  · change square (recover (a,b))*recover (a,b)=_
    rw [sq];change b*(a*b⁻¹)=_;rw [←assoc,comm b a,assoc,inverseR,unitR]
  · exact sq
theorem parametrizes (p:Phase R×Phase R):(∃t:Phase R,torus t=p) ↔ linked p:=by
  constructor
  · rintro ⟨t,rfl⟩;exact lies t
  · exact fun h=>⟨recover p,right_inverse p h⟩
theorem injective {s t:Phase R} (h:torus s=torus t):s=t:=by rw [←left_inverse s,←left_inverse t,h]
#print axioms left_inverse
#print axioms right_inverse
#print axioms parametrizes
end LQG.Kinematics.Trefoil
