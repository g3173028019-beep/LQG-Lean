import LQG.Kinematics.TrefoilRationalPhaseCharts
/-! A first jet with an everywhere pole-free rational remainder. A
remainder that could blow up at the chosen point would not determine
a derivative. These division-free identities are used for transverse
surface probes on rational graph edges. -/
namespace LQG.Kinematics.RationalContacts
universe u
open Lean.Grind
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def Jet (f:R→R) (a b:R):Prop:=∃e:R→R,Rational e ∧ ∀x,f x=a+b*x+x*x*e x
namespace Jet
theorem C (a:R):Rational (fun _:R=>a):=Rational.const a (by grind)
theorem X:Rational (fun x:R=>x):=Rational.var (by grind)
theorem const (a:R):Jet (fun _=>a) a 0:=⟨fun _=>0,C 0,fun _=>by grind⟩
theorem var:Jet (fun x:R=>x) 0 1:=⟨fun _=>0,C 0,fun _=>by grind⟩
theorem rational {f:R→R} {a b:R} (J:Jet f a b):Rational f:=by
  obtain ⟨r,hr,ex⟩:=J
  have same:f=fun x=>a+b*x+x*x*r x:=funext ex
  rw [same];exact ((C a).add ((C b).mul X)).add ((X.mul X).mul hr)
theorem at_zero {f:R→R} {a b:R} (J:Jet f a b):f 0=a:=by
  obtain ⟨r,_,h⟩:=J;have e:=h 0;grind
theorem plus {f g:R→R} {a b c d:R} (F:Jet f a b) (G:Jet g c d):Jet (fun x=>f x+g x) (a+c) (b+d):=by
  obtain ⟨r,Rr,i⟩:=F;obtain ⟨s,S,j⟩:=G
  exact ⟨fun x=>r x+s x,Rr.add S,fun x=>by dsimp only;rw [i,j];grind⟩
theorem neg {f:R→R} {a b:R} (F:Jet f a b):Jet (fun x=> -(f x)) (-a) (-b):=by
  obtain ⟨r,Rr,i⟩:=F;exact ⟨fun x=> -(r x),Rr.neg,fun x=>by dsimp only;rw [i];grind⟩
theorem sub {f g:R→R} {a b c d:R} (F:Jet f a b) (G:Jet g c d):Jet (fun x=>f x-g x) (a-c) (b-d):=by
  have e: (fun x=>f x-g x)=(fun x=>f x+ -(g x)):=funext (fun _=>by grind)
  rw [e,show a-c=a+ -c by grind,show b-d=b+ -d by grind];exact F.plus G.neg
theorem prod {f g:R→R} {a b c d:R} (F:Jet f a b) (G:Jet g c d):Jet (fun x=>f x*g x) (a*c) (a*d+b*c):=by
  have rat:=G.rational
  obtain ⟨r,Rr,i⟩:=F;obtain ⟨s,S,j⟩:=G
  let rem:=fun x=>a*s x+b*d+b*x*s x+r x*g x
  have t:Rational (fun x=>a*s x+b*d+b*x*s x):=(((C a).mul S).add (C (b*d))).add (((C b).mul X).mul S)
  refine ⟨rem,t.add (Rr.mul rat),?_⟩
  intro x;dsimp only [rem];rw [i,j];grind
theorem inv {f:R→R} {a b:R} (F:Jet f a b) (nonzero:∀x,f x≠0):Jet (fun x=>(f x)⁻¹) a⁻¹ (-(a⁻¹*a⁻¹*b)):=by
  have inv_a:a*a⁻¹=1:=Field.mul_inv_cancel (F.at_zero ▸ nonzero 0)
  have ri:=F.rational.inv nonzero
  obtain ⟨r,Rr,h⟩:=F
  let t:=fun x=>b+x*r x
  let rem:=fun x=> -(a⁻¹*a⁻¹)*r x+a⁻¹*a⁻¹*(f x)⁻¹*(t x)*(t x)
  have term:Rational t:=(C b).add (X.mul Rr)
  have v:Rational (fun x=>a⁻¹*a⁻¹*(f x)⁻¹*t x*t x):=((((C (a⁻¹*a⁻¹)).mul ri).mul term).mul term)
  refine ⟨rem,(((C (-(a⁻¹*a⁻¹))).mul Rr).add v),?_⟩
  intro x;have B:=Field.mul_inv_cancel (nonzero x)
  have hx:=h x
  have cancel:f x*(a⁻¹+ -(a⁻¹*a⁻¹*b)*x+x*x*rem x)=1:=by
    dsimp only [rem,t]
    have w:f x=a+x*(b+x*r x):=by grind
    have z: a⁻¹*a⁻¹*(f x-a)*(f x-a)=a⁻¹*a⁻¹*x*x*(b+x*r x)*(b+x*r x):=by rw [w];grind
    grind
  have k:=congrArg (fun v:R=>(f x)⁻¹*v) cancel
  grind
end Jet
end LQG.Kinematics.RationalContacts
