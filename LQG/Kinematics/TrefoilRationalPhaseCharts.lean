import LQG.Kinematics.TrefoilImplicitCarrier
import LQG.Kinematics.RationalCompactGraphAtlas
/-! Two actual rational phase charts cover the whole knot. Each misses
exactly one pole and admits a rational inverse there; the other chart
contains that exceptional point. The two discarded sites are spatially
distinct, as follows from injectivity of the (3,2) carrier itself. -/
namespace LQG.Kinematics.Trefoil
universe u
open Lean.Grind RationalContacts
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
private theorem unit (t:R):(1+t*t)*(1+t*t)⁻¹=1:=
  Field.mul_inv_cancel (by have n:=OrderedRing.sq_nonneg (a:=t);grind)
def reChart (t:R):R:=(1-t*t)*(1+t*t)⁻¹
def imChart (t:R):R:=2*t*(1+t*t)⁻¹
def base (t:R):Phase R:=⟨⟨reChart t,imChart t⟩,by
  have s:=unit t;dsimp [Z.norm,reChart,imChart];grind⟩
def reflect (b:Bool) (t:Phase R):Phase R:=
  if b then ⟨⟨-t.val.re,t.val.im⟩,by have h:=t.property;dsimp [Z.norm] at *;grind⟩ else t
def entry (b:Bool) (t:R):Phase R:=reflect b (base t)
def excluded (b:Bool):Phase R:=reflect b ⟨⟨-1,0⟩,by dsimp [Z.norm];grind⟩
theorem twice (b:Bool) (t:Phase R):reflect b (reflect b t)=t:=by
  cases b
  · rfl
  · apply Subtype.ext;apply Z.ext <;> dsimp [reflect] <;> grind
private theorem miss {t:Phase R} (h:t.val.re= -1):t=excluded false:=by
  have n:=t.property;dsimp [Z.norm] at n
  have zero:t.val.im=0:=by
    by_cases z:t.val.im=0;exact z
    have i:=Field.mul_inv_cancel z;grind
  exact Subtype.ext (Z.ext h zero)
private theorem reconstruct (p:Phase R) (h:1+p.val.re≠0):∃t,base t=p:=by
  let k:=1+p.val.re
  let t:=p.val.im*k⁻¹
  have ki:k*k⁻¹=1:=Field.mul_inv_cancel h
  have n:=p.property;dsimp [Z.norm] at n
  have tk:t*k=p.val.im:=by dsimp [t];grind
  have aux:(1+t*t)*k*k=2*k:=by dsimp [k] at tk ⊢;grind
  have dk:(1+t*t)*k=2:=by have z:=congrArg (fun v:R=>v*k⁻¹) aux;grind
  have d:=unit t
  have kj:2*(1+t*t)⁻¹=k:=by rw [←dk];grind
  refine ⟨t,Subtype.ext (Z.ext ?_ ?_)⟩
  · change (1-t*t)*(1+t*t)⁻¹=p.val.re
    dsimp [k] at kj;grind
  · change 2*t*(1+t*t)⁻¹=p.val.im;grind
theorem chart_covers (b:Bool) (p:Phase R):p=excluded b ∨ ∃t,entry b t=p:=by
  let q:=reflect b p
  have h:reflect b q=p:=twice b p
  by_cases e:1+q.val.re=0
  · left;have f:q=excluded false:=miss (by grind);rw [←h,f];rfl
  · right;obtain ⟨t,v⟩:=reconstruct q e
    exact ⟨t,(congrArg (reflect b) v).trans h⟩
theorem distinct_excluded:excluded false≠excluded (R:=R) true:=by
  intro h;have eq:=congrArg (fun t:Phase R=>t.val.re) h;change -(1:R)= - -(1:R) at eq;grind
def rationalPhase (c:R→Phase R):Prop:=Rational (fun t=>(c t).val.re) ∧ Rational (fun t=>(c t).val.im)
theorem entry_rational (b:Bool):rationalPhase (R:=R) (entry b):=by
  have one:(1:R)≠0:=by grind
  have v:=Rational.var one;have s:=Rational.mul v v
  have d: Rational (fun t:R=>(1+t*t)⁻¹):=(Rational.add (Rational.const 1 one) s).inv
    (fun t=>by have a:=OrderedRing.sq_nonneg (a:=t);grind)
  have a:Rational (fun t:R=>reChart t):=((Rational.const 1 one).sub s).mul d
  have k:Rational (fun t:R=>imChart t):=(((Rational.const 2 one).mul v).mul d)
  cases b
  · exact ⟨a,k⟩
  · exact ⟨a.neg,k⟩
#print axioms chart_covers
#print axioms distinct_excluded
#print axioms entry_rational
end LQG.Kinematics.Trefoil
