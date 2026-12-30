import LQG.Canonical.ChangingSpinBandTail
namespace LQG.Canonical.ClockKernel
open Lean.Grind Std
variable {I R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def K(u v:R):R:=(u+v)⁻¹
def D(a x:R):R:=(x-a)*K a x
theorem divided(u v:R)(hu:0<u)(hv:0<v):(u+v)*K u v=1:=
 Field.mul_inv_cancel (show u+v≠0 by grind)
/-- Cauchy Schur complement; valid also for repeated frequencies. -/
theorem pivot(a x y:R)(a0:0<a)(x0:0<x)(y0:0<y):
 K x y=(2*a)*K a x*K a y+D a x*D a y*K x y:=by
 have X:=divided a x a0 x0
 have Y:=divided a y a0 y0
 have Z:=divided x y x0 y0
 calc
  _=((a+x)*K a x)*((a+y)*K a y)*K x y:=by rw [X,Y];grind
  _=(2*a)*((x+y)*K x y)*K a x*K a y+D a x*D a y*K x y:=by dsimp only [D];grind
  _=_:=by rw [Z];grind

def S(f:I→R):List I→R
 | []=>0
 | x::xs=>f x+S f xs
theorem lin(xs:List I)(f h:I→R):S (fun i=>f i+h i) xs=S f xs+S h xs:=by
 induction xs with | nil=>simp only [S] <;>grind | cons i xs ih=>simp only [S,ih];grind
theorem scale(xs:List I)(c:R)(f:I→R):S (fun i=>c*f i) xs=c*S f xs:=by
 induction xs with | nil=>simp only [S];grind | cons i xs ih=>simp only [S,ih];grind
def Q(x f:I→R)(xs:List I):R:=S (fun i=>S (fun j=>f i*f j*K (x i) (x j)) xs) xs
private theorem sumEq(xs:List I)(f h:I→R)(le:∀i,i∈xs→f i=h i):S f xs=S h xs:=by
 induction xs with
 | nil=>rfl
 | cons i xs ih=>rw [S,S,le i (by simp),ih (fun j hj=>le j (by simp [hj]))]
/-- Apply the Schur complement to the whole measured packet. -/
theorem split_all(x f:I→R)(xs:List I)(a:R)(a0:0<a)(pos:∀i,i∈xs→0<x i):
 Q x f xs=(2*a)*(S (fun i=>f i*K a (x i)) xs)^2+Q x (fun i=>f i*D a (x i)) xs:=by
 let u:=fun i=>f i*K a (x i)
 let z:=fun i=>f i*D a (x i)
 let h:=fun i j=>z i*z j*K (x i) (x j)
 have row(i:I)(hi:i∈xs):S (fun j=>f i*f j*K (x i) (x j)) xs= ((2*a)*u i)*S u xs+S (h i) xs:=by
   calc
    _=S (fun j=>(((2*a)*u i)*u j)+h i j) xs:=by
      apply sumEq
      intro j hj
      have eq:=congrArg (fun t:R=>f i*f j*t) (pivot a (x i) (x j) a0 (pos i hi) (pos j hj))
      dsimp [u,z,h] at *;grind
    _=_:=by rw [lin,scale]
 have e:=sumEq xs _ _ row
 change S (fun i=>S (fun j=>f i*f j*K (x i) (x j)) xs) xs= (2*a)*(S u xs)^2+S (fun i=>S (h i) xs) xs
 rw [e,lin]
 have cf:(fun i=>2*a*u i*S u xs)=(fun i=>(2*a*S u xs)*u i):=by funext i;grind
 rw [cf,scale];grind

theorem zero_sum(xs:List I):S (fun _ :I=>(0:R)) xs=0:=by
 induction xs with | nil=>rfl | cons i xs ih=>simp only [S,ih];grind
theorem zero_head(x f:I→R)(i:I)(xs:List I)(zero:f i=0):Q x f (i::xs)=Q x f xs:=by
 unfold Q
 have za:(t:R)→0+t=t:=by intro t;rw [Semiring.add_comm,Semiring.add_zero]
 simp only [S,zero,Semiring.zero_mul,Semiring.mul_zero,za,zero_sum]
theorem nonneg(x f:I→R)(xs:List I)(pos:∀i,i∈xs→0<x i):0≤Q x f xs:=by
 induction xs generalizing f with
 | nil=>change 0≤(0:R);grind
 | cons i xs ih=>
   have p:=pos i (by simp)
   rw [split_all x f (i::xs) (x i) p pos,zero_head x _ i xs (by dsimp [D];grind)]
   have h:=ih (fun j=>f j*D (x i) (x j)) (fun j hj=>pos j (by simp [hj]))
   have t:=OrderedRing.mul_nonneg (show 0≤2*(x i) by grind) (OrderedRing.sq_nonneg (a:=S (fun j=>f j*K (x i) (x j)) (i::xs)))
   grind
#print axioms pivot
#print axioms nonneg
end LQG.Canonical.ClockKernel
