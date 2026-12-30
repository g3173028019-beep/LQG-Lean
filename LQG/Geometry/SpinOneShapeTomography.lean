import LQG.Geometry.SpinOneShapeReadout
/-! Which geometric readings determine a tetrahedral spin-one density?
All individual pair-angle histograms determine the real symmetric part.
Three oriented ordered readings are needed for three imaginary coherences;
the usual volume alone misses two. Every formula is a polarization of the
actual full Cartesian wave inner product and checked for arbitrary mixtures. -/
namespace LQG.Geometry.SpinOneShapeTomography
open Lean.Grind LQG.Geometry.SpinOneShapeOperators LQG.Geometry.SpinOneShapeAlgebra
open LQG.Geometry.SpinOneShapeReadout
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
attribute [local instance] Ring.intCast Semiring.natCast
variable {R:Type} [CommRing R]
structure Pure (R:Type) where
  r:Amp R
  i:Amp R
structure Record (R:Type) where
  a:R
  b:R
  c:R
  d:R
  e:R
  f:R
  g:R
  h:R
  k:R
deriving DecidableEq
/-- Hermitian density coefficients in the unnormalized real S,T,U basis:
three intensities, three real pair coherences, and three imaginary ones.
Normalization of the physical state is 9a+12b+180c. -/
def density (p:Pure R) : Record R :=
 let x:=p.r; let y:=p.i
 ⟨x.s^2+y.s^2,x.t^2+y.t^2,x.u^2+y.u^2,
  x.s*x.t+y.s*y.t,x.s*x.u+y.s*y.u,x.t*x.u+y.t*y.u,
  x.s*y.t-y.s*x.t,x.s*y.u-y.s*x.u,x.t*y.u-y.t*x.u⟩
def plus (x y:Record R) : Record R :=
 ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f,x.g+y.g,x.h+y.h,x.k+y.k⟩
def times (q:R) (x:Record R) : Record R := ⟨q*x.a,q*x.b,q*x.c,q*x.d,q*x.e,q*x.f,q*x.g,q*x.h,q*x.k⟩
def zero : Record R := ⟨0,0,0,0,0,0,0,0,0⟩

def comm (a b:Amp R→Amp R) (v:Amp R) := sub (a (b v)) (b (a v))
def sqr (a:Amp R→Amp R) (v:Amp R) := a (a v)
def re (a:Amp R→Amp R) (p:Pure R) := cartInner p.r (a p.r)+cartInner p.i (a p.i)
/-- Hermitian expectation of i times a real anti-Hermitian operator. -/
def ori (a:Amp R→Amp R) (p:Pure R) := cartInner p.i (a p.r)-cartInner p.r (a p.i)
def measured (p:Pure R) : Record R := ⟨re id p,re X p,re Y p,re (sqr X) p,re (sqr Y) p,re (sqr Z) p,
    ori (comm X Y) p,ori (comm (sqr X) Y) p,ori (comm X (sqr Y)) p⟩

def observe (v:Record R) : Record R :=
 ⟨9*v.a+12*v.b+180*v.c,-18*v.a-12*v.b+180*v.c,-36*v.b-1620*v.c+144*v.d+360*v.f,
  36*v.a+12*v.b+180*v.c,432*v.a+864*v.b+17280*v.c-432*v.d+2160*v.e-4320*v.f,
  432*v.a+864*v.b+17280*v.c+432*v.d+2160*v.e+4320*v.f,
  144*v.g+720*v.k,-432*v.g,-432*v.g+6480*v.h-8640*v.k⟩

theorem actual (v:Pure R) : measured v=observe (density v) := by
 simp only [measured,re,ori,true_inner,dot,id,comm,sqr,X,Y,Z,sub,density,observe,Record.mk.injEq]
 repeat (first | apply And.intro | grind)

def readList (f:Pure R→Record R) : List (Pure R)→Record R
 | []=>zero | p::ps=>plus (f p) (readList f ps)

theorem actual_ensemble (v:List (Pure R)) : readList measured v=observe (readList density v) := by
 induction v with
 | nil=>simp [readList,zero,observe];grind
 | cons p ps ih=>
   simp only [readList,ih,actual,plus,observe,Record.mk.injEq];grind

/-- Integer inverse, with one common denominator, split into the real
symmetric and imaginary antisymmetric blocks. -/
def invert (z:Record R) : Record R :=
 ⟨-480*z.a+480*z.d,1080*z.a-540*z.b-540*z.d,24*z.a+36*z.b+12*z.d,
   720*z.a+360*z.b+120*z.c+5*z.e-5*z.f,-528*z.a-72*z.b+24*z.d+3*z.e+3*z.f,
   -72*z.a-36*z.b-12*z.c-2*z.e+2*z.f,
   -30*z.h,24*z.g+6*z.h+2*z.k,18*z.g+6*z.h⟩
theorem recover (d:Record R) : invert (observe d)=times 12960 d := by
 simp only [invert,observe,times,Record.mk.injEq];grind

theorem full_tomography (p q:List (Pure R)) (inv:R) (hn:inv*12960=1) :
    readList measured p=readList measured q ↔ readList density p=readList density q := by
 rw [actual_ensemble,actual_ensemble]
 constructor
 · intro h;have e:=congrArg (fun d=>times inv (invert d)) h
   simp only [recover,times,Record.mk.injEq] at e
   cases hp:readList density p with | mk a b c d e' f g h' k=>
    cases hq:readList density q with | mk n o r s t u v w x=>
     simp only [hp,hq] at e; simp only [Record.mk.injEq];grind
 · intro h;rw [h]
#print axioms actual_ensemble
#print axioms full_tomography
end LQG.Geometry.SpinOneShapeTomography
