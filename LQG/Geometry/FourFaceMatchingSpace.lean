import LQG.Geometry.EqualSpinShapeTransfer
import LQG.Geometry.GeneralSpinorGaussNorm
import LQG.Geometry.ObservableMarkedPaths
/-! Exhaustion of the equal-face-spin coherent intertwiner kernel by the
u^(n−k)v^k bracket chart. Every individual singlet matching is included;
matching repeated labels does not erase multiplicities or relative signs.
In a four-color n-regular multigraph the opposite edge counts agree. -/
namespace LQG.Geometry.FourFaceMatchingSpace
open Lean.Grind LQG.Geometry.SchwingerShapeReduction
open LQG.Geometry.CoherentMatchingTensor (Spinor haf holesG)
set_option maxHeartbeats 1500000
variable {R:Type} [CommRing R]
inductive Edge | ab | ac | ad | bc | bd | cd deriving DecidableEq
def decode : Leg→Leg→Option (Bool×Edge)
 | .a,.b=>some (true,.ab) | .b,.a=>some (false,.ab)
 | .a,.c=>some (true,.ac) | .c,.a=>some (false,.ac)
 | .a,.d=>some (true,.ad) | .d,.a=>some (false,.ad)
 | .b,.c=>some (true,.bc) | .c,.b=>some (false,.bc)
 | .b,.d=>some (true,.bd) | .d,.b=>some (false,.bd)
 | .c,.d=>some (true,.cd) | .d,.c=>some (false,.cd) | _,_=>none
def edgeEnds : Edge→Leg×Leg
 | .ab=>(.a,.b) | .ac=>(.a,.c) | .ad=>(.a,.d) | .bc=>(.b,.c) | .bd=>(.b,.d) | .cd=>(.c,.d)
def braw (z:Boundary R) (e:Edge) := bracket z (edgeEnds e).1 (edgeEnds e).2
def countE (es:List (Leg×Leg)) (e:Edge) := (es.filter (fun q=>((decode q.1 q.2).map Prod.snd)==some e)).length
def incident (es:List (Leg×Leg)) (v:Leg) := ((es.flatMap (fun p=>[p.1,p.2])).count v)
def good (es:List (Leg×Leg)) := ∀p∈es,p.1≠p.2
def bs (b:Bool) : R := if b then 1 else -1

theorem degrees (es:List (Leg×Leg)) (he:good es) :
    incident es .a=countE es .ab+countE es .ac+countE es .ad ∧
    incident es .b=countE es .ab+countE es .bc+countE es .bd ∧
    incident es .c=countE es .ac+countE es .bc+countE es .cd ∧
    incident es .d=countE es .ad+countE es .bd+countE es .cd := by
 induction es with
 | nil=>simp [countE,incident]
 | cons p es ih=>
   have hh:=he p (by simp)
   have ht:=ih (fun q h=>he q (by simp [h]))
   rcases p with ⟨i,j⟩;cases i <;> cases j <;>
    simp_all [countE,incident,decode,List.count_cons] <;> omega

def prodEdges (z:Boundary R) : List (Leg×Leg)→R
 | []=>1 | p::t=>bracket z p.1 p.2*prodEdges z t
def orient : List (Leg×Leg)→R
 | []=>1 | p::t=>match decode p.1 p.2 with |none=>0 | some (b,_)=>bs b*orient t
def factored (z:Boundary R) (es:List (Leg×Leg)) :=
 braw z .ab^(countE es .ab)*braw z .ac^(countE es .ac)*braw z .ad^(countE es .ad)*
 braw z .bc^(countE es .bc)*braw z .bd^(countE es .bd)*braw z .cd^(countE es .cd)

theorem split_edges (z:Boundary R) (es:List (Leg×Leg)) :
    prodEdges z es=orient es*factored z es := by
 induction es with
 | nil=>simp [prodEdges,orient,factored,countE];grind
 | cons p es ih=>
   rcases p with ⟨i,j⟩
   rw [prodEdges,ih];unfold factored
   cases i <;> cases j <;>
    simp [orient,decode,countE,braw,edgeEnds,bracket,bs,Semiring.pow_succ] <;> grind

theorem grouped (es:List (Leg×Leg)) (n:Nat) (hg:good es) (h:∀i,incident es i=n) :
    countE es .ab=countE es .cd ∧ countE es .ac=countE es .bd ∧
    countE es .ad=countE es .bc ∧ countE es .ab+countE es .ac+countE es .ad=n := by
 have d:=degrees es hg;have a:=h .a;have b:=h .b;have c:=h .c;have e:=h .d;omega

/-- Algebraic span; a single expression witnesses membership simultaneously
for every boundary spinor, not one set of fitted coefficients per input. -/
inductive Span (n:Nat) : (Boundary R→R)→Prop
 | mon (a b:Nat) (h:a+b=n) : Span n (fun z=>U z^a*V z^b)
 | lin (a b:R) {f g:Boundary R→R} : Span n f→Span n g→Span n (fun z=>a*f z+b*g z)

theorem zeroSpan (n:Nat) : Span n (fun _:Boundary R=>(0:R)) := by
 have h:Span n (fun z:Boundary R=>U z^n*V z^0):=Span.mon n 0 rfl
 have hh:=Span.lin 0 0 h h
 have ex:(fun z:Boundary R=>(0:R)*(U z^n*V z^0)+0*(U z^n*V z^0))=fun _=>0 := by funext;grind
 rw [ex] at hh;exact hh

theorem binomial_chart (a b c:Nat) :
    Span (a+b+c) (fun z:Boundary R=>U z^a*V z^b*(V z-U z)^c) := by
 induction c generalizing a b with
 | zero=>
   have h:=Span.mon (R:=R) a b rfl
   have ex:(fun z:Boundary R=>U z^a*V z^b*(V z-U z)^0)=fun z=>U z^a*V z^b := by funext;grind
   rw [ex];exact h
 | succ c ih=>
   have h1:=ih a (b+1);have h2:=ih (a+1) b
   rw [show a+(b+1)+c=a+b+(c+1) by omega] at h1
   rw [show (a+1)+b+c=a+b+(c+1) by omega] at h2
   have h:=Span.lin 1 (-1) h1 h2
   have ex:(fun z:Boundary R=>1*(U z^a*V z^(b+1)*(V z-U z)^c)+(-1)*(U z^(a+1)*V z^b*(V z-U z)^c))=
       fun z=>U z^a*V z^b*(V z-U z)^(c+1) := by funext;simp only [Semiring.pow_succ];grind
   rw [ex] at h;exact h

theorem self_loop (z:Boundary R) (es:List (Leg×Leg)) (h:¬good es) : prodEdges z es=0 := by
 induction es with
 | nil=>simp [good] at h
 | cons p es ih=>
   by_cases hz:p.1=p.2
   · simp [prodEdges,hz,bracket];grind
   · have ht:¬good es := by intro hy;apply h;intro q hq;rcases List.mem_cons.mp hq with rfl|H;exact hz;exact hy q H
     rw [prodEdges,ih ht];grind

theorem matching_in_span (es:List (Leg×Leg)) (n:Nat) (hd:∀i,incident es i=n) :
    Span n (fun z:Boundary R=>prodEdges z es) := by
 by_cases hg:good es
 · obtain ⟨e1,e2,e3,total⟩:=grouped es n hg hd
   let a:=countE es .ab;let b:=countE es .ac;let c:=countE es .ad
   have eqn:∀z:Boundary R, prodEdges z es=orient es*(U z^a*V z^b*(V z-U z)^c) := by
     intro z;rw [split_edges];apply congrArg (fun t:R=>orient es*t)
     unfold factored;dsimp [a,b,c];rw [←e1,←e2,←e3,←pluecker]
     simp only [U,V,braw,edgeEnds,CommSemiring.mul_pow];grind
   have hh:=Span.lin (orient es) 0 (binomial_chart (R:=R) a b c) (zeroSpan (R:=R) (a+b+c))
   change a+b+c=n at total
   rw [total] at hh
   have ex:(fun z:Boundary R=>orient es*(U z^a*V z^b*(V z-U z)^c)+0*0)=fun z=>prodEdges z es := by
     funext z;rw [eqn];grind
   rw [ex] at hh;exact hh
 · rw [show (fun z:Boundary R=>prodEdges z es)=fun _=>0 by funext z;exact self_loop z es hg]
   exact zeroSpan n
#print axioms matching_in_span
end LQG.Geometry.FourFaceMatchingSpace
