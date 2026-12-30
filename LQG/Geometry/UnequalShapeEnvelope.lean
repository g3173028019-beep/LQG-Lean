import LQG.Geometry.FourFaceHaarSpan
/-! No pairing equality is assumed among the four external spins.
Every labelled singlet matching carries the same forced determinant
envelope. Removing it leaves one equal-degree cross-ratio polynomial.
The factorization is an identity even where this envelope vanishes. -/
namespace LQG.Geometry.UnequalShapeEnvelope
open Lean.Grind Std LQG.Geometry.SchwingerShapeReduction LQG.Geometry.FourFaceMatchingSpace
open LQG.Geometry.FourFaceHaarSpan
open LQG.Geometry.CoherentMatchingTensor (haf Spinor tensor)
open LQG.Geometry.GeneralSpinorGaussNorm (magneticElement arbitrary_spinor_element)
abbrev Spins:=Leg→Nat
def opp : Edge→Edge | .ab=>.cd | .ac=>.bd | .ad=>.bc | .bc=>.ad | .bd=>.ac | .cd=>.ab
def off (m:Spins) (e:Edge):Nat:=
 let a:=edgeEnds e;let b:=edgeEnds (opp e)
 ((m a.1+m a.2)-(m b.1+m b.2))/2
def rankDegree (m:Spins):Nat:=m .a-(off m .ab+off m .ac+off m .ad)
def leftCount (p:List (Leg×Leg)) (e:Edge):Nat:=min (countE p e) (countE p (opp e))
variable {R T:Type} [CommRing R]
def env (m:Spins) (z:Boundary R):=
 braw z .ab^(off m .ab)*braw z .ac^(off m .ac)*braw z .ad^(off m .ad)*
 braw z .bc^(off m .bc)*braw z .bd^(off m .bd)*braw z .cd^(off m .cd)
theorem offset (p:List (Leg×Leg)) (ok:good p) (m:Spins) (tags:∀j,incident p j=m j) (e:Edge):
 countE p e=off m e+leftCount p e := by
 have D:=degrees p ok;have a:=tags .a;have b:=tags .b;have c:=tags .c;have d:=tags .d
 cases e <;> simp only [off,leftCount,edgeEnds,opp] <;> omega
theorem source (p:List (Leg×Leg)) (ok:good p) (m:Spins) (tags:∀j,incident p j=m j):
 leftCount p .ab+leftCount p .ac+leftCount p .ad=rankDegree m := by
 have a:=offset p ok m tags .ab;have b:=offset p ok m tags .ac;have c:=offset p ok m tags .ad
 have d:incident p .a=m .a:=tags .a
 have e:=degrees p ok
 unfold rankDegree;omega
theorem pairs (p:List (Leg×Leg)) (e:Edge):leftCount p (opp e)=leftCount p e:=by
 cases e <;> simp only [leftCount,opp] <;> omega
theorem divided (p:List (Leg×Leg)) (ok:good p) (m:Spins) (tags:∀j,incident p j=m j) (z:Boundary R):
 prodEdges z p=env m z*(orient p*(U z^(leftCount p .ab)*V z^(leftCount p .ac)*(V z-U z)^(leftCount p .ad))) := by
 rw [split_edges,←pluecker]
 have ca:leftCount p .cd=leftCount p .ab:=pairs p .ab
 have cb:leftCount p .bd=leftCount p .ac:=pairs p .ac
 have cc:leftCount p .bc=leftCount p .ad:=pairs p .ad
 simp only [factored,offset p ok m tags,braw,edgeEnds,env,U,V,Semiring.pow_add,CommSemiring.mul_pow,ca,cb,cc]
 grind
def Image (m:Spins) (F:Boundary R→R):Prop:=
 ∃g:Boundary R→R,Span (rankDegree m) g ∧ ∀z,F z=env m z*g z
theorem inside (p:List (Leg×Leg)) (m:Spins) (tags:∀j,incident p j=m j):
 Image m (fun z:Boundary R=>prodEdges z p) := by
 by_cases hg:good p
 · let A:=leftCount p .ab;let B:=leftCount p .ac;let C:=leftCount p .ad
   let f:=fun z:Boundary R=>U z^A*V z^B*(V z-U z)^C
   have H:Span (rankDegree m) f:=source p hg m tags ▸ binomial_chart _ _ _
   refine ⟨fun z=>orient p*f z+0*0,Span.lin _ 0 H (zeroSpan _),?_⟩
   intro z;have q:=divided p hg m tags z;change _=env m z*(orient p*(U z^A*V z^B*(V z-U z)^C)+0*0);grind
 · exact ⟨fun _=>0,zeroSpan _,fun z=>by change prodEdges z p=env m z*0;rw [self_loop z p hg];grind⟩
theorem linear (m:Spins) (x y:R) (f g:Boundary R→R) (h:Image m f) (k:Image m g):
 Image m (fun z=>x*f z+y*g z):=by
 obtain ⟨F,F0,Fe⟩:=h;obtain ⟨G,G0,Ge⟩:=k
 exact ⟨_,Span.lin x y F0 G0,fun z=>by change x*f z+y*g z=env m z*(x*F z+y*G z);rw [Fe,Ge];grind⟩
theorem empty (m:Spins):Image m (fun _:Boundary R=>(0:R)):=⟨_,zeroSpan _,fun _=>by grind⟩
theorem sumImage {A:Type} (m:Spins) (s:List A) (f:A→Boundary R→R) (h:∀i∈s,Image m (f i)):
 Image m (fun z=>(s.map (fun i=>f i z)).sum):=by
 induction s with
 | nil=>exact empty m
 | cons a s ih=>
  have e:=linear m 1 1 _ _ (h a (.head _)) (ih (fun i hi=>h i (.tail _ hi)))
  simpa only [Semiring.one_mul,List.map_cons,List.sum_cons] using e

/-- Genuine four-independent-spin magnetic projector, arbitrary magnetic
bras at all sites (not already-intertwined bras). -/
theorem physical (n:Nat) (s:List T) (tag:T→Leg) (bra:T→Spinor R) (m:Spins)
 (tags:∀j,(s.map tag).count j=m j):
 Image m (fun z=>magneticElement n [] ((s.map (fun x=>(bra x,z (tag x)))).map (fun p=>tensor p.1 p.2))) := by
 let W:=fun x y=>LQG.Geometry.CoherentMatchingTensor.bracket (bra x) (bra y)
 have each (p:List (T×T)) (hp:p∈matchings n s):
    Image m (fun z=>prodW W p*prodEdges z (colored tag p)+0*0) :=
   linear m (prodW W p) 0 _ _ (inside (colored tag p) m (fun j=>(color_degrees tag _ _ _ hp j).symm.trans (tags j))) (empty m)
 have eqn (z:Boundary R):magneticElement n [] ((s.map (fun x=>(bra x,z (tag x)))).map (fun p=>tensor p.1 p.2))=
   ((matchings n s).map (fun p=>prodW W p*prodEdges z (colored tag p)+0*0)).sum:=by
   rw [arbitrary_spinor_element,LQG.Geometry.CoherentMatchingTensor.haf_map,expansion]
   apply congrArg (fun l:List R=>l.sum);apply List.map_congr_left;intro p _
   change prodW (fun x y=>W x y*bracket z (tag x) (tag y)) p=_
   rw [split];grind
 have eqf:=funext eqn
 rw [eqf];exact sumImage m _ _ each
#print axioms physical
end LQG.Geometry.UnequalShapeEnvelope
