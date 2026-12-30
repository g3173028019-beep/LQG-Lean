import LQG.Geometry.PairedSpinorLift
import LQG.Geometry.FourFaceHaarSpan
/-! The bracket-lift chart exhausts the true Haar image when the four
face spins come in two unequal pairs. Equal-spin homogeneity is not
assumed and vanishing [01] is never cancelled. -/
namespace LQG.Geometry.PairedSpinHaarSpan
open Lean.Grind LQG.Geometry.SchwingerShapeReduction LQG.Geometry.PairedSpinorLift
open LQG.Geometry.FourFaceMatchingSpace LQG.Geometry.FourFaceHaarSpan
open LQG.Geometry.CoherentMatchingTensor (Spinor haf tensor)
open LQG.Geometry.GeneralSpinorGaussNorm (magneticElement arbitrary_spinor_element)
set_option maxHeartbeats 1800000
variable {R T:Type} [CommRing R]
def occupation (m p:Nat) : Leg→Nat | .a|.b=>m+p | _=>m
def liftedSpan (m p:Nat) (f:Boundary R→R) := ∃g:Boundary R→R, Span m g ∧ ∀z,f z=(B0 z)^p*g z

theorem span_zero (m p:Nat) : liftedSpan m p (fun _:Boundary R=>0) :=
 ⟨fun _=>0,zeroSpan m,fun _=>by grind⟩
theorem lin (a b:R) {m p:Nat} {f g:Boundary R→R} (hf:liftedSpan m p f) (hg:liftedSpan m p g) :
 liftedSpan m p (fun z=>a*f z+b*g z) := by
 obtain ⟨F,hF,e⟩:=hf;obtain ⟨G,hG,t⟩:=hg
 refine ⟨_,Span.lin a b hF hG,?_⟩;intro z;change a*f z+b*g z=_;rw [e,t];grind

theorem matching (es:List (Leg×Leg)) (m p:Nat) (h:∀i,incident es i=occupation m p i) :
 liftedSpan m p (fun z:Boundary R=>prodEdges z es) := by
 by_cases hg:good es
 · have deg:=degrees es hg
   have ⟨a,b,c,d⟩:=And.intro (h .a) (And.intro (h .b) (And.intro (h .c) (h .d)))
   simp only [occupation] at a b c d
   have ab:countE es .ab=countE es .cd+p:=by omega
   have ac:countE es .ac=countE es .bd:=by omega
   have ad:countE es .ad=countE es .bc:=by omega
   have mm:countE es .cd+countE es .ac+countE es .ad=m:=by omega
   let x:=countE es .cd;let y:=countE es .ac;let u:=countE es .ad
   have sp:=binomial_chart (R:=R) x y u
   change x+y+u=m at mm;rw [mm] at sp
   refine ⟨_,Span.lin (orient es) 0 sp (zeroSpan m),?_⟩;intro z
   change prodEdges z es=_;rw [split_edges];unfold factored;rw [ab,←ac,←ad,←pluecker]
   simp only [B0,U,V,braw,edgeEnds,CommSemiring.mul_pow,Semiring.pow_add,x,y,u];grind
 · refine ⟨_,zeroSpan m,?_⟩;intro z;change prodEdges z es=_;rw [self_loop z es hg];grind

theorem sum_field {D:Type} (m p:Nat) (l:List D) (f:D→Boundary R→R)
 (h:∀x∈l,liftedSpan m p (f x)) : liftedSpan m p (fun z=>(l.map (fun x=>f x z)).sum) := by
 induction l with
 | nil=>exact span_zero _ _
 | cons t l ih=>
   have g:=lin 1 1 (h t (by simp)) (ih (fun x hx=>h x (by simp [hx])))
   have e:(fun z=>1*f t z+1*(l.map (fun i=>f i z)).sum)=fun z=>((t::l).map (fun i=>f i z)).sum := by funext;simp <;> grind
   rwa [e] at g

theorem physical (m p:Nat) (t:List T) (tag:T→Leg) (bra:T→Spinor R)
 (h:∀i,(t.map tag).count i=occupation m p i) :
 liftedSpan m p (fun z=>magneticElement (2*m+p) [] ((t.map (fun x=>(bra x,z (tag x)))).map (fun x=>tensor x.1 x.2))) := by
 let w:=fun s r=>LQG.Geometry.CoherentMatchingTensor.bracket (bra s) (bra r)
 have eqn (z:Boundary R) : magneticElement (2*m+p) [] ((t.map (fun x=>(bra x,z (tag x)))).map (fun x=>tensor x.1 x.2))=
     ((matchings (2*m+p) t).map (fun s=>prodW (fun x y=>w x y*bracket z (tag x) (tag y)) s)).sum := by
   rw [arbitrary_spinor_element,LQG.Geometry.CoherentMatchingTensor.haf_map]
   exact expansion _ _ _
 simp only [eqn]
 apply sum_field;intro s hs
 have a:=matching (R:=R) (colored tag s) m p (fun i=>(color_degrees tag _ _ _ hs i).symm.trans (h i))
 have z:=lin (prodW w s) 0 a (span_zero (R:=R) m p)
 have e:(fun y:Boundary R=>prodW w s*prodEdges y (colored tag s)+0*0)=fun y=>prodW (fun x t=>w x t*bracket y (tag x) (tag t)) s := by
   funext y;rw [split];grind
 rwa [e] at z
#print axioms physical
end LQG.Geometry.PairedSpinHaarSpan
