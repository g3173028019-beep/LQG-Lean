import LQG.Geometry.FourFaceMatchingSpace
/-! The full coherent magnetic projection of four symmetric spin-n/2 legs,
with arbitrary independent bra spinors at all 4n constituent slots. The
entire boundary polynomial lies in the homogeneous n+1 monomial chart.
This is an image theorem for the previously constructed actual Haar matrix. -/
namespace LQG.Geometry.FourFaceHaarSpan
open Lean.Grind LQG.Geometry.SchwingerShapeReduction LQG.Geometry.FourFaceMatchingSpace
open LQG.Geometry.CoherentMatchingTensor (haf holesG Spinor tensor)
open LQG.Geometry.GeneralSpinorGaussNorm (magneticElement arbitrary_spinor_element)
open LQG.Geometry.PacketRelabeling (holes_perm)
open LQG.Geometry.ObservableMarkedPaths (sum_flat)
open LQG.Geometry.TwoRayCoherentIntertwiner (sum_out_factor)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {R T:Type} [CommRing R]
def matchings : Nat→List T→List (List (T×T))
 | 0,[]=>[[]] | 0,_::_=>[] | _+1,[]=>[]
 | n+1,p::t=>(holesG t).flatMap (fun h=>(matchings n h.2).map (fun s=>(p,h.1)::s))
def ends (s:List (T×T)) := s.flatMap (fun q=>[q.1,q.2])
def prodW (w:T→T→R) : List (T×T)→R
 | []=>1 | p::t=>w p.1 p.2*prodW w t

theorem coverage (n:Nat) (t:List T) (s:List (T×T)) (hs:s∈matchings n t) :
    t.Perm (ends s) := by
 induction n generalizing t s with
 | zero=>
   cases t with
   | nil=>simp [matchings] at hs;subst s;simp [ends]
   | cons a t=>simp [matchings] at hs
 | succ n ih=>
   cases t with
   | nil=>simp [matchings] at hs
   | cons p t=>
     simp only [matchings,List.mem_flatMap,List.mem_map] at hs
     obtain ⟨h,hh,l,hl,rfl⟩:=hs
     exact (List.Perm.cons p (holes_perm t h hh)).trans (List.Perm.cons p (List.Perm.cons h.1 (ih _ _ hl)))

theorem expansion (w:T→T→R) (n:Nat) (t:List T) :
    haf w n t=((matchings n t).map (prodW w)).sum := by
 induction n generalizing t with
 | zero=>cases t <;> simp [haf,matchings,prodW];grind
 | succ n ih=>
   cases t with
   | nil=>rfl
   | cons p t=>
     simp only [haf,ih,matchings,sum_flat,List.map_map,Function.comp_def,prodW,sum_out_factor]

def colored (tag:T→Leg) (s:List (T×T)) := s.map (fun q=>(tag q.1,tag q.2))
theorem color_degrees (tag:T→Leg) (n:Nat) (t:List T) (s:List (T×T)) (hs:s∈matchings n t) (i:Leg) :
    (t.map tag).count i=incident (colored tag s) i := by
 have e:=((coverage n t s hs).map tag).count_eq i
 have eq':(ends s).map tag=(colored tag s).flatMap (fun q=>[q.1,q.2]) := by
   clear e hs
   induction s with
   | nil=>rfl
   | cons h s ih=>simp only [ends,colored,List.flatMap_cons,List.map_append,List.map_cons,List.map_nil,List.cons_append,
        List.nil_append] at ih ⊢;rw [ih]
 exact e.trans (congrArg (List.count i) eq')

theorem split (w:T→T→R) (tag:T→Leg) (z:Boundary R) (s:List (T×T)) :
    prodW (fun p q=>w p q*bracket z (tag p) (tag q)) s = prodW w s*prodEdges z (colored tag s) := by
 induction s with
 | nil=>simp [prodW,prodEdges,colored];grind
 | cons h s ih=>simp only [prodW,ih,colored,List.map_cons,prodEdges];grind

theorem sumSpan {A:Type} (n:Nat) (v:List A) (f:A→Boundary R→R)
    (h:∀i∈v,Span n (f i)) : Span n (fun z=>(v.map (fun i=>f i z)).sum) := by
 induction v with
 | nil=>exact zeroSpan n
 | cons p v ih=>
   have hh:=Span.lin 1 1 (h p (by simp)) (ih (fun i hi=>h i (by simp [hi])))
   have e:(fun z=>1*f p z+1*(v.map (fun i=>f i z)).sum)=fun z=>((p::v).map (fun i=>f i z)).sum := by
     funext z;simp;grind
   rw [e] at hh;exact hh

theorem arbitrary_bra_chart (tag:T→Leg) (w:T→T→R) (n:Nat) (t:List T)
    (h:∀i:Leg,(t.map tag).count i=n) :
    Span n (fun z=>haf (fun p q=>w p q*bracket z (tag p) (tag q)) (2*n) t) := by
 have zmem (s:List (T×T)) (hs:s∈matchings (2*n) t) :
   Span n (fun z=>prodW (fun p q=>w p q*bracket z (tag p) (tag q)) s) := by
   have h0:=matching_in_span (R:=R) (colored tag s) n (fun i=>(color_degrees tag _ _ _ hs i).symm.trans (h i))
   have hh:=Span.lin (prodW w s) 0 h0 (zeroSpan (R:=R) n)
   have e:(fun z=>prodW w s*prodEdges z (colored tag s)+0*0)=
     fun z=>prodW (fun p q=>w p q*bracket z (tag p) (tag q)) s := by
     funext z;rw [split];grind
   rw [e] at hh;exact hh
 have eq':(fun z:Boundary R=>haf (fun p q=>w p q*bracket z (tag p) (tag q)) (2*n) t)=
   fun z=>((matchings (2*n) t).map (fun s=>prodW (fun p q=>w p q*bracket z (tag p) (tag q)) s)).sum :=
   funext (fun _=> expansion _ _ _)
 rw [eq'];exact sumSpan n _ _ zmem

theorem physical (n:Nat) (t:List T) (tag:T→Leg) (bra:T→Spinor R)
    (h:∀i:Leg,(t.map tag).count i=n) :
    Span n (fun z=>magneticElement (2*n) []
      ((t.map (fun x=>(bra x,z (tag x)))).map (fun x=>tensor x.1 x.2))) := by
 have eq':(fun z:Boundary R=>magneticElement (2*n) []
   ((t.map (fun x=>(bra x,z (tag x)))).map (fun x=>tensor x.1 x.2)))=
   fun z=>haf (fun p q=>LQG.Geometry.CoherentMatchingTensor.bracket (bra p) (bra q)*bracket z (tag p) (tag q)) (2*n) t := by
   funext z;rw [arbitrary_spinor_element,LQG.Geometry.CoherentMatchingTensor.haf_map];rfl
 rw [eq'];exact arbitrary_bra_chart tag _ n t h
#print axioms physical
end LQG.Geometry.FourFaceHaarSpan
