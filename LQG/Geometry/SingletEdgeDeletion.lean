import LQG.Geometry.GeneralGeometricMoments
/-! A new bridge between the full projector and one selected valence-bond
restraint. Antisymmetrizing two physical ket slots in the (2n+2)-leg
singlet projector deletes them and leaves the ENTIRE 2n-leg projector.
This avoids choosing a recoupling basis in the rest of the vertex. -/
namespace LQG.Geometry.SingletEdgeDeletion
open Lean.Grind
open LQG.Geometry.AllHalfMagneticProjector LQG.Geometry.AllHalfProjectorCoefficients
open LQG.Geometry.AllHalfMatchingResolution LQG.Geometry.GeneralSpinorGaussNorm
open LQG.Geometry.GeneralGeometricMoments
variable {R:Type} [CommRing R]

theorem adjacent (n d:Nat) (h:d≤n) :
    coeff (n+1) (d+1)-coeff (n+1) d = (n+2:Int)*coeff n d := by
  have h0:n+1-(d+1)=n-d := by omega
  have h1:n+1-d=(n-d)+1 := by omega
  have h2:(↑(n-d):Int)=(n:Int)-(d:Int) := by omega
  simp only [coeff,h0,h1,fac,sfac,Int.natCast_add,Int.natCast_one,h2];grind

theorem straight (n:Nat) (t:Word) :
    entry (n+1) ((false,false)::(true,true)::t)-
    entry (n+1) ((false,true)::(true,false)::t)=(n+2:Int)*entry n t := by
  have hs:balanced (n+1) ((false,false)::(true,true)::t) ↔ balanced n t := by
    unfold balanced left right l occ;simp;omega
  have hc:balanced (n+1) ((false,true)::(true,false)::t) ↔ balanced n t := by
    unfold balanced left right l occ;simp;omega
  have hu:l ((false,false)::(true,true)::t)=l t+1 := by simp [l,occ]
  have hv:l ((false,true)::(true,false)::t)=l t := by simp [l,occ]
  by_cases h:balanced n t
  · have hd:l t≤n := by rcases h with ⟨_,hh,_⟩;unfold left at hh;omega
    simp [entry,hs.mpr h,hc.mpr h,h,hu,hv,adjacent n _ hd]
  · have ha:¬balanced (n+1) ((false,false)::(true,true)::t):=fun hh=>h (hs.mp hh)
    have hb:¬balanced (n+1) ((false,true)::(true,false)::t):=fun hh=>h (hc.mp hh)
    simp [entry,ha,hb,h]

theorem same_bra (n:Nat) (a c d:Bool) (t:Word) :
    entry n ((a,c)::(a,d)::t)=entry n ((a,d)::(a,c)::t) := entry_relabel _ (.swap _ _ _)

/-- Unnormalized integer kernel, before any coherent state or denominator. -/
theorem magnetic_delete (n:Nat) (a b c d:Bool) (t:Word) :
    entry (n+1) ((a,c)::(b,d)::t)-entry (n+1) ((a,d)::(b,c)::t)=
    (n+2:Int)*eps a b*eps c d*entry n t := by
  have s:=straight n t
  have r1:entry (n+1) ((true,true)::(false,false)::t)=entry (n+1) ((false,false)::(true,true)::t) :=
    entry_relabel _ (.swap _ _ _)
  have r2:entry (n+1) ((true,false)::(false,true)::t)=entry (n+1) ((false,true)::(true,false)::t) :=
    entry_relabel _ (.swap _ _ _)
  by_cases hb:a=b
  · subst b;rw [same_bra];simp [eps]
  · cases a <;> cases b <;> cases c <;> cases d <;> simp [eps,r1,r2] at * <;> grind

attribute [local instance] Ring.intCast
/-- Spectator tensors may be arbitrary (and need not be pure spinors).
Thus the local deletion survives genuine magnetic matrix contractions. -/
theorem spectator_delete (n:Nat) (a b c d:Bool) (t:Word) (ds:List (CoherentMatchingTensor.Site R)) :
    magneticElement (n+1) ((a,c)::(b,d)::t) ds -
    magneticElement (n+1) ((a,d)::(b,c)::t) ds =
    ((n+2:Int)*eps a b*eps c d:R)*magneticElement n t ds := by
  induction ds generalizing t with
  | nil =>
    simp only [magneticElement]
    have h:=congrArg (fun (x:Int)=>(x:R)) (magnetic_delete n a b c d t)
    grind
  | cons z ds ih =>
    have h1:=ih (t++[(false,false)])
    have h2:=ih (t++[(false,true)])
    have h3:=ih (t++[(true,false)])
    have h4:=ih (t++[(true,true)])
    simp only [magneticElement,List.cons_append]
    grind

#print axioms magnetic_delete
#print axioms spectator_delete
end LQG.Geometry.SingletEdgeDeletion
