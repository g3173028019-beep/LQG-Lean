import LQG.Geometry.GeneralGeometricMoments
/-! Full-site permutation symmetry of the contracted singlet packet. This
allows a geometrical cut/isolation at arbitrary labeled constituents, not
just at the first sites of a particular order. -/
namespace LQG.Geometry.PacketRelabeling
open Lean.Grind
open LQG.Geometry.AllHalfMagneticProjector LQG.Geometry.GeneralSpinorGaussNorm
open LQG.Geometry.GeneralGeometricMoments LQG.Geometry.CoherentMatchingTensor
variable {R:Type} [CommRing R]

theorem perm_pre (n:Nat) (s t:Word) (h:s.Perm t) (ds:List (Site R)) :
    magneticElement n s ds=magneticElement n t ds := by
  induction ds generalizing s t with
  | nil => simp [magneticElement,entry_relabel n h]
  | cons d l ih =>
    simp only [magneticElement]
    rw [ih _ _ (h.append_right [(false,false)]),ih _ _ (h.append_right [(false,true)]),
        ih _ _ (h.append_right [(true,false)]),ih _ _ (h.append_right [(true,true)])]

theorem swap_first (n:Nat) (pre:Word) (d e:Site R) (t:List (Site R)) :
    magneticElement n pre (d::e::t)=magneticElement n pre (e::d::t) := by
  have hs (p q:BitPair) : magneticElement n ((pre++[p])++[q]) t=magneticElement n ((pre++[q])++[p]) t :=
    perm_pre _ _ _ (by simpa [List.append_assoc] using (List.Perm.swap q p []).append_left pre) _
  have h1:=hs (false,false) (false,true);have h2:=hs (false,false) (true,false)
  have h3:=hs (false,false) (true,true);have h4:=hs (false,true) (true,false)
  have h5:=hs (false,true) (true,true);have h6:=hs (true,false) (true,true)
  simp only [magneticElement];rw [h1,h2,h3,h4,h5,h6];grind

theorem perm_sites (n:Nat) (pre:Word) {s t:List (Site R)} (h:s.Perm t) :
    magneticElement n pre s=magneticElement n pre t := by
  induction h generalizing pre with
  | nil => rfl
  | cons p h ih => simp only [magneticElement,ih]
  | swap p q t => exact swap_first _ _ _ _ _
  | trans h1 h2 ih1 ih2 => exact (ih1 _).trans (ih2 _)

theorem holes_perm {A:Type} (t:List A) (h:A×List A) (hm:h∈holesG t) :
    t.Perm (h.1::h.2) := by
  induction t generalizing h with
  | nil => simp [holesG] at hm
  | cons x t ih =>
    simp only [holesG,List.mem_cons,List.mem_map] at hm
    rcases hm with rfl|⟨k,hk,rfl⟩
    · exact List.Perm.refl _
    · exact (List.Perm.cons x (ih k hk)).trans (.swap _ _ _)

def pairs {A:Type} : List A→List (A×A×List A)
  | [] => []
  | h::t => (holesG t).map (fun z=>(h,z.1,z.2))++
      (pairs t).map (fun z=>(z.1,z.2.1,h::z.2.2))

theorem pairs_perm {A:Type} (t:List A) (j:A×A×List A) (h:j∈pairs t) :
    t.Perm (j.1::j.2.1::j.2.2) := by
  induction t generalizing j with
  | nil => simp [pairs] at h
  | cons x t ih =>
    simp only [pairs,List.mem_append,List.mem_map] at h
    rcases h with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · exact List.Perm.cons x (holes_perm t q hq)
    · exact (List.Perm.cons x (ih q hq)).trans ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (.swap _ _ _)))

theorem holes_count {A:Type} (v:List A) : (holesG v).length=v.length := by
  induction v with
  | nil => rfl
  | cons h t ih => simp [holesG,ih]
theorem twice_pairs {A:Type} (v:List A) : 2*(pairs v).length+v.length=v.length*v.length := by
  induction v with
  | nil => rfl
  | cons h t ih =>
    simp only [pairs,List.length_append,List.length_map,holes_count,List.length_cons];grind
#print axioms perm_sites
#print axioms pairs_perm
end LQG.Geometry.PacketRelabeling
