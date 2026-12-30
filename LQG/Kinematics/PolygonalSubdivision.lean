import LQG.Kinematics.PolygonalCylinders
import Mathlib.Data.Finset.Sort
/-! Construct a common ordered line subdivision for **every** finite set of
straight segments in R³, including overlapping queries. The spatial order
on a supporting affine line is induced by an injective Cartesian
coordinate, not an arbitrary permutation of vertices. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL
open AffineSubspace Finset
attribute [local instance] Classical.decEq

theorem injective_coordinate (x y : Point) : ∃ d : Fin 3, Set.InjOn (fun q : Point => q d) (carrier x y) := by
  by_cases h : x=y
  · subst y; refine ⟨0,?_⟩
    intro a ha b hb _
    have hx : ∀ q∈carrier x x, q=x := by
      intro q hq; obtain ⟨r,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq; simp
    exact (hx a ha).trans (hx b hb).symm
  obtain ⟨d,hd⟩ := Function.ne_iff.mp h
  refine ⟨d,?_⟩; intro a ha b hb hh
  obtain ⟨r,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha
  obtain ⟨s,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb
  change (AffineMap.lineMap x y r) d=(AffineMap.lineMap x y s) d at hh
  simp only [AffineMap.lineMap_apply_module',Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,add_left_inj] at hh
  have : r=s := mul_right_cancel₀ (sub_ne_zero.mpr hd.symm) hh
  rw [this]

def lines (J : Finset Segment) := J.image fun s => carrier s.1 s.2
def key (J : Finset Segment) (s : J) : lines J := ⟨_,mem_image.mpr ⟨s.val,s.property,rfl⟩⟩
def vertices (J : Finset Segment) (L : Line) : Finset Point :=
  (J.filter (fun s=>carrier s.1 s.2=L)).biUnion (fun s=>{s.1,s.2})
theorem end_mem (J : Finset Segment) (s : J) : s.val.1∈vertices J (key J s) ∧ s.val.2∈vertices J (key J s) := by
  have h : s.val ∈ J.filter (fun t=>carrier t.1 t.2=(key J s).val) := mem_filter.mpr ⟨s.property,rfl⟩
  exact ⟨mem_biUnion.mpr ⟨_,h,by simp⟩,mem_biUnion.mpr ⟨_,h,by simp⟩⟩
theorem vertices_in (J : Finset Segment) (L : Line) {x : Point} (hx : x∈vertices J L) : x∈L := by
  obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
  have h := (mem_filter.mp hs).2
  rw [← h]; rcases mem_insert.mp hx with rfl|hx
  · exact left_mem_affineSpan_pair _ _ _
  · obtain rfl := mem_singleton.mp hx; exact right_mem_affineSpan_pair _ _ _

theorem valid_line (J : Finset Segment) (L : lines J) : ∃ s∈J,carrier s.1 s.2=L.val := mem_image.mp L.property
theorem vertices_nonempty (J : Finset Segment) (L : lines J) : (vertices J L).Nonempty := by
  obtain ⟨s,hs,h⟩ := valid_line J L
  exact ⟨s.1,mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨hs,h⟩,by simp⟩⟩

theorem hasAxis (J : Finset Segment) (L : lines J) : ∃ d : Fin 3, Set.InjOn (fun x : Point => x d) L.val := by
  obtain ⟨s,hs,h⟩ := valid_line J L; rw [← h]; exact injective_coordinate _ _
def axis (J : Finset Segment) (L : lines J) := (hasAxis J L).choose
theorem axis_inj (J : Finset Segment) (L : lines J) : Set.InjOn (fun x : Point => x (axis J L)) L.val :=
  (hasAxis J L).choose_spec

def values (J : Finset Segment) (L : lines J) := (vertices J L).image fun x => x (axis J L)
def valEquiv (J : Finset Segment) (L : lines J) : vertices J L ≃ values J L := by
  let f (x:vertices J L) : values J L := ⟨x.val (axis J L), mem_image.mpr ⟨_,x.property,rfl⟩⟩
  apply Equiv.ofBijective f; constructor
  · intro x y h; exact Subtype.ext (axis_inj J L (vertices_in J _ x.property) (vertices_in J _ y.property) (congrArg Subtype.val h))
  · intro s; obtain ⟨x,hx,he⟩ := mem_image.mp s.property; exact ⟨⟨x,hx⟩,Subtype.ext he⟩

def length (J : Finset Segment) (L : lines J) := (values J L).card-1
theorem count (J : Finset Segment) (L : lines J) : (values J L).card=length J L+1 := by
  have h : (values J L).Nonempty := (vertices_nonempty J L).image _
  have := Finset.card_pos.mpr h; unfold length; omega

def order (J : Finset Segment) (L : lines J) := (values J L).orderIsoOfFin (count J L)
def points (J : Finset Segment) (L : lines J) : Fin (length J L+1) ≃ vertices J L :=
  (order J L).toEquiv.trans (valEquiv J L).symm

theorem coordinates (J : Finset Segment) (L : lines J) (i : Fin (length J L+1)) :
    ((points J L i).val (axis J L))=(order J L i).val := by
  exact congrArg Subtype.val ((valEquiv J L).apply_symm_apply (order J L i))

theorem carrier_selected {r s x y : Point} {L : Line} (eq : carrier r s=L)
    (hx : x∈L) (hy : y∈L) (hne : x≠y) : carrier x y=L := by
  subst L; exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hne

def canonicalGrid (J : Finset Segment) : LineGrid (lines J) where
  len := length J
  support := Subtype.val
  site k i := (points J k i).val
  injFlag := by
    rintro ⟨k,i⟩ ⟨l,j⟩ eq
    have he : k=l := Subtype.ext (congrArg Prod.fst eq); subst l
    have hi : i=j := (points J k).injective (Subtype.ext (congrArg Prod.snd eq))
    subst j; rfl
  lineEq k i := by
    obtain ⟨s,_,h⟩ := valid_line J k
    have a := vertices_in J _ (points J k i.castSucc).property
    have b := vertices_in J _ (points J k i.succ).property
    apply carrier_selected h a b
    intro eq; have e := (points J k).injective (Subtype.ext eq)
    have he : i.val=i.val+1 := congrArg Fin.val e
    omega

theorem ordered_points (J : Finset Segment) (k : lines J) :
    StrictMono fun i => (canonicalGrid J).site k i (axis J k) := by
  change StrictMono (fun i : Fin (length J k+1) => (points J k i).val (axis J k))
  intro i j hij
  change (points J k i).val (axis J k) < (points J k j).val (axis J k)
  rw [coordinates J k i,coordinates J k j]; exact (order J k).strictMono hij

#print axioms injective_coordinate
#print axioms canonicalGrid
#print axioms ordered_points
end LQG.Kinematics.Graph.PL
