import LQG.Kinematics.PolygonalAL
import Mathlib.Analysis.Convex.Segment
/-! Product Haar for every finite graph of genuine (not necessarily cubic)
straight edges that has no internal collinear vertex, no degenerate edge,
and no duplicate orientation of the same unoriented edge. Transverse line
intersections are unrestricted. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL
open MeasureTheory MeasureTheory.Measure Finset
open LQG.Kinematics.Graph.Infinite (edgeLaw orient)
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq

private theorem affine_between {a b r:ℝ}
    (h : (a < r*(b-a)+a ∧ r*(b-a)+a < b) ∨ (b < r*(b-a)+a ∧ r*(b-a)+a < a)) : 0 < r ∧ r < 1 := by
  have sorted {a b r : ℝ} (ha:a < r*(b-a)+a) (hb:r*(b-a)+a < b) : 0 < r ∧ r < 1 := by
    have d : 0 < b-a := by linarith
    exact ⟨(mul_lt_mul_iff_left₀ d).mp (by linarith : 0*(b-a) < r*(b-a)),
      (mul_lt_mul_iff_left₀ d).mp (by linarith : r*(b-a) < 1*(b-a))⟩
  rcases h with h|h
  · exact sorted h.1 h.2
  · exact sorted (a:=b) (b:=a) (r:=r) (by nlinarith [h.2]) (by nlinarith [h.1])

theorem geometric_middle {x y z : Point} (d : Fin 3) (hz:z∈carrier x y)
    (h:(x d < z d ∧ z d < y d) ∨ (y d < z d ∧ z d < x d)) : z∈openSegment ℝ x y := by
  obtain ⟨r,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  apply lineMap_mem_openSegment
  apply affine_between
  simpa only [AffineMap.lineMap_apply_module',Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] using h

structure Clean (J : Finset Segment) : Prop where
  nonconstant (s:J) : s.val.1≠s.val.2
  interior (s:J) (p : vertices J (key J s)) : p.val∉openSegment ℝ s.val.1 s.val.2
  once (s t:J) : s.val.1=t.val.2 → s.val.2=t.val.1 → s=t

private theorem no_integer_between {n:ℕ} {l r : Fin (n+1)} (ne:l≠r)
    (adj : ∀ i : Fin (n+1), ¬((l < i ∧ i < r) ∨ (r < i ∧ i < l))) :
    ∃ i : Fin n, (l=i.castSucc ∧ r=i.succ) ∨ (r=i.castSucc ∧ l=i.succ) := by
  have ordered (a b : Fin (n+1)) (h:a < b) (gap : ∀ i, ¬(a < i ∧ i < b)) :
      ∃ i : Fin n, a=i.castSucc ∧ b=i.succ := by
    have h₁:a.val < b.val := h
    have h₂ : b.val=a.val+1 := by
      by_contra hn
      let i : Fin (n+1) := ⟨a.val+1,by omega⟩
      exact gap i ⟨show a.val < i.val by dsimp [i]; omega,show i.val < b.val by dsimp [i]; omega⟩
    let i : Fin n := ⟨a.val,by omega⟩
    exact ⟨i,Fin.ext rfl,Fin.ext h₂⟩
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨i,hi⟩ := ordered l r h (fun i H=>adj i (Or.inl H)); exact ⟨i,Or.inl hi⟩
  · obtain ⟨i,hi⟩ := ordered r l h (fun i H=>adj i (Or.inr H)); exact ⟨i,Or.inr hi⟩

namespace LineGrid
variable {K : Type*} (G : LineGrid K)
abbrev Atom := (k:K) × Fin (G.len k)
def segment (t : G.Atom) : Segment := (G.site t.1 t.2.castSucc,G.site t.1 t.2.succ)
def flat (a : Segment→SU2) (t : G.Atom) := a (G.segment t)
theorem flat_haar : MeasurePreserving G.flat law (edgeLaw G.Atom) := by
  let q := (MeasurableEquiv.piCurry (fun k (_:Fin (G.len k))=>SU2)).symm
  have f : MeasurePreserving q (infinitePi fun k=>edgeLaw (Fin (G.len k))) (edgeLaw G.Atom) :=
    ⟨q.measurable,infinitePi_map_piCurry_symm (fun k (_:Fin (G.len k))=>H)⟩
  exact f.comp G.independent_increments

theorem select_haar {D : Type*} [Fintype D] (ι : D ↪ G.Atom) (reverse : D→Bool) :
    MeasurePreserving (fun a i => orient (reverse i) (G.flat a (ι i))) law (graphHaar D) := by
  have h (i : D) : MeasurePreserving (orient (reverse i)) H H := by
    cases reverse i
    · exact MeasurePreserving.id H
    · exact reverse_haar
  exact (measurePreserving_pi _ _ h).comp ((Interval.distinct_frames ι).comp G.flat_haar)
end LineGrid

theorem cells_exist (J : Finset Segment) (h:Clean J) (s:J) :
    ∃ t : (canonicalGrid J).Atom, (canonicalGrid J).segment t=s.val ∨ (canonicalGrid J).segment t=s.val.swap := by
  let k := key J s
  let l := sourceOrd J s
  let r := targetOrd J s
  have hl : (canonicalGrid J).site k l = s.val.1 := source_pt J s
  have hr : (canonicalGrid J).site k r = s.val.2 := target_pt J s
  have ne : l≠r := fun eq=>h.nonconstant s (hl.symm.trans ((congrArg ((canonicalGrid J).site k) eq).trans hr))
  have gap (i : Fin (length J k+1)) : ¬((l < i ∧ i < r) ∨ (r < i ∧ i < l)) := by
    intro mid; apply h.interior s (points J k i)
    apply geometric_middle (axis J k) (vertices_in J _ (points J k i).property)
    have mon := ordered_points J k
    rw [←hl,←hr]; rcases mid with m|m
    · exact Or.inl ⟨mon m.1,mon m.2⟩
    · exact Or.inr ⟨mon m.1,mon m.2⟩
  obtain ⟨i,hi⟩ := no_integer_between ne gap
  refine ⟨⟨k,i⟩,?_⟩; rcases hi with ⟨hi,hj⟩|⟨hi,hj⟩
  · exact Or.inl (Prod.ext ((congrArg _ hi.symm).trans hl) ((congrArg _ hj.symm).trans hr))
  · exact Or.inr (Prod.ext ((congrArg _ hi.symm).trans hr) ((congrArg _ hj.symm).trans hl))

/-- Genuine finite spatial graph marginal of the global law. -/
theorem embedded_graph_haar (J : Finset Segment) (h:Clean J) :
    MeasurePreserving (J.restrict (π:=fun _:Segment=>SU2)) law (graphHaar J) := by
  choose cell hc using cells_exist J h
  let G := canonicalGrid J
  have inj : Function.Injective cell := by
    intro s t eq
    have eq' : G.segment (cell s)=G.segment (cell t) := congrArg G.segment eq
    rcases hc s with hs|hs <;> rcases hc t with ht|ht
    · exact Subtype.ext (hs.symm.trans (eq'.trans ht))
    · have H := hs.symm.trans (eq'.trans ht); exact h.once s t (congrArg Prod.fst H) (congrArg Prod.snd H)
    · have H := ht.symm.trans (eq'.symm.trans hs); exact (h.once t s (congrArg Prod.fst H) (congrArg Prod.snd H)).symm
    · exact Subtype.ext (Prod.swap_injective (hs.symm.trans (eq'.trans ht)))
  let emb : J ↪ G.Atom := ⟨cell,inj⟩
  let rev (s:J) := decide (G.segment (cell s)≠s.val)
  let sel (a : Segment→SU2) (s:J) := orient (rev s) (G.flat a (emb s))
  have H : MeasurePreserving sel law (graphHaar J) := G.select_haar emb rev
  have M : MeasurePreserving field (edgeLaw Flag) law := ⟨measurable_field,rfl⟩
  have agree : J.restrict ∘ field = sel ∘ field := by
    funext a s
    by_cases hf : G.segment (cell s)=s.val
    · simp [sel,emb,rev,LineGrid.flat,orient,hf,Function.comp_def]
    · have hb : G.segment (cell s)=s.val.swap := (hc s).resolve_left hf
      have hrev : rev s=true := by simp [rev,hf]
      change field a s.val = orient (rev s) (field a (G.segment (cell s)))
      rw [hrev,hb]; change field a (s.val.1,s.val.2) = (field a (s.val.2,s.val.1))⁻¹
      rw [flip a s.val.1 s.val.2,inv_inv]
  refine ⟨J.measurable_restrict,?_⟩
  rw [law,Measure.map_map J.measurable_restrict measurable_field,agree]; exact (H.comp M).map_eq

#print axioms geometric_middle
#print axioms cells_exist
#print axioms embedded_graph_haar
end LQG.Kinematics.Graph.PL
