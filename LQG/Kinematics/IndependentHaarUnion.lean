import LQG.Kinematics.CubicRefinement
/-! Infinite edge-index Haar products on two disjoint families can be
merged even when neither is countable. Finite measurable boxes suffice;
this does not assume product-topology Borel measurability of arbitrary
subsets of an uncountable configuration space. -/
noncomputable section
namespace LQG.Kinematics.Graph.Infinite
open MeasureTheory MeasureTheory.Measure Set
def merge {A B:Type*} (p:(A→SU2)×(B→SU2)):A⊕B→SU2:=Sum.elim p.1 p.2
theorem merge_law (A B:Type*):MeasurePreserving (merge (A:=A) (B:=B)) ((edgeLaw A).prod (edgeLaw B)) (edgeLaw (A⊕B)):=by
  have m:Measurable (merge (A:=A) (B:=B)):=by apply measurable_pi_iff.mpr;rintro (i|j);exact (measurable_pi_apply i).comp measurable_fst;exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨m,eq_infinitePi _ ?_⟩;intro K t ht
  have a (i:A) (h:i∈K.toLeft):MeasurableSet (t (.inl i)):=ht _ (Finset.mem_toLeft.mp h)
  have b (j:B) (h:j∈K.toRight):MeasurableSet (t (.inr j)):=ht _ (Finset.mem_toRight.mp h)
  have pre:merge ⁻¹' (Set.pi (↑K) t)=(Set.pi (↑K.toLeft) (fun i=>t (.inl i))) ×ˢ (Set.pi (↑K.toRight) (fun j=>t (.inr j))):=by
    ext ⟨x,y⟩;constructor
    · intro h;exact ⟨fun i hi=>h (.inl i) (Finset.mem_toLeft.mp hi),fun j hj=>h (.inr j) (Finset.mem_toRight.mp hj)⟩
    · rintro ⟨h,k⟩ (i|j) ok
      · exact h i (Finset.mem_toLeft.mpr ok)
      · exact k j (Finset.mem_toRight.mpr ok)
  rw [Measure.map_apply m (.pi K.countable_toSet ht),pre,Measure.prod_prod,edgeLaw,infinitePi_pi _ a,infinitePi_pi _ b,
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
#print axioms merge_law
end LQG.Kinematics.Graph.Infinite
