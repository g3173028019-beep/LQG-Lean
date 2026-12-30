import LQG.Canonical.ChangingSpinWeak
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open Finset
def child(b:Bool):Word ↪ Word:=⟨List.cons b,fun _ _ h=>(List.cons.inj h).2⟩
@[simp] theorem child_apply (b:Bool)(p:Word):child b p=b::p:=rfl
def layer:ℕ→Finset Word
  | 0=>{[]}
  | n+1=>(layer n).map (child false) ∪ (layer n).map (child true)
theorem apart(s:Finset Word):Disjoint (s.map (child false)) (s.map (child true)):=by
  apply Finset.disjoint_left.mpr
  intro w h k
  obtain ⟨p,_,rfl⟩:=Finset.mem_map.mp h
  obtain ⟨q,_,eq⟩:=Finset.mem_map.mp k
  cases eq
@[simp] theorem mem_layer(p:Word)(n:ℕ):p∈layer n ↔ p.length=n:=by
  induction n generalizing p with
  | zero=>simp [layer]
  | succ n ih=>cases p with
    | nil=>simp [layer,Finset.mem_map]
    | cons b p=>cases b <;>simp [layer,Finset.mem_map,ih]
theorem layer_sum {M:Type*}[AddCommMonoid M](f:Word→M)(n:ℕ):
    ∑q∈layer (n+1),f q =∑p∈layer n,(f (false::p)+f (true::p)):=by
  rw [layer,Finset.sum_union (apart _),Finset.sum_map,Finset.sum_map,Finset.sum_add_distrib];rfl
def layerMass(u:H)(n:ℕ):ℝ:=∑p∈layer n,‖u p‖^2
theorem layerMass_nonneg(u:H)(n:ℕ):0≤layerMass u n:=Finset.sum_nonneg fun _ _=>sq_nonneg _
theorem layerMass_summable(u:H):Summable (layerMass u):=by
  have s:=(memℓp_gen_iff (p:=2) (by norm_num)).mp (lp.memℓp u)
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two] at s
  apply summable_of_sum_range_le (layerMass_nonneg u) (c:=∑'p,‖u p‖^2)
  intro n
  have dis:Set.PairwiseDisjoint (↑(range n):Set ℕ) layer:=by
    intro i _ j _ ij;apply Finset.disjoint_left.mpr
    intro p pi pj;exact ij ((mem_layer p i).mp pi |>.symm.trans ((mem_layer p j).mp pj))
  unfold layerMass;rw [←Finset.sum_biUnion dis]
  exact s.sum_le_tsum _ (fun _ _=>sq_nonneg _)
#print axioms mem_layer
#print axioms layerMass_summable
end
end LQG.Canonical.ChangingSpinTree
