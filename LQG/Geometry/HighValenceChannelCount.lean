import LQG.Geometry.HighValenceAdmissibility
import LQG.Geometry.HighValenceChannelFrame

namespace LQG.Geometry.HighValenceChannelCount
noncomputable section
open Finset
open LQG.Geometry.ActualAL
open LQG.Geometry.HighValenceFusionPaths
open LQG.Geometry.HighValenceAdmissibility
open LQG.Geometry.HighValenceChannelFrame (mult)
open LQG.SpinFoam.Edge (PairIndex Channel sizeAt Coupled magneticCoupling)

def dimSum (l:List ℕ) : ℕ := (l.map (fun a=>a+1)).sum

theorem fuse_dims (a b:ℕ) : dimSum (fuse a b)=(a+1)*(b+1) := by
  unfold dimSum fuse
  rw [List.map_ofFn,List.sum_ofFn]
  have h:=Fintype.card_congr (magneticCoupling a b)
  simpa [PairIndex,Coupled,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] using h.symm

theorem flat_dims (a:ℕ) (l:List ℕ) : dimSum (l.flatMap (fuse a))=(a+1)*dimSum l := by
  induction l with
  | nil => simp [dimSum]
  | cons b l ih =>
    change dimSum (fuse a b++l.flatMap (fuse a))=(a+1)*(b+1+dimSum l)
    have h : dimSum (fuse a b++l.flatMap (fuse a))=dimSum (fuse a b)+dimSum (l.flatMap (fuse a)) := by simp [dimSum,List.map_append,List.sum_append]
    rw [h,fuse_dims,ih]
    ring

theorem path_dims (l:List ℕ) : dimSum (paths l)=(l.map (fun a=>a+1)).prod := by
  induction l with
  | nil => simp [dimSum,paths]
  | cons a l ih=>change dimSum ((paths l).flatMap (fuse a))=(a+1)*(l.map (fun a=>a+1)).prod;rw [flat_dims,ih]

theorem weighted_count (M:ℕ) (l:List ℕ) (h:∀a∈l,a≤M) : (∑c:Fin (M+1),l.count (c:ℕ)*(c.val+1))=dimSum l := by
  induction l with
  | nil => simp [dimSum]
  | cons a l ih =>
    have ha:a≤M := h a (by simp)
    have hl : ∀b∈l,b≤M := fun b hb=>h b (List.mem_cons_of_mem _ hb)
    let k:Fin (M+1):=⟨a,by omega⟩
    have hcount (c:Fin (M+1)) : (a::l).count (c:ℕ)=(if c=k then 1 else 0)+l.count (c:ℕ) := by
      have he : (c:ℕ)=a ↔ c=k := ⟨fun he=>Fin.ext he,fun he=>congrArg Fin.val he⟩
      by_cases hc:c=k
      · subst c;simp [k, Nat.add_comm]
      · have hn:(c:ℕ)≠a := fun he'=>hc (he.mp he')
        simp [hc,hn,Ne.symm hn]
    simp_rw [hcount,add_mul,Finset.sum_add_distrib]
    rw [ih hl]
    have hd : (∑c:Fin (M+1),(if c=k then 1 else 0)*(c.val+1))=a+1 := by
      rw [Finset.sum_eq_single k]
      · simp [k]
      · intro c _ hc;simp [hc]
      · simp
    rw [hd]
    rfl

variable {ι:Type} [Fintype ι] [DecidableEq ι]

abbrev Top (n:ι→ℕ) := Fin ((labels n).sum+1)
abbrev AllLabel (n:ι→ℕ) := Σ c:Top n,(mult n (c:ℕ))×Fin (c.val+1)

theorem labels_dims (n:ι→ℕ) : dimSum (paths (labels n))=Fintype.card (SpinBasis n) := by
  rw [path_dims]
  unfold labels
  rw [List.map_map]
  have h:=List.prod_toFinset (fun i:ι=>n i+1) ((univ:Finset ι).nodup_toList)
  rw [Finset.toList_toFinset] at h
  change (List.map (fun i:ι=>n i+1) univ.toList).prod = Fintype.card (SpinBasis n)
  rw [←h]
  simp [SpinBasis,dim,Fintype.card_pi]

theorem allLabel_card (n:ι→ℕ) : Fintype.card (AllLabel n)=Fintype.card (SpinBasis n) := by
  calc
    _=∑c:Top n,(paths (labels n)).count (c:ℕ)*(c.val+1) := by simp [AllLabel,mult,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
    _=dimSum (paths (labels n)) := weighted_count _ _ (fun a ha=>((paths_iff (labels n) a).mp ha).1)
    _=_ := labels_dims n

#print axioms path_dims
#print axioms weighted_count
#print axioms allLabel_card
end
end LQG.Geometry.HighValenceChannelCount
