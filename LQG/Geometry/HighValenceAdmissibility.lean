import LQG.Geometry.HighValenceFusionPaths
import LQG.SpinFoam.TetraAdmissibility

namespace LQG.Geometry.HighValenceAdmissibility
open LQG.Geometry.HighValenceFusionPaths
open LQG.Geometry.HighValenceHaarRank
open LQG.SpinFoam.Edge (Channel sizeAt admissibleTriple channel_iff)

def largest : List ℕ→ℕ
  | []=>0
  | a::l=>max a (largest l)

theorem largest_le_sum (l:List ℕ) : largest l≤ l.sum := by
  induction l with
  | nil => simp [largest]
  | cons a l ih => simp only [largest,List.sum_cons];omega

theorem largest_constraint (l:List ℕ) (B:ℕ) : 2*largest l≤ B ↔ ∀a∈l,2*a≤ B := by
  induction l with
  | nil => simp [largest]
  | cons a l ih =>
    simp only [largest,List.mem_cons,forall_eq_or_imp,←ih]
    omega

def minLevel (l:List ℕ) : ℕ := max (l.sum%2) (2*largest l-l.sum)

theorem minLevel_le_sum (l:List ℕ) : minLevel l≤ l.sum := by unfold minLevel;have h:=largest_le_sum l;omega

theorem minLevel_parity (l:List ℕ) : minLevel l%2=l.sum%2 := by
  unfold minLevel
  by_cases h:2*largest l≤ l.sum
  · rw [Nat.sub_eq_zero_of_le h,max_eq_left (Nat.zero_le _),Nat.mod_mod]
  · rw [max_eq_right (by omega)]
    omega

def admissibleOutput (l:List ℕ) (c:ℕ) : Prop := c≤ l.sum ∧ c%2=l.sum%2 ∧ 2*largest l≤ l.sum+c

theorem fuse_iff (a b c:ℕ) : c∈fuse a b ↔ admissibleTriple a b c := by unfold fuse;rw [List.mem_ofFn,channel_iff]

theorem paths_iff (l:List ℕ) (c:ℕ) : c∈paths l ↔ admissibleOutput l c := by
  induction l generalizing c with
  | nil => simp [paths,admissibleOutput,largest] <;> omega
  | cons a l ih =>
    constructor
    · intro h
      change c∈(paths l).flatMap (fuse a) at h
      obtain ⟨b,hb,hc⟩:=List.mem_flatMap.mp h
      obtain ⟨hb1,hb2,hb3⟩:=(ih b).mp hb
      obtain ⟨ha,hb',hc',hp⟩:=(fuse_iff a b c).mp hc
      unfold admissibleOutput
      simp only [List.sum_cons,largest]
      omega
    · intro h
      rcases h with ⟨hc,hpar,hpoly⟩
      simp only [List.sum_cons,largest] at hc hpar hpoly
      let d:=max (a-c) (c-a)
      let b:=max (minLevel l) d
      have hdS : d≤ l.sum := by unfold d;omega
      have hdAC : d≤ a+c := by unfold d;omega
      have hminAC : minLevel l≤ a+c := by unfold minLevel;omega
      have hbS : b≤ l.sum := max_le (minLevel_le_sum l) hdS
      have hbAC : b≤ a+c := max_le hminAC hdAC
      have hdpar : d%2=l.sum%2 := by unfold d;by_cases hac:a≤ c <;> omega
      have hbpar : b%2=l.sum%2 := by
        unfold b
        by_cases hh:minLevel l≤ d
        · rw [max_eq_right hh,hdpar]
        · rw [max_eq_left (le_of_not_ge hh),minLevel_parity]
      have hbpoly : 2*largest l≤ l.sum+b := by
        have h1 : minLevel l≤ b := le_max_left _ _
        have h2 : 2*largest l-l.sum≤ minLevel l := le_max_right _ _
        omega
      have hb_mem : b∈paths l := (ih b).mpr ⟨hbS,hbpar,hbpoly⟩
      have hc_mem : c∈fuse a b := by
        apply (fuse_iff a b c).mpr
        have hdb : d≤ b := le_max_right _ _
        unfold d at hdb
        unfold admissibleTriple
        omega
      change c∈(paths l).flatMap (fuse a)
      exact List.mem_flatMap.mpr ⟨b,hb_mem,hc_mem⟩

theorem zero_path_iff (l:List ℕ) : 0∈paths l ↔ l.sum%2=0 ∧ ∀a∈l,2*a≤ l.sum := by
  rw [paths_iff]
  unfold admissibleOutput
  simp only [Nat.zero_le,Nat.zero_mod,zero_add,add_zero,true_and]
  rw [largest_constraint]
  exact ⟨fun h=>⟨h.1.symm,h.2⟩,fun h=>⟨h.1.symm,h.2⟩⟩

variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem valence_nonzero_iff (n:ι→ℕ) : 0<Module.finrank ℂ (fixedSpace n) ↔
    (labels n).sum%2=0 ∧ ∀a∈labels n,2*a≤(labels n).sum := by rw [arbitrary_valence_rank,List.count_pos_iff,zero_path_iff]

#print axioms paths_iff
#print axioms valence_nonzero_iff
end LQG.Geometry.HighValenceAdmissibility
