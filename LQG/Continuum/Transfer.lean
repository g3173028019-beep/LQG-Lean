import LQG.Continuum.HanFace
import Mathlib.Data.Fintype.Pi

/-! Exact finite-stack occupation transfer for Han's cap; useful before taking
any condensation limit. Conditions on finitely many occupied modes translate
the ensemble by a fixed occupation packet. Removing the packet includes the
vacuum residue, as required even though the original face omits its vacuum. -/
noncomputable section
open scoped BigOperators
namespace LQG.Continuum.Transfer
open HanFace

abbrev Raw (D : ℕ) := Fin D → ℕ
def cost {D : ℕ} (n : Raw D) : ℕ := ∑ i, n i * cas (i.val+1)
def wt {D : ℕ} (l : ℝ) (n : Raw D) : ℝ :=
  ∏ i, (l*((i.val:ℝ)+2)^2)^(n i)
def boxes (D A : ℕ) : Finset (Raw D) :=
  (Fintype.piFinset (fun _ : Fin D => Finset.range (A+1))).filter (fun n => cost n ≤ A)

theorem component_le_cost {D : ℕ} (n : Raw D) (i : Fin D) : n i ≤ cost n := by
  have hw : 1 ≤ cas (i.val+1) := by unfold cas; exact Nat.mul_pos (by omega) (by omega)
  calc n i ≤ n i * cas (i.val+1) := by simpa using Nat.mul_le_mul_left (n i) hw
       _ ≤ cost n := Finset.single_le_sum (f := fun i : Fin D => n i * cas (i.val+1))
         (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem mem_boxes {D A : ℕ} {n : Raw D} : n ∈ boxes D A ↔ cost n ≤ A := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h; apply Finset.mem_filter.mpr; refine ⟨?_,h⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_range.mpr (by have := component_le_cost n i; omega)

theorem cost_add {D : ℕ} (a b : Raw D) : cost (a+b) = cost a + cost b := by
  simp [cost, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem wt_add {D : ℕ} (l : ℝ) (a b : Raw D) : wt l (a+b) = wt l a * wt l b := by
  simp [wt, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
private theorem restore {D : ℕ} {n d : Raw D} (h : ∀ i, d i ≤ n i) : d+(n-d) = n := by
  funext i; simp only [Pi.add_apply,Pi.sub_apply]; exact Nat.add_sub_of_le (h i)
private theorem rm_add {D : ℕ} (d n : Raw D) : (d+n)-d=n := by
  funext i; simp only [Pi.add_apply,Pi.sub_apply]; omega

def rawEvent {D : ℕ} (l : ℝ) (A : ℕ) (d : Raw D) : ℝ :=
  ∑ n ∈ (boxes D A).filter (fun n => ∀ i, d i ≤ n i), wt l n

/-- Exact shift in cost and weight under deletion of a compulsory packet. -/
theorem event_translate {D : ℕ} (l : ℝ) (A : ℕ) (d : Raw D) (ha : cost d ≤ A) :
    rawEvent l A d = wt l d * ∑ n ∈ boxes D (A-cost d), wt l n := by
  unfold rawEvent
  rw [Finset.mul_sum]
  apply Finset.sum_bij' (fun n _ => n-d) (fun t _ => d+t)
  · intro n hn; obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hn
    apply mem_boxes.mpr
    have h1 := mem_boxes.mp hb
    have h2 := congrArg cost (restore hd)
    rw [cost_add] at h2
    omega
  · intro t ht; apply Finset.mem_filter.mpr
    refine ⟨mem_boxes.mpr ?_, ?_⟩
    · rw [cost_add]
      have hc := mem_boxes.mp ht
      omega
    · intro i; simp [Pi.add_apply]
  · intro n hn; exact restore (Finset.mem_filter.mp hn).2
  · intro t _; exact rm_add d t
  · intro n hn
    rw [← wt_add, restore (Finset.mem_filter.mp hn).2]

def natView {A : ℕ} (n : Occupation A) : Raw A := fun i => (n i).val
def event {A : ℕ} (l : ℝ) (d : Raw A) : ℝ :=
  ∑ n ∈ (states A).filter (fun n => ∀ i, d i ≤ (n i).val), weight l n

/-- Link to the precise capped, nonempty face configurations, rather than an
unrelated ideal gas. Positive cost makes the omitted vacuum irrelevant here. -/
theorem actual_event {A : ℕ} (l : ℝ) (d : Raw A) (hd : 0<cost d) :
    event l d = rawEvent l A d := by
  unfold event rawEvent
  apply Finset.sum_bij (fun n _ => natView n)
  · intro n hn
    obtain ⟨hs,hlo⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨mem_boxes.mpr ((Finset.mem_filter.mp hs).2.2),hlo⟩
  · intro n _ n' _ h
    funext i; apply Fin.ext; exact congrFun h i
  · intro n hn
    obtain ⟨hb,hlo⟩ := Finset.mem_filter.mp hn
    have hc := mem_boxes.mp hb
    let v : Occupation A := fun i => ⟨n i,by have := component_le_cost n i; omega⟩
    have he : energy v = cost n := rfl
    have hlow : cost d ≤ cost n := Finset.sum_le_sum
      (fun i _ => Nat.mul_le_mul_right (cas (i.val+1)) (hlo i))
    refine ⟨v,Finset.mem_filter.mpr ⟨?_,hlo⟩,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ ⟨hd.trans_le hlow,hc⟩⟩
  · intro _ _; rfl

/-- Equal-cost insertions have the same exact residual partition function.
No independence of different spin occupations, thermodynamic limit or saddle is assumed. -/
theorem balanced_transfer {A : ℕ} (l : ℝ) (s t : Raw A)
    (hpos : 0<cost s) (hle : cost s ≤ A) (heq : cost s = cost t) :
    wt l t * event l s = wt l s * event l t := by
  rw [actual_event _ _ hpos,actual_event _ _ (heq ▸ hpos),
      event_translate l A s hle,event_translate l A t (heq ▸ hle),heq]
  ring

#print axioms event_translate
#print axioms actual_event
#print axioms balanced_transfer
end LQG.Continuum.Transfer
