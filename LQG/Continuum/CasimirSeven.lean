import LQG.Continuum.HanFace
import LQG.Continuum.ClassFixed

/-! Exact interface of Han's raw cap m=2 with the finite central Haar gluing.
A scalar multiple cannot turn it into a subdivision fixed point. This is a finite,
zero-boost countercheck, not a claim about the paper's large-m block-spin limit. -/
noncomputable section
open Real Polynomial
open scoped BigOperators
namespace LQG.Continuum.CasimirSeven
open HanFace Weyl

def lone (j : Fin 8) : Occupation 7 := fun i => if i=0 then j else 0

private theorem energy_lone (j : Fin 8) : energy (lone j) = j.val * 3 := by
  unfold energy
  rw [Finset.sum_eq_single 0]
  · simp [lone,cas]
  · intro i _ hi; simp [lone,hi]
  · simp

/-- No high-spin mode is dropped by hand: even one k≥2 would cost at least 8. -/
theorem actual_states : states 7 = {lone 1, lone 2} := by
  classical
  ext n
  constructor
  · intro hn
    have hp := (Finset.mem_filter.mp hn).2
    have hz (i : Fin 7) (hi : i ≠ 0) : n i = 0 := by
      have hval : 1 ≤ i.val := by
        by_contra h
        apply hi
        apply Fin.ext
        simpa using (show i.val = 0 by omega)
      have hcas : 8 ≤ cas (i.val+1) := by unfold cas; nlinarith
      have hs : (n i).val * cas (i.val+1) ≤ energy n :=
        Finset.single_le_sum (f := fun j : Fin 7 => (n j).val*cas (j.val+1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      apply Fin.ext
      change (n i).val = 0
      by_contra h
      have hnat : 1 ≤ (n i).val := by omega
      have h8 := Nat.mul_le_mul hnat hcas
      omega
    have heq : n = lone (n 0) := by
      funext i
      by_cases hi : i=0
      · simp [lone,hi]
      · simp [lone,hi,hz i hi]
    have he : energy n = (n 0).val * 3 := by
      calc energy n = energy (lone (n 0)) := congrArg energy heq
           _ = _ := energy_lone _
    have he' : (n 0).val=1 ∨ (n 0).val=2 := by omega
    rcases he' with h|h
    · have h1 : n 0=1 := Fin.ext h
      simp [heq.trans (congrArg lone h1)]
    · have h2 : n 0=2 := Fin.ext h
      simp [heq.trans (congrArg lone h2)]
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl <;> simp [states,energy_lone]

private theorem stack_lone (l : ℝ) (j : Fin 8) :
    stack l (lone j) = (strand l 1)^j.val := by
  unfold stack
  rw [Finset.prod_eq_single 0]
  · simp [lone]
  · intro i _ hi; simp [lone,hi]
  · simp

theorem actual_face (l : ℝ) : face l 7 = strand l 1 + (strand l 1)^2 := by
  have hne : lone 1 ≠ lone 2 := by
    intro h
    have h' := congrFun h 0
    norm_num [lone] at h'
  simp [face, actual_states, hne, stack_lone]

def coeff (l : ℝ) (k : ℕ) : ℝ := if k=1 then 2*l else 4*l^2

/-- Finite character decomposition: χ_1² = χ_0 + χ_2 in twice-spin notation. -/
theorem face_packet (l a : ℝ) : (face l 7).eval (Real.cos a) = packet 3 (coeff l) a := by
  rw [actual_face]
  norm_num [strand,packet,coeff,char,Finset.sum_range_succ, Chebyshev.U_one,
    Chebyshev.U_two, Chebyshev.U_zero]
  ring

theorem positive_balanced_cap7 {l : ℝ} (hl : 0 < l) :
    (face l 7).eval (-1) = 0 ↔ l=1/4 := by
  rw [actual_face]
  norm_num [strand,Chebyshev.U_one]
  constructor
  · intro h
    have hz : l*(4*l-1)=0 := by nlinarith
    exact (by rcases mul_eq_zero.mp hz with hh|hh <;> linarith)
  · rintro rfl; norm_num

/-- Even and odd sector equality (λ=1/4 here) is not a central RG fixed point:
even rescaling the complete face weight cannot satisfy both k=0 and k=2
projector normalizations. -/
theorem no_scalar_fixed {l r : ℝ} (hl : 0<l) (hr : r≠0) :
    ¬ ∀ a, classGlue 3 (fun i => r*coeff l i) (fun i => r*coeff l i) a =
      packet 3 (fun i => r*coeff l i) a := by
  intro h
  have hc := (central_fixed_point_iff 3 (fun i => r*coeff l i)).mp h
  have h0 := hc 0 (by decide)
  have h2 := hc 2 (by decide)
  have hw : r*(4*l^2) ≠ 0 := mul_ne_zero hr (by positivity)
  norm_num [coeff,hw] at h0 h2
  linarith

#print axioms actual_states
#print axioms face_packet
#print axioms positive_balanced_cap7
#print axioms no_scalar_fixed
end LQG.Continuum.CasimirSeven
