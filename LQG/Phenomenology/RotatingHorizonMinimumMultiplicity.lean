import LQG.Phenomenology.RotatingHorizonSharpArea
import LQG.Phenomenology.RotatingHorizonSingleReturn

/-! # Threshold tomography of the marked horizon sector
Precisely at the least allowed area there is one, not 2J+1, invariant state:
a single equal-colour return into the vacuum. Beneath threshold there are
none, and at any higher cut there is at least one. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Finset
noncomputable section

private theorem zero_vacuum(k:ℕ){u:ℝ}(hu:0<u):micro k u hu 0 0=1:=by
  rw [micro,if_pos le_rfl,if_pos rfl];apply (add_eq_left).mpr;apply sum_eq_zero;intro i hi;apply sum_eq_zero;intro j hj
  rw [dif_neg (not_le.mpr (cArea_pos hu i))]

theorem exact_threshold {u:ℝ}(hu:0<u){k c:ℕ}(hc:c≤k):micro k u hu (colorArea u c) c=1:=by
  cases c with
  | zero=>simpa [colorArea] using zero_vacuum k hu
  | succ c=>
    have ha:=cArea_pos hu c
    rw [micro,if_pos ha.le,if_neg (by omega : c+1≠0),zero_add]
    let f(i j:ℕ):ℕ:=if colorArea u (i+1)≤colorArea u (c+1) then micro k u hu (colorArea u (c+1)-colorArea u (i+1)) (output (i+1) (c+1) j) else 0
    change ∑i∈range k,∑j∈range (width k (i+1) (c+1)+1),f i j=1
    have F(i j:ℕ):f i j=if i=c ∧ j=0 then 1 else 0:=by
      by_cases h:i=c ∧ j=0
      · rcases h with ⟨rfl,rfl⟩;simp [f,output,low,zero_vacuum _ hu]
      · rw [if_neg h];unfold f;split_ifs with hA
        · have hp:0<output (i+1) (c+1) j:=by by_contra! hn;apply h;unfold output low at hn;omega
          apply sector_empty_below hu (sub_nonneg.mpr hA)
          have H:colorArea u (c+1)<colorArea u (i+1)+colorArea u (output (i+1) (c+1) j):=
            (area_mono (edge_charge (i+1) (c+1) j) hu).trans_lt (area_strict_subadd (by omega) hp hu)
          linarith only [H]
        · rfl
    simp_rw [F]
    rw [sum_eq_single_of_mem c (mem_range.mpr (by omega))]
    · simp
    · intro b hb hb';simp [hb']

theorem sector_nonempty_iff {u A:ℝ}(hu:0<u)(hA:0≤A){k c:ℕ}(hc:c≤k):
    0<micro k u hu A c ↔ colorArea u c≤A:=by
  constructor
  · intro h;by_contra! hl;rw [sector_empty_below hu hA hl] at h;omega
  · intro h;have H:=(micro_vac_pos k hu (sub_nonneg.mpr h)).trans (insert_return hc hu h)
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) H)

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.exact_threshold
#print axioms LQG.Phenomenology.Horizon.AllSpin.sector_nonempty_iff
