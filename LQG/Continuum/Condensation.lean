import LQG.Continuum.CutoffSpare
/-! Zero-boost global condensation and the leading bare Wilson curvature for
the quadratic Casimir cutoff in arXiv:2612.40411v1 §§II–IV. All spins and
their finite occupations are summed first. No saddle-point ansatz. -/
noncomputable section
open scoped BigOperators Topology
open Filter
open LQG.Continuum.HanFace
namespace LQG.Continuum.Transfer

def halfOcc {A:ℕ} (hA:0<A) (n:Occupation A) : ℝ := (n ⟨0,hA⟩).val

theorem energy_split {A:ℕ} (hA:0<A) (n:Occupation A) :
    (energy n:ℝ)=3*halfOcc hA n+highBudget n := by
  let z : Fin A := ⟨0,hA⟩
  have hd : (∑ i : Fin A,if i=z then 3*halfOcc hA n else 0)=3*halfOcc hA n := by simp
  rw [← hd]
  unfold energy highBudget
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i=z
  · subst i; simp [z,halfOcc,cas];ring
  · have hp : 1 ≤ i.val := by
      by_contra! ht;apply hi;apply Fin.ext;dsimp [z];omega
    simp [hi,hp,mul_comm]

private theorem total_deficit {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) :
    (A:ℝ)-mean l A (fun n => (energy n:ℝ)) =
      mean l A (fun n => ((A-energy n:ℕ):ℝ)) := by
  have he : mean l A (fun n => ((A-energy n:ℕ):ℝ)+(energy n:ℝ)) = A := by
    refine (le_antisymm (mean_mono_on hA hl (f:=fun n => ((A-energy n:ℕ):ℝ)+(energy n:ℝ))
        (g:=fun _ => (A:ℝ)) ?_) (mean_mono_on hA hl ?_)).trans (mean_const hA hl _)
    all_goals intro n hn; rw [Nat.cast_sub ((Finset.mem_filter.mp hn).2.2)]; linarith
  rw [mean_add] at he
  linarith

def depletion (l:ℝ) := spareBound l + excitationBound l
/-- A cutoff-independent O(1) bound on the loss of spin-half Casimir budget
after summing the whole tower. This is stronger than identifying the maximizer. -/
theorem half_condensate {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) (hs:(9:ℝ)^3<(4:ℝ)^8*l^5) :
    0≤(A:ℝ)-3*mean l A (halfOcc (by omega)) ∧
      (A:ℝ)-3*mean l A (halfOcc (by omega))≤depletion l := by
  have hz : 1<4*l := by have := Fugacity.third_le_of_switch hl hs.le;linarith
  have h0 := total_deficit hA hl
  have hE : mean l A (fun n => (energy n:ℝ)) =
      3*mean l A (halfOcc (by omega))+mean l A highBudget := by
    simp_rw [energy_split (by omega : 0<A)]
    rw [mean_add,mean_scale]
  have hsp := expected_spare hA hl hz
  have hhi := expected_high_budget hA hl hs
  have hnsp : 0≤mean l A (fun n => ((A-energy n:ℕ):ℝ)) := by
    unfold mean moment
    apply div_nonneg _ (positive_partition hl hA).le
    exact Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) (positive_weight hl n).le
  have hnhi : 0≤mean l A highBudget := by
    unfold mean moment;apply div_nonneg _ (positive_partition hl hA).le
    apply Finset.sum_nonneg;intro n _
    apply mul_nonneg _ (positive_weight hl n).le
    apply Finset.sum_nonneg;intro i _
    split_ifs <;> positivity
  unfold depletion
  constructor <;> linarith

def bareW (l:ℝ) (A:ℕ) := -4*deriv (deriv fun θ:ℝ => (face l A).eval (Real.cos (θ/2))) 0 /
  (face l A).eval 1

/-- Physical Hessian, not an assumed effective coupling. This leading bound
only requires 4λ>1 and does not require that spin-half be the maximizer. -/
theorem wilson_band {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) (hz:1<4*l) :
    0≤(A:ℝ)-3*bareW l A ∧ (A:ℝ)-3*bareW l A≤spareBound l := by
  have h := (angle_wilson hl hA).1
  have hr : mean l A reducedE=(1/3)*mean l A (fun n => (energy n:ℝ)) := by
    convert mean_scale l (1/3) (fun n => (energy n:ℝ)) using 2
    funext n; unfold reducedE;ring
  change bareW l A=mean l A reducedE at h
  have h3 : (A:ℝ)-3*bareW l A=mean l A (fun n => ((A-energy n:ℕ):ℝ)) := by
    rw [h,hr,←total_deficit hA hl];ring
  rw [h3]
  refine ⟨?_,expected_spare hA hl hz⟩
  unfold mean moment
  apply div_nonneg _ (positive_partition hl hA).le
  exact Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) (positive_weight hl n).le

private theorem squeeze_band (f:ℕ→ℝ) (C:ℝ)
    (h:∀ m:ℕ,1≤m → 0≤(3*m+1:ℝ)-3*f m ∧ (3*m+1:ℝ)-3*f m≤C) :
    Tendsto (fun m:ℕ => f m / (m:ℝ)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m:ℕ => 1/(m:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hl : Tendsto (fun m:ℕ => 1+((1-C)/3)*(1/(m:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (h0.const_mul ((1-C)/3))
  have hu : Tendsto (fun m:ℕ => 1+(1/3:ℝ)*(1/(m:ℝ))) atTop (𝓝 1) := by
    simpa [one_div] using (tendsto_const_nhds (x:=(1:ℝ))).add (h0.const_mul ((3:ℝ)⁻¹))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  all_goals
    filter_upwards [eventually_ge_atTop 1] with m hm
    have H := h m hm
    have hm' : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
    field_simp [hm'.ne'] <;> nlinarith [H.1,H.2]

theorem half_fraction_tendsto {l:ℝ} (hl:0<l) (hs:(9:ℝ)^3<(4:ℝ)^8*l^5) :
    Tendsto (fun m:ℕ => mean l (3*m+1) (halfOcc (by omega)) / (m:ℝ)) atTop (𝓝 1) := by
  apply squeeze_band _ (depletion l)
  intro m hm
  simpa using half_condensate (A:=3*m+1) (by omega) hl hs

theorem bare_curvature_tendsto {l:ℝ} (hl:0<l) (hz:1<4*l) :
    Tendsto (fun m:ℕ => bareW l (3*m+1)/(m:ℝ)) atTop (𝓝 1) := by
  apply squeeze_band _ (spareBound l)
  intro m hm
  simpa using wilson_band (A:=3*m+1) (by omega) hl hz

#print axioms half_condensate
#print axioms half_fraction_tendsto
#print axioms bare_curvature_tendsto
end LQG.Continuum.Transfer
