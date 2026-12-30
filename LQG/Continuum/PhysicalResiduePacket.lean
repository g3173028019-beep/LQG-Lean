import LQG.Continuum.OccupationResidues
/-! Exact matching of the signed/unsigned all-occupation sums for actual
Casimir levels k=2,…,3N+5 to the sequence whose zero was enclosed. -/
noncomputable section
open scoped Topology BigOperators
open Filter
namespace LQG.Continuum.CenterResidue
open HanFace Transfer

theorem band_switch {t:ℝ} (ht:t∈band) :
    0<t^3/4 ∧ (9:ℝ)^3<(4:ℝ)^8*(t^3/4)^5 := by
  have h : lowerT≤t := ht.1
  have ht0 : 0<t := by unfold lowerT at h;linarith
  refine ⟨by positivity,?_⟩
  have hc := pow_le_pow_left₀ (by norm_num [lowerT] : 0≤lowerT) h 3
  have hs := pow_le_pow_left₀ (by norm_num [lowerT] : 0≤lowerT^3/4)
    (div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ)≤4)) 5
  norm_num [lowerT] at hs
  norm_num
  linarith

theorem rel_physical {t:ℝ} (ht:0<t) (k:ℕ) (hk:2≤k) :
    rel t k = ((t^3/4)*((k:ℝ)+1)^2)/t^(cas k) := by
  have he : 3≤cas k := by unfold cas;nlinarith
  have hp : t^(cas k - 3)*t^3=t^(cas k) := by rw [←pow_add,Nat.sub_add_cancel he]
  unfold rel
  rw [←hp]
  field_simp [ht.ne']

theorem rel_lt_one {t:ℝ} (ht:t∈band) (k:ℕ) (hk:2≤k) : 0≤rel t k ∧ rel t k<1 := by
  have h := band_switch ht
  have htl : lowerT≤t := ht.1
  have ht0 : 0<t := by unfold lowerT at htl;linarith
  let l := t^3/4
  have hg := (Fugacity.positive_uniform_gap h.1 h.2).2 k hk
  have hd := (Fugacity.positive_uniform_gap h.1 h.2).1
  have hq := (geometric_ratio_lt_one h.1 k (by omega)).2 (by linarith)
  have hi : (rel t k)^3 <1 := by
    rw [rel_physical ht0 k hk,div_pow]
    rw [show 4*(t^3/4)=t^3 by ring,←pow_mul] at hq
    simpa only [←pow_mul,Nat.mul_comm] using hq
  refine ⟨rel_nonneg ht0.le _,?_⟩
  by_contra! he
  linarith [one_le_pow₀ he (n:=3)]

def phys (D:ℕ) (t:ℝ) (f:Triple) := expect (fun i:Fin D=>cas (i.val+2)) (fun i=>rel t (i.val+2)) f

private theorem label_residue (D:ℕ) :
    residue (cas (D+2)) = if D%3=0 then 1 else 0 := by
  have hd : D%3<3 := Nat.mod_lt _ (by decide)
  have hh := charge_classes (D/3)
  have hh' := charge_classes (D/3+1)
  interval_cases h:D%3
  · have hD : D+2=3*(D/3)+2 := by omega
    rw [if_pos rfl];apply Fin.ext
    change 2*cas (D+2)%3=1
    rw [hD,Nat.mul_mod,hh.2.2] <;> decide
  · have hD : D+2=3*(D/3+1) := by omega
    simp only [h,one_ne_zero,if_false]
    apply Fin.ext;change 2*cas (D+2)%3=0
    rw [hD,Nat.mul_mod,hh'.1] <;> decide
  · have hD : D+2=3*(D/3+1)+1 := by omega
    simp only [h,show (2:ℕ)≠0 by decide,if_false]
    apply Fin.ext;change 2*cas (D+2)%3=0
    rw [hD,Nat.mul_mod,hh'.2.1] <;> decide

theorem phys_step (D:ℕ) {t:ℝ} (ht:t∈band) (f:Triple) :
    phys (D+1) t f = if D%3=0 then step (rel t (D+2)) (phys D t f) else phys D t f := by
  have hq : ∀i:Fin (D+1), 0≤rel t (i.val+2) ∧ rel t (i.val+2)<1 := fun i=>rel_lt_one ht _ (by omega)
  have he := label_residue D
  by_cases h : D%3=0
  · rw [if_pos h];rw [if_pos h] at he
    funext r;exact expect_active _ _ hq he f r
  · rw [if_neg h];rw [if_neg h] at he
    funext r;exact expect_neutral _ _ hq he f r

theorem physical_packet (N:ℕ) {t:ℝ} (ht:t∈band) (b:Bool) :
    phys (3*N+4) t (probe b t)=packet b t N := by
  induction N with
  | zero =>
    have he : phys 0 t (probe b t)=probe b t := funext (fun r=>expect_empty _ _ _ _)
    change phys (3+1) t (probe b t)=_
    rw [phys_step 3 ht,phys_step 2 ht,phys_step 1 ht,phys_step 0 ht,he]
    norm_num [packet]
  | succ n ih =>
    rw [show 3*(n+1)+4=((3*n+4)+1+1)+1 by omega,
      phys_step _ ht,phys_step _ ht,phys_step _ ht,ih]
    simp [packet,Nat.add_mod,Nat.mul_mod]

theorem physical_high_modes_limit {t:ℝ} (ht:t∈band) (b:Bool) (r:Fin 3) :
    Tendsto (fun N:ℕ=>phys (3*N+4) t (probe b t) r) atTop (𝓝 (allMean b t r)) := by
  simpa only [physical_packet _ ht] using converge_modes b ht r
#print axioms physical_packet
#print axioms physical_high_modes_limit
end LQG.Continuum.CenterResidue
