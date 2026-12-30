import LQG.Phenomenology.HybridMSOriginalInverseRowRepair

/-! Exact physical finite inverse source T₁ and closure of its graph.
This is the actual normalized massive MS inverse congruence in the
edge-energy representation; no bounded inverse is presumed. -/
namespace LQG.Phenomenology.HybridMSOriginalInverseGraphRepair
open HybridMSOriginalEnergyRepair (Geo)
open HybridMSOriginalInverseRowRepair (K a b a_pos b_pos actual_K_row actual_K_boundary actual_K_injective)
open HybridMSOriginalNeutralRepair (Y Y_bounds)
open scoped BigOperators ENNReal Topology
open Filter Set
local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 400000

noncomputable def sourceTerm (D : ℝ) (f : Geo) (n : ℕ) : ℂ :=
  ((Y D n/Real.sqrt (n:ℝ):ℝ):ℂ)*f n
noncomputable def sourceTail (D : ℝ) (N : ℕ) (f : Geo) (k : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (N+1), if k<m then sourceTerm D f m else 0

lemma sourceTail_zero (D : ℝ) (N : ℕ) (f : Geo) (k : ℕ) (hk : N≤k) :
    sourceTail D N f k=0 := by
  unfold sourceTail
  apply Finset.sum_eq_zero
  intro m hm
  have hmn : m≤k := by
    have hm' := Finset.mem_range.mp hm
    omega
  simp [not_lt_of_ge hmn]

/-- Exact threshold-current tail jump for a true finite physical source. -/
theorem sourceTail_jump (D : ℝ) (N : ℕ) (f : Geo) (n : ℕ) (hn : 0<n) :
    sourceTail D N f (n-1)-sourceTail D N f n =
      if n≤N then sourceTerm D f n else 0 := by
  unfold sourceTail
  rw [← Finset.sum_sub_distrib]
  have he : ∀ m ∈ Finset.range (N+1),
      (if n-1<m then sourceTerm D f m else 0)-
       (if n<m then sourceTerm D f m else 0)=
       if m=n then sourceTerm D f m else 0 := by
    intro m hm
    by_cases h : m=n
    · subst m; simp [show n-1<n by omega]
    · by_cases h' : m<n
      · simp [h,show ¬n-1<m by omega,show ¬n<m by omega]
      · have h'' : n<m := by omega
        simp [h,h'',show n-1<m by omega]
  rw [Finset.sum_congr rfl he]
  by_cases h : n≤N
  · rw [if_pos h,Finset.sum_eq_single n (fun i _ hi => by simp [hi])
      (fun hi => False.elim (hi (Finset.mem_range.mpr (by omega)))),if_pos rfl]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro m hm
    have hm' := Finset.mem_range.mp hm
    simp [show m≠n by omega]

/-- Exact edge-energy Riesz representative of Q^(-1/2)Y f for genuine
finite-volume f. Its finite edge support comes from the source tail,
not from an imposed cutoff on Q. -/
noncomputable def T1 (c D : ℝ) (N : ℕ) (f : Geo) : Geo :=
  ⟨fun k => (b c k:ℂ)⁻¹*sourceTail D N f k,memℓp_gen (by
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    apply summable_of_ne_finset_zero (s:=Finset.range N)
    intro k hk
    have hk' : N≤k := Nat.le_of_not_gt (fun h=>hk (Finset.mem_range.mpr h))
    simp [sourceTail_zero D N f k hk'])⟩

lemma T1_apply (c D : ℝ) (N : ℕ) (f : Geo) (k : ℕ) :
    T1 c D N f k=(b c k:ℂ)⁻¹*sourceTail D N f k := rfl

/-- The original inverse K recovers every actual finite physical source
from the genuine inverse-half Riesz representative. -/
theorem actual_K_T1 (c D : ℝ) (hc : 0<c) (hD : 0<D) (N : ℕ) (f : Geo)
    (hf0 : f 0=0) (hf : ∀ n, N<n → f n=0) :
    K c D hc hD (T1 c D N f)=f := by
  apply lp.ext
  funext n
  by_cases hn : n=0
  · subst n; rw [actual_K_boundary,hf0]
  have hn0 := Nat.pos_of_ne_zero hn
  have hb1 : (b c (n-1):ℂ)≠0 := by exact_mod_cast (b_pos c (n-1) hc).ne'
  have hb2 : (b c n:ℂ)≠0 := by exact_mod_cast (b_pos c n hc).ne'
  rw [actual_K_row c D hc hD _ n hn0,T1_apply,T1_apply,
    ← mul_assoc (b c (n-1):ℂ),mul_inv_cancel₀ hb1,one_mul,
    ← mul_assoc (b c n:ℂ),mul_inv_cancel₀ hb2,one_mul,
    sourceTail_jump D N f n hn0]
  by_cases h : n≤N
  · rw [if_pos h,sourceTerm,← mul_assoc,← Complex.ofReal_mul]
    have hY : 0<Y D n :=
      (by positivity : 0<(D/12)*(n:ℝ)^(4/3:ℝ)).trans_le (Y_bounds D n hD hn0).1
    have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hn0)
    have he : a D n*(Y D n/Real.sqrt (n:ℝ))=1 := by
      unfold a; field_simp [hY.ne',hs.ne']
    rw [he,Complex.ofReal_one,one_mul]
  · simp [h,hf n (Nat.lt_of_not_ge h)]

/-- True K row maps finite edge inputs to finite physical inputs, with
only one additional site at the endpoint. -/
theorem K_finite_support (c D : ℝ) (hc : 0<c) (hD : 0<D) (g : Geo) (N : ℕ)
    (hg : ∀ n, N<n → g n=0) :
    ∀ n, N+1<n → K c D hc hD g n=0 := by
  intro n hn
  rw [actual_K_row c D hc hD g n (by omega),hg (n-1) (by omega),hg n (by omega)]
  simp

/-- Closure of the finite-input inverse graph is exactly the graph
of the inverse of the actual bounded injective K. -/
def finiteInverseGraph (c D : ℝ) : Set (Geo×Geo) :=
  {p | p.1 0=0 ∧ ∃ N : ℕ,
    (∀ n, N<n → p.1 n=0) ∧ p.2=T1 c D N p.1}

def inverseGraph (c D : ℝ) (hc : 0<c) (hD : 0<D) : Set (Geo×Geo) :=
  {p | K c D hc hD p.2=p.1}

theorem actual_inverse_graph_closure (c D : ℝ) (hc : 0<c) (hD : 0<D) :
    closure (finiteInverseGraph c D)=inverseGraph c D hc hD := by
  apply Subset.antisymm
  · apply closure_minimal
    · rintro p ⟨hp0,N,hp,hT⟩
      change K c D hc hD p.2=p.1
      rw [hT,actual_K_T1 c D hc hD N p.1 hp0 hp]
    · exact isClosed_eq ((K c D hc hD).continuous.comp continuous_snd) continuous_fst
  · intro p hp
    have hp' : K c D hc hD p.2=p.1 := hp
    let v : Finset ℕ→Geo := fun s => ∑ n ∈ s,lp.single (E:=fun _ : ℕ=>ℂ) 2 n (p.2 n)
    have hv : Tendsto v atTop (𝓝 p.2) := lp.hasSum_single (p := (2:ℝ≥0∞)) (by norm_num) p.2
    let P : Finset ℕ→Geo×Geo := fun s => (K c D hc hD (v s),v s)
    have hlim : Tendsto P atTop (𝓝 p) := by
      have h := ((K c D hc hD).continuous.continuousAt.tendsto.comp hv).prodMk_nhds hv
      rw [hp'] at h
      simpa only [P,Prod.mk.eta,Function.comp_def] using h
    apply isClosed_closure.mem_of_tendsto hlim
    filter_upwards with s
    apply subset_closure
    obtain ⟨N,hN⟩ := s.bddAbove
    have hfin : ∀ n, N<n → v s n=0 := by
      intro n hn
      dsimp [v]
      have he : ∀ t : Finset ℕ,
          (∑ k ∈ t,lp.single (E:=fun _ : ℕ=>ℂ) 2 k (p.2 k)) n =
            ∑ k ∈ t,lp.single (E:=fun _ : ℕ=>ℂ) 2 k (p.2 k) n := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => simp only [Finset.sum_insert ha,FunLike.coe_add,Pi.add_apply,ih]
      rw [he]
      apply Finset.sum_eq_zero
      intro k hk
      have hle : k≤N := hN hk
      exact lp.single_apply_ne _ _ _ (by omega)
    have hb := actual_K_boundary c D hc hD (v s)
    have hs := K_finite_support c D hc hD (v s) N hfin
    refine ⟨hb,N+1,hs,?_⟩
    apply actual_K_injective c D hc hD
    exact (actual_K_T1 c D hc hD (N+1) (K c D hc hD (v s)) hb hs).symm

#print axioms sourceTail_jump
#print axioms actual_K_T1
#print axioms K_finite_support
#print axioms actual_inverse_graph_closure
end LQG.Phenomenology.HybridMSOriginalInverseGraphRepair
