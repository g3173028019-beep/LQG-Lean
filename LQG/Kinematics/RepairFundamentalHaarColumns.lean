import LQG.Kinematics.SpinFourier

/-! The actual fundamental holonomy multiplication on the finite-graph Haar
Hilbert space. Selection follows from the previously proved homogeneous
Peter–Weyl packets and their actual Schur integrals, using the conjugate
fundamental entry for the lower-spin exclusion. No CG selection hypothesis,
formal matrix model, or truncation is imposed. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.PW
open MeasureTheory
open scoped InnerProductSpace

private theorem mul_entry_degree (p : Coord) (n : ℕ) {f : FunSpace}
    (hf : f ∈ degree n) : entry p * f ∈ degree (n+1) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d,rfl⟩ := h
    have eq : entry p * symMon d = mon (p ::ₘ d.val) := by simp [symMon,mon]
    rw [eq]
    apply raw_mem
    simp [d.2,Nat.add_comm]
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact (degree _).add_mem hf hg
  | smul c f _ hf =>
    rw [mul_smul_comm]
    exact (degree _).smul_mem _ hf

private theorem tag_parity : ∀ n (q : Packet n), (tag n q).twiceJ % 2 = n%2
  | 0,_ => rfl
  | 1,_ => rfl
  | n+2,.inl _ => rfl
  | n+2,.inr q => by
    change (tag n q).twiceJ % 2 = (n+2)%2
    rw [tag_parity n q]
    omega

private theorem integ (f g : FunSpace) :
    Integrable (fun u : SU2 => f u * star (g u)) H :=
  (f.continuous.mul g.continuous.star).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Actual Haar pairing in linear-first order. -/
def haarPair (f g : FunSpace) : ℂ := ∫ u, f u * star (g u) ∂H

private def haarPairMap (g : FunSpace) : FunSpace →ₗ[ℂ] ℂ where
  toFun f := haarPair f g
  map_add' f k := by
    unfold haarPair
    simp only [ContinuousMap.add_apply,add_mul]
    exact integral_add (integ f g) (integ k g)
  map_smul' z f := by
    unfold haarPair
    simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc]
    exact integral_const_mul z _

private theorem pair_degree_zero (m : ℕ) (f : FunSpace) (hf : f ∈ degree m)
    (t : Label) (h : m < t.twiceJ ∨ t.twiceJ % 2 ≠ m%2) :
    haarPair f (coefficientC t) = 0 := by
  let F := haarPairMap (coefficientC t)
  have hle : degree m ≤ F.ker := by
    rw [← exact_packet]
    apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    change haarPair (coefficientC (tag m q)) (coefficientC t) = 0
    have ht : tag m q ≠ t := by
      intro r
      have he := congrArg Label.twiceJ r
      rcases h with h | h
      · exact (not_lt_of_ge (he ▸ tag_le m q)) h
      · exact h (he ▸ tag_parity m q)
    unfold haarPair
    rw [show (fun u : SU2 => coefficientC (tag m q) u * star (coefficientC t u)) =
      (fun u : SU2 => coefficient (tag m q) u * star (coefficient t u)) from rfl,
      schur_label,if_neg ht]
  exact hle hf

private theorem pair_swap (f g : FunSpace) : haarPair f g = star (haarPair g f) := by
  unfold haarPair
  change (∫ u : SU2, f u * star (g u) ∂H) = (starRingEnd ℂ) (∫ u : SU2, g u * star (f u) ∂H)
  rw [← integral_conj]
  congr 1
  funext u
  simp [mul_comm]

private theorem star_entry_degree (p : Coord) (s : Label) :
    star (entry p) * coefficientC s ∈ degree (s.twiceJ+1) := by
  rw [star_entry,smul_mul_assoc]
  exact (degree _).smul_mem _ (mul_entry_degree _ _ (spin_mem _ _ _))

theorem fundamental_edge_selection (p : Coord) (s t : Label)
    (h : ¬ (t.twiceJ = s.twiceJ+1 ∨ s.twiceJ = t.twiceJ+1)) :
    haarPair (entry p * coefficientC s) (coefficientC t) = 0 := by
  by_cases hi : s.twiceJ+1 < t.twiceJ
  · exact pair_degree_zero _ _ (mul_entry_degree _ _ (spin_mem _ _ _)) _ (Or.inl hi)
  by_cases lo : t.twiceJ+1 < s.twiceJ
  · have hz := pair_degree_zero _ _ (star_entry_degree p t) s (Or.inl lo)
    calc
      haarPair (entry p * coefficientC s) (coefficientC t)
          = haarPair (coefficientC s) (star (entry p) * coefficientC t) := by
        unfold haarPair
        congr 1
        funext u
        simp [mul_comm,mul_left_comm,mul_assoc]
      _ = star (haarPair (star (entry p) * coefficientC t) (coefficientC s)) := pair_swap _ _
      _ = 0 := by rw [hz,star_zero]
  have he : t.twiceJ = s.twiceJ := by omega
  apply pair_degree_zero _ _ (mul_entry_degree _ _ (spin_mem _ _ _))
  right
  omega

variable (E : Type*) [Fintype E]
attribute [local instance] Classical.decEq

/-- True normalized column obtained by multiplying the genuine continuous
matrix coefficient, then taking its Haar L² class. -/
def holonomyColumn (e : E) (p : Coord) (s : E → Label) : Space E :=
  scale E s • embed (edgeEntry E e p.1 p.2 * graphCoefficient E s)

def holonomyAdjColumn (e : E) (p : Coord) (s : E → Label) : Space E :=
  scale E s • embed (star (edgeEntry E e p.1 p.2) * graphCoefficient E s)

/-- Actual fundamental matrix column and its complex-conjugate multiplier
have the complete entrywise Hilbert adjoint identity. -/
theorem holonomyColumn_adjoint (e : E) (p : Coord) (s t : E → Label) :
    inner ℂ (holonomyColumn E e p s) (basis E t) =
      inner ℂ (basis E s) (holonomyAdjColumn E e p t) := by
  rw [basis_apply,basis_apply]
  simp only [holonomyColumn,holonomyAdjColumn,state,inner_smul_left,inner_smul_right]
  congr 2
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E)
      (edgeEntry E e p.1 p.2 * graphCoefficient E s),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E) (graphCoefficient E t),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E) (graphCoefficient E s),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E)
      (star (edgeEntry E e p.1 p.2) * graphCoefficient E t)] with u h1 h2 h3 h4
  rw [h1,h2,h3,h4,RCLike.inner_apply,RCLike.inner_apply]
  simp [mul_comm,mul_left_comm,mul_assoc]

private theorem graphSpan_embed_core (f : C(E → SU2,ℂ))
    (hf : f ∈ graphSpan E) : embed f ∈ Submodule.span ℂ (Set.range (basis E)) := by
  let K := Submodule.span ℂ (Set.range (basis E))
  have hl : graphSpan E ≤ K.comap (embed (E := E)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    change embed (graphCoefficient E s) ∈ K
    have hm : basis E s ∈ K := Submodule.subset_span ⟨s,rfl⟩
    have hc := K.smul_mem (scale E s)⁻¹ hm
    simpa [state,smul_smul,scale_ne E s] using hc
  exact hl hf

theorem holonomyColumn_core (e : E) (p : Coord) (s : E → Label) :
    holonomyColumn E e p s ∈ Submodule.span ℂ (Set.range (basis E)) := by
  apply Submodule.smul_mem
  apply graphSpan_embed_core
  exact (graphAlgebra E).mul_mem (graph_edge_in_span E _ _ _)
    (Submodule.subset_span ⟨s,rfl⟩)

theorem holonomyAdjColumn_core (e : E) (p : Coord) (s : E → Label) :
    holonomyAdjColumn E e p s ∈ Submodule.span ℂ (Set.range (basis E)) := by
  apply Submodule.smul_mem
  apply graphSpan_embed_core
  exact (graphAlgebra E).mul_mem ((graphAlgebra E).star_mem' (graph_edge_in_span E _ _ _))
    (Submodule.subset_span ⟨s,rfl⟩)

/-- Product Haar integral factors on every genuine edge; selection is the
exact spin-half action on the acted edge and exact identity elsewhere. -/
theorem holonomyColumn_selection (e : E) (p : Coord) (s t : E → Label)
    (h : (∃ k : E, k ≠ e ∧ s k ≠ t k) ∨
      ¬ ((t e).twiceJ = (s e).twiceJ+1 ∨ (s e).twiceJ = (t e).twiceJ+1)) :
    inner ℂ (basis E t) (holonomyColumn E e p s) = 0 := by
  rw [basis_apply]
  simp only [holonomyColumn,state,inner_smul_left,inner_smul_right]
  suffices hh : inner ℂ (embed (graphCoefficient E t))
      (embed (edgeEntry E e p.1 p.2 * graphCoefficient E s)) = 0 by simp [hh]
  let f (k : E) (u : SU2) : ℂ :=
    (if k=e then entry p u else 1) * coefficient (s k) u * star (coefficient (t k) u)
  rw [L2.inner_def]
  calc
    _ = ∫ a, ∏ k, f k (a k) ∂graphHaar E := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E) (graphCoefficient E t),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E)
          (edgeEntry E e p.1 p.2 * graphCoefficient E s)] with a ht hs
      rw [ht,hs,RCLike.inner_apply]
      change (entry p (a e) * (∏ k, coefficient (s k) (a k))) *
        star (∏ k, coefficient (t k) (a k)) = _
      simp only [f,Finset.prod_mul_distrib,star_prod]
      have he : ∏ k : E, (if k=e then entry p (a k) else 1) = entry p (a e) := by
        rw [Finset.prod_eq_single e]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      rw [he]
    _ = ∏ k, ∫ u : SU2, f k u ∂H := integral_fintype_prod_eq_prod f
    _ = 0 := by
      rcases h with ⟨k,hk,hd⟩ | hd
      · apply Finset.prod_eq_zero (Finset.mem_univ k)
        simp only [f,hk,if_false,one_mul]
        exact (schur_label (s k) (t k)).trans (if_neg hd)
      · apply Finset.prod_eq_zero (Finset.mem_univ e)
        change ∫ u : SU2, f e u ∂H = 0
        simp only [f,if_pos rfl]
        exact (show haarPair (entry p * coefficientC (s e)) (coefficientC (t e)) = 0 from fundamental_edge_selection p (s e) (t e) hd)

#print axioms fundamental_edge_selection
#print axioms holonomyColumn_adjoint
#print axioms holonomyColumn_core
#print axioms holonomyAdjColumn_core
#print axioms holonomyColumn_selection
end LQG.Kinematics.Graph.Spin.PW
