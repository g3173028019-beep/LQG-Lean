import LQG.Kinematics.HomogeneousCoordinates
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Exact saturation of the n-th homogeneous SU(2) polynomial space by the
spin n/2, (n-2)/2, ... Schur blocks. Orthogonality gives independence;
stars-and-bars counts monomials among four fundamental entries. No tensor
product decomposition or Peter–Weyl completeness axiom is used. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.PW
open MeasureTheory

def Packet : ℕ → Type
  | 0 => I 0 × I 0
  | 1 => I 1 × I 1
  | n+2 => (I (n+2) × I (n+2)) ⊕ Packet n
instance packetFinite : (n : ℕ) → Fintype (Packet n)
  | 0 => inferInstanceAs (Fintype (I 0 × I 0))
  | 1 => inferInstanceAs (Fintype (I 1 × I 1))
  | n+2 => by
    letI : Fintype (Packet n) := packetFinite n
    exact inferInstanceAs (Fintype ((I (n+2) × I (n+2)) ⊕ Packet n))

def tag : (n : ℕ) → Packet n → Label
  | 0, a => ⟨0,a.1,a.2⟩
  | 1, a => ⟨1,a.1,a.2⟩
  | n+2, .inl a => ⟨n+2,a.1,a.2⟩
  | n+2, .inr q => tag n q

theorem tag_le : ∀ n q, (tag n q).twiceJ ≤ n
  | 0,_ => le_rfl
  | 1,_ => le_rfl
  | _+2,.inl _ => le_rfl
  | n+2,.inr q => (tag_le n q).trans (by omega)

theorem tag_inj : ∀ n, Function.Injective (tag n)
  | 0 => by rintro ⟨a,b⟩ ⟨c,d⟩ h; cases h; rfl
  | 1 => by rintro ⟨a,b⟩ ⟨c,d⟩ h; cases h; rfl
  | n+2 => by
    rintro (⟨a,b⟩|x) (⟨c,d⟩|y) h
    · cases h; rfl
    · have h1 := congrArg Label.twiceJ h
      change n+2 = (tag n y).twiceJ at h1
      have hh := tag_le n y; omega
    · have h1 := congrArg Label.twiceJ h
      change (tag n x).twiceJ = n+2 at h1
      have hh := tag_le n x; omega
    · exact congrArg Sum.inr (tag_inj n h)

private theorem choose_step (n : ℕ) :
    (n+5).choose 3 = (n+3)^2 + (n+3).choose 3 := by
  have ha := Nat.choose_succ_succ' (n+4) 2
  have hb := Nat.choose_succ_succ' (n+3) 2
  have hc := Nat.choose_succ_succ' (n+3) 1
  have ht := Nat.two_mul_choose_two (n+3)
  simp only [Nat.choose_one_right] at hc
  rw [show n+3-1=n+2 by omega] at ht
  nlinarith

theorem card_packet : ∀ n, Fintype.card (Packet n) = (n+3).choose 3
  | 0 => by change Fintype.card (Fin 1 × Fin 1) = _; decide
  | 1 => by change Fintype.card (Fin 2 × Fin 2) = _; decide
  | n+2 => by
    change Fintype.card ((I (n+2) × I (n+2)) ⊕ Packet n) = _
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,card_packet,choose_step]
    ring

theorem packet_mem : ∀ n p, coefficientC (tag n p) ∈ degree n
  | 0,a => spin_mem _ _ _
  | 1,a => spin_mem _ _ _
  | n+2,.inl a => spin_mem _ _ _
  | n+2,.inr p => degree_raise n (packet_mem n p)

theorem coeff_independent {T : Type*} [Fintype T] (b : T ↪ Label) :
    LinearIndependent ℂ (fun t => coefficientC (b t)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have hz (u : SU2) : ∑ k, a k * coefficient (b k) u = 0 := by
    have h := congrArg (fun f : FunSpace => f u) ha
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.zero_apply] at h
    exact h
  let F (t : T) (u : SU2) := a t * (coefficient (b t) u * star (coefficient (b j) u))
  have sum_zero (u : SU2) : ∑ t, F t u = 0 := by
    calc
      _ = (∑ t, a t * coefficient (b t) u) * star (coefficient (b j) u) := by simp [F,Finset.sum_mul,mul_assoc]
      _ = 0 := by rw [hz,zero_mul]
  have intF (t : T) : Integrable (F t) H :=
    (continuous_const.mul ((coefficientC (b t)).continuous.mul (coefficientC (b j)).continuous.star)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : (∑ t, ∫ u, F t u ∂H) = 0 := by
    rw [← integral_finsetSum (f := F) Finset.univ (fun t _ => intF t)]
    simp [sum_zero]
  simp only [F,integral_const_mul,schur_label,b.injective.eq_iff] at hs
  have eq : (∑ t, a t * (if t=j then ((b t).twiceJ+1 : ℂ)⁻¹ else 0)) =
      a j * ((b j).twiceJ+1 : ℂ)⁻¹ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ ht; simp [ht]
    · simp
  rw [eq] at hs
  have hn : ((b j).twiceJ + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b j).twiceJ
  exact (mul_eq_zero.mp hs).resolve_right (inv_ne_zero hn)

theorem exact_packet (n : ℕ) :
    Submodule.span ℂ (Set.range (fun p => coefficientC (tag n p))) = degree n := by
  let b : Packet n ↪ Label := ⟨tag n,tag_inj n⟩
  have hl : Submodule.span ℂ (Set.range (fun p => coefficientC (tag n p))) ≤ degree n :=
    Submodule.span_le.mpr (by rintro _ ⟨p,rfl⟩; exact packet_mem n p)
  apply Submodule.eq_of_le_of_finrank_eq hl
  have hi := finrank_span_eq_card (coeff_independent b)
  have hc := card_packet n
  exact le_antisymm (Submodule.finrank_mono hl) (by
    change Module.finrank ℂ (degree n) ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (fun p => coefficientC (b p))))
    rw [hi,hc]; exact dim_bound n)

#print axioms coeff_independent
#print axioms exact_packet
end LQG.Kinematics.Graph.Spin.PW
