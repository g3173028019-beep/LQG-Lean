import LQG.SpinFoam.RepairPhysicalCapSlice
import LQG.SpinFoam.RepairRotatedPhysicalCarrier

/-! Actual finite all-output cap contraction (7) from the Green-frame
pressure note. The source and target are true normalized invariant
four-leg caps; the output registers retain every color, every side
tag and each cap multiplicity. Use the actual rotated Cartan carrier
instead of an assumed abstract SVD. -/
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex
open scoped Matrix InnerProductSpace ComplexConjugate
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 250000
attribute [local instance] Classical.decEq

abbrev capSpins (h : ℕ) (m : Fin 3→ℕ) : Spins := Fin.cons h m
abbrev HLeg (h : ℕ) := EuclideanSpace ℂ (Fin (h+1))
abbrev Rest (h : ℕ) (m : Fin 3→ℕ) := EuclideanSpace ℂ (RestIx (capSpins h m))

variable {N : Type*} [Fintype N] {B : N→Type*} [∀ n,Fintype (B n)]
variable (h : ℕ) (m : Fin 3→ℕ) (out : N→Fin 3→ℕ)
variable (src : intertwinerSpace (capSpins h m))
variable (caps : ∀ n, B n→intertwinerSpace (capSpins h (out n)))
variable (G : Rest h m →L[ℂ] PiLp 2 (fun n=>Rest h (out n)))

/-- Actual normalized rank-one cap-compressed complete array. The
N index can be the joint output color AND side-tag register. -/
def normalizedRankArray (u v : HLeg h) : EuclideanSpace ℂ (Σ n,B n) :=
  WithLp.toLp 2 (fun q=>inner ℂ (normalizedCapSlice (capSpins h (out q.1)) (caps q.1 q.2) u)
    ((G (normalizedCapSlice (capSpins h m) src v)).ofLp q.1))

def rawRankArray (u v : HLeg h) : EuclideanSpace ℂ (Σ n,B n) :=
  WithLp.toLp 2 (fun q=>inner ℂ (capSlice (capSpins h (out q.1)) (caps q.1 q.2) u)
    ((G (capSlice (capSpins h m) src v)).ofLp q.1))

theorem normalized_rank_bound
    (hsrc : ∑ p : Ix (capSpins h m),src.val p*conj (src.val p)=1)
    (htags : ∀ n (a b : B n),
      ∑ p : Ix (capSpins h (out n)),(caps n a).val p*conj ((caps n b).val p)=
        if a=b then 1 else 0)
    (u v : HLeg h) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖normalizedRankArray h m out src caps G u v‖≤‖G‖ := by
  let x := normalizedCapSlice (capSpins h m) src v
  have hx : ‖x‖=1 := (actual_normalized_cap_isometry _ _ hsrc v).trans hv
  have hB : ‖normalizedRankArray h m out src caps G u v‖^2 ≤ ‖G x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,PiLp.norm_sq_eq_of_L2,Fintype.sum_sigma]
    apply Finset.sum_le_sum
    intro n _
    exact (actual_cap_tag_orthonormal (capSpins h (out n)) (caps n) (htags n) u hu).sum_inner_products_le
      ((G x).ofLp n)
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  calc
    _ ≤ ‖G x‖^2 := hB
    _ ≤ (‖G‖*‖x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (G.le_opNorm x) 2
    _ = _ := by rw [hx,mul_one]

theorem rawRank_normalized (u v : HLeg h) :
    rawRankArray h m out src caps G u v =
      (((h:ℂ)+1)⁻¹) • normalizedRankArray h m out src caps G u v := by
  have hs : (Real.sqrt ((h:ℝ)+1):ℂ)*(Real.sqrt ((h:ℝ)+1):ℂ)=((h:ℂ)+1) := by
    exact_mod_cast Real.mul_self_sqrt (by positivity : 0≤(h:ℝ)+1)
  have hn : ((h:ℂ)+1)≠0 := by exact_mod_cast (show (h:ℝ)+1≠0 by positivity)
  ext q
  change inner ℂ (capSlice (capSpins h (out q.1)) (caps q.1 q.2) u)
      ((G (capSlice (capSpins h m) src v)).ofLp q.1) =
    ((h:ℂ)+1)⁻¹ * inner ℂ
      ((Real.sqrt ((h:ℝ)+1):ℂ) • capSlice (capSpins h (out q.1)) (caps q.1 q.2) u)
      ((G ((Real.sqrt ((h:ℝ)+1):ℂ) • capSlice (capSpins h m) src v)).ofLp q.1)
  simp only [map_smul,PiLp.smul_apply,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  symm
  calc
    _ = (((h:ℂ)+1)⁻¹ * ((Real.sqrt ((h:ℝ)+1):ℂ)*(Real.sqrt ((h:ℝ)+1):ℂ))) *
      inner ℂ (capSlice (capSpins h (out q.1)) (caps q.1 q.2) u)
        ((G (capSlice (capSpins h m) src v)).ofLp q.1) := by ring
    _ = _ := by rw [hs,inv_mul_cancel₀ hn,one_mul]

theorem raw_rank_bound
    (hsrc : ∑ p : Ix (capSpins h m),src.val p*conj (src.val p)=1)
    (htags : ∀ n (a b : B n),
      ∑ p : Ix (capSpins h (out n)),(caps n a).val p*conj ((caps n b).val p)=
        if a=b then 1 else 0)
    (u v : HLeg h) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖rawRankArray h m out src caps G u v‖≤‖G‖/((h:ℝ)+1) := by
  rw [rawRank_normalized,norm_smul,norm_inv,show ‖((h:ℂ)+1)‖=(h:ℝ)+1 by
    rw [show ((h:ℂ)+1)=((h:ℝ)+1:ℝ) by norm_cast,norm_real,Real.norm_of_nonneg (by positivity)]]
  exact (mul_le_mul_of_nonneg_left (normalized_rank_bound h m out src caps G hsrc htags u v hu hv)
    (by positivity)).trans_eq (by ring)

/-- Actual compact carrier rows, appearing as the left and right
rank-one vectors of the rotated Cartan carrier after the bra
orientation of the two physical caps. -/
def compactRow (h : ℕ) (u : SU2compact) (k : Fin (h+1)) : HLeg h :=
  WithLp.toLp 2 (fun j=>D h u k j)

theorem compactRow_norm (h : ℕ) (u : SU2compact) (k : Fin (h+1)) :
    ‖compactRow h u k‖=1 := by
  have hU : D h u*(D h u)ᴴ=1 :=
    Matrix.mem_unitaryGroup_iff.mp (Lightlike.SU2.spinRep h u).property
  have he := congrArg (fun A : Matrix (Fin (h+1)) (Fin (h+1)) ℂ=>A k k) hU
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq] at he
  have hh := congrArg Complex.re he
  change Complex.reCLM (∑ j : Fin (h+1), D h u k j*star (D h u k j))=1 at hh
  rw [map_sum] at hh
  simp only [Complex.reCLM_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at hh
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : 0≤(1:ℝ))).1
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [compactRow,WithLp.ofLp_toLp,one_pow] using hh

/-- The actual rotated carrier is the sum of all genuine Cartan
rank-one magnetic transfers, with the literal compact rotations. -/
theorem rotatedCarrier_rank_entries (γ r : ℝ) (h : ℕ) (u v : SU2compact) (i j : Fin (h+1)) :
    rotatedCarrier γ r h u v i j =
      ∑ k : Fin (h+1),magneticTransfer γ r h k*star (compactRow h v k i)*compactRow h u⁻¹ k j := by
  unfold rotatedCarrier
  rw [Matrix.mul_apply]
  simp only [boostMatrix,Matrix.mul_diagonal,Matrix.conjTranspose_apply,compactRow,WithLp.ofLp_toLp]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Exact magnetic coefficient expansion of an arbitrary h-leg slice
of a genuine invariant cap. -/
lemma capSlice_expand (s : Spins) (v : intertwinerSpace s) (u : EuclideanSpace ℂ (FirstIx s)) :
    capSlice s v u=∑ i, u i • capSlice s v (EuclideanSpace.basisFun (FirstIx s) ℂ i) := by
  have hu : (∑ i,u i • EuclideanSpace.basisFun (FirstIx s) ℂ i)=u := by
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (FirstIx s) ℂ).sum_repr u
  conv_lhs => rw [←hu]
  simp only [capSlice,map_sum,map_smul]

/-- The complete magnetic cap contraction is exactly linear in the
carrier entries, with the actual caps sliced against magnetic basis
vectors. This is (7), before the positive norm bound. -/
def capCompression (T : Matrix (Fin (h+1)) (Fin (h+1)) ℂ) : EuclideanSpace ℂ (Σ n,B n) :=
  ∑ i,∑ j,T i j • rawRankArray h m out src caps G
    (EuclideanSpace.basisFun (Fin (h+1)) ℂ i) (EuclideanSpace.basisFun (Fin (h+1)) ℂ j)

theorem rawRank_expand (u v : HLeg h) :
    rawRankArray h m out src caps G u v =
      ∑ i,∑ j, (star (u i)*v j) • rawRankArray h m out src caps G
        (EuclideanSpace.basisFun (Fin (h+1)) ℂ i) (EuclideanSpace.basisFun (Fin (h+1)) ℂ j) := by
  ext q
  simp only [rawRankArray,WithLp.ofLp_sum,WithLp.ofLp_smul,WithLp.ofLp_toLp,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change inner ℂ (capSlice (capSpins h (out q.1)) (caps q.1 q.2) u)
      ((G (capSlice (capSpins h m) src v)).ofLp q.1) =
      ∑ i,∑ j,(star (u i)*v j) *
        inner ℂ (capSlice (capSpins h (out q.1)) (caps q.1 q.2) (EuclideanSpace.basisFun (Fin (h+1)) ℂ i))
          ((G (capSlice (capSpins h m) src (EuclideanSpace.basisFun (Fin (h+1)) ℂ j))).ofLp q.1)
  rw [capSlice_expand (capSpins h (out q.1)) (caps q.1 q.2) u,capSlice_expand (capSpins h m) src v]
  simp only [map_sum,map_smul,WithLp.ofLp_sum,WithLp.ofLp_smul,Finset.sum_apply,Pi.smul_apply,PiLp.smul_apply,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.star_def]
  ring_nf
  rfl

theorem capCompression_rotated (γ r : ℝ) (u v : SU2compact) :
    capCompression h m out src caps G (rotatedCarrier γ r h u v) =
      ∑ k : Fin (h+1),magneticTransfer γ r h k •
        rawRankArray h m out src caps G (compactRow h v k) (compactRow h u⁻¹ k) := by
  unfold capCompression
  simp_rw [rotatedCarrier_rank_entries,Finset.sum_smul]
  calc
    _ = ∑ i,∑ k : Fin (h+1),∑ j,(magneticTransfer γ r h k*star (compactRow h v k i)*compactRow h u⁻¹ k j) •
      rawRankArray h m out src caps G
        (EuclideanSpace.basisFun (Fin (h+1)) ℂ i) (EuclideanSpace.basisFun (Fin (h+1)) ℂ j) := by
      apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
    _ = ∑ k : Fin (h+1),∑ i,∑ j,(magneticTransfer γ r h k*star (compactRow h v k i)*compactRow h u⁻¹ k j) •
      rawRankArray h m out src caps G
        (EuclideanSpace.basisFun (Fin (h+1)) ℂ i) (EuclideanSpace.basisFun (Fin (h+1)) ℂ j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [rawRank_expand h m out src caps G (compactRow h v k) (compactRow h u⁻¹ k)]
      simp only [Finset.smul_sum,smul_smul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      ring


/-- Actual complete all-color/all-side-tag/all-cap-tag norm (7), with
the exact dimension denominator and the actual rotated Cartan trace
norm. There is no cardinality factor for physical cap multiplicities
or for the output color/side-tag labels. -/
theorem actual_rotated_cap_compression (γ r : ℝ) (u v : SU2compact)
    (hsrc : ∑ p : Ix (capSpins h m),src.val p*conj (src.val p)=1)
    (htags : ∀ n (a b : B n),
      ∑ p : Ix (capSpins h (out n)),(caps n a).val p*conj ((caps n b).val p)=
        if a=b then 1 else 0) :
    ‖capCompression h m out src caps G (rotatedCarrier γ r h u v)‖ ≤
      (∑ k : Fin (h+1),‖magneticTransfer γ r h k‖)*‖G‖/((h:ℝ)+1) := by
  rw [capCompression_rotated]
  calc
    _ ≤ ∑ k : Fin (h+1),‖magneticTransfer γ r h k •
        rawRankArray h m out src caps G (compactRow h v k) (compactRow h u⁻¹ k)‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin (h+1),‖magneticTransfer γ r h k‖*(‖G‖/((h:ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (raw_rank_bound h m out src caps G hsrc htags _ _ (compactRow_norm h v k) (compactRow_norm h u⁻¹ k))
        (norm_nonneg _)
    _ = _ := by rw [←Finset.sum_mul];ring

#print axioms raw_rank_bound
#print axioms rotatedCarrier_rank_entries
#print axioms capCompression_rotated
#print axioms actual_rotated_cap_compression
end
end LQG.SpinFoam.Edge
