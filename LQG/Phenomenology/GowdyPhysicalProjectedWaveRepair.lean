import LQG.Phenomenology.GowdyScatteringAnalyticRepair
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Actual negative-frequency-projected comparison endpoints of the
Gowdy physical-clock scattering theorem. Work on the two genuine
closed spectral Hilbert subspaces; the inverse defects and distance
identities are derived from the omitted orthogonal projection
components, rather than assumed independently. -/
namespace LQG.Phenomenology.GowdyPhysicalProjectedWaveRepair
open Filter Set
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P Q : Submodule ℂ H) [CompleteSpace P] [CompleteSpace Q]

noncomputable def compare (U : ℝ→P ≃ₗᵢ[ℂ] P) (V : ℝ→Q ≃ₗᵢ[ℂ] Q)
    (t : ℝ) (f : Q) : P :=
  U t (P.orthogonalProjectionOnto (V (-t) f : H))

noncomputable def omitted (V : ℝ→Q ≃ₗᵢ[ℂ] Q) (t : ℝ) (f : Q) : ℝ :=
  dist (P.orthogonalProjectionOnto (V (-t) f : H) : H) (V (-t) f : H)

lemma projection_contract (x y : H) :
    dist (P.orthogonalProjectionOnto x) (P.orthogonalProjectionOnto y)≤dist x y := by
  simpa only [NNReal.coe_one,one_mul] using
    (P.lipschitzWith_orthogonalProjectionOnto.dist_le_mul x y)

/-- The true projected comparison is a contraction, as required by
the dense strong-limit extension. -/
theorem actual_compare_contraction (U : ℝ→P ≃ₗᵢ[ℂ] P) (V : ℝ→Q ≃ₗᵢ[ℂ] Q)
    (t : ℝ) (f g : Q) : dist (compare P Q U V t f) (compare P Q U V t g)≤dist f g := by
  unfold compare
  rw [(U t).isometry.dist_eq]
  calc
    _ ≤ dist (V (-t) f : H) (V (-t) g : H) := projection_contract P _ _
    _ = _ := (V (-t)).isometry.dist_eq f g

/-- Reverse comparison defect is paid by the actual omitted component;
no moving-vector strong-limit interchange occurs. -/
theorem actual_reverse_defect_bound (U : ℝ→P ≃ₗᵢ[ℂ] P) (V : ℝ→Q ≃ₗᵢ[ℂ] Q)
    (hU : ∀ t f, U (-t) (U t f)=f) (hV : ∀ t f,V (-t) (V t f)=f)
    (t : ℝ) (f : Q) :
    dist (compare Q P V U t (compare P Q U V t f)) f ≤ omitted P Q V t f := by
  have hv : V t (V (-t) f)=f := by simpa using hV (-t) f
  calc
    _ = dist (compare Q P V U t (compare P Q U V t f)) (V t (V (-t) f)) := by rw [hv]
    _ = dist (Q.orthogonalProjectionOnto (P.orthogonalProjectionOnto (V (-t) f : H) : H))
        (Q.orthogonalProjectionOnto (V (-t) f : H)) := by
      unfold compare
      rw [hU,(V t).isometry.dist_eq,Q.orthogonalProjectionOnto_mem_subspace_eq_self]
    _ ≤ _ := projection_contract Q _ _

/-- Both comparison distances differ from the original distance only
by the two actual orthogonal omissions. -/
theorem actual_compare_distance_deficit (U : ℝ→P ≃ₗᵢ[ℂ] P) (V : ℝ→Q ≃ₗᵢ[ℂ] Q)
    (t : ℝ) (f g : Q) :
    dist f g-dist (compare P Q U V t f) (compare P Q U V t g) ≤
      omitted P Q V t f+omitted P Q V t g := by
  let a : H := V (-t) f
  let b : H := V (-t) g
  let a' : H := P.orthogonalProjectionOnto a
  let b' : H := P.orthogonalProjectionOnto b
  have ha : dist a a'=omitted P Q V t f := by
    unfold a a' omitted; rw [dist_comm]
  have hb : dist b' b=omitted P Q V t g := rfl
  have hd : dist a b=dist f g := (V (-t)).isometry.dist_eq f g
  have hd' : dist a' b'=dist (compare P Q U V t f) (compare P Q U V t g) := by
    unfold a' b' a b compare
    rw [(U t).isometry.dist_eq]
    rfl
  linarith [dist_triangle a a' b,dist_triangle a' b' b]

/-- True inverse defects and true distance limit from the actual
projection omissions of the physical spectral comparison. -/
theorem actual_projected_defect_limit (U : ℝ→P ≃ₗᵢ[ℂ] P) (V : ℝ→Q ≃ₗᵢ[ℂ] Q)
    (hU : ∀ t f,U (-t) (U t f)=f) (hV : ∀ t f,V (-t) (V t f)=f)
    (hO : ∀ f : Q,Tendsto (fun t=>omitted P Q V t f) atTop (𝓝 0))
    (f : Q) :
    Tendsto (fun t=>compare Q P V U t (compare P Q U V t f)) atTop (𝓝 f) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _=>dist_nonneg)
    (fun t=>actual_reverse_defect_bound P Q U V hU hV t f) (hO f)

theorem actual_projected_distance_limit (U : ℝ→P ≃ₗᵢ[ℂ] P) (V : ℝ→Q ≃ₗᵢ[ℂ] Q)
    (hO : ∀ f : Q,Tendsto (fun t=>omitted P Q V t f) atTop (𝓝 0))
    (f g : Q) :
    Tendsto (fun t=>dist (compare P Q U V t f) (compare P Q U V t g)) atTop (𝓝 (dist f g)) := by
  have hlim : Tendsto (fun t=>omitted P Q V t f+omitted P Q V t g) atTop (𝓝 0) := by
    simpa only [add_zero] using (hO f).add (hO g)
  have hD : Tendsto (fun t=>dist f g-dist (compare P Q U V t f) (compare P Q U V t g))
      atTop (𝓝 0) :=
    squeeze_zero (fun t=>sub_nonneg.mpr (actual_compare_contraction P Q U V t f g))
      (fun t=>actual_compare_distance_deficit P Q U V t f g) hlim
  have h := hD.const_sub (dist f g)
  simpa only [sub_sub_cancel,sub_zero] using h

/-- The original two projected physical-clock wave endpoints. Dense
local strong limits and actual missing projection tails, as proved by
the local Duhamel and compact-cutoff arguments, imply isometric
surjectivity on these full spectral Hilbert spaces. -/
theorem actual_projected_complete_scattering
    (U : ℝ→P ≃ₗᵢ[ℂ] P) (V : ℝ→Q ≃ₗᵢ[ℂ] Q)
    (hU : ∀ t f,U (-t) (U t f)=f) (hV : ∀ t f,V (-t) (V t f)=f)
    (D : Set Q) (D' : Set P) (hD : Dense D) (hD' : Dense D')
    (hlocal : ∀ f∈D,∃ w,Tendsto (fun t=>compare P Q U V t f) atTop (𝓝 w))
    (hlocal' : ∀ g∈D',∃ w,Tendsto (fun t=>compare Q P V U t g) atTop (𝓝 w))
    (hO : ∀ f : Q,Tendsto (fun t=>omitted P Q V t f) atTop (𝓝 0))
    (hO' : ∀ g : P,Tendsto (fun t=>omitted Q P U t g) atTop (𝓝 0)) :
    ∃ (W : Q→P) (Z : P→Q), Isometry W ∧ Function.LeftInverse Z W ∧
      Function.RightInverse Z W ∧ Set.range W=Set.univ ∧
      (∀ f,Tendsto (fun t=>compare P Q U V t f) atTop (𝓝 (W f))) ∧
      (∀ g,Tendsto (fun t=>compare Q P V U t g) atTop (𝓝 (Z g))) :=
  GowdyScatteringAnalyticRepair.complete_scattering_from_local_estimates
    (compare P Q U V) (compare Q P V U) D D' hD hD'
    (actual_compare_contraction P Q U V) (actual_compare_contraction Q P V U)
    hlocal hlocal'
    (actual_projected_defect_limit P Q U V hU hV hO)
    (actual_projected_defect_limit Q P V U hV hU hO')
    (actual_projected_distance_limit P Q U V hO)

#print axioms actual_reverse_defect_bound
#print axioms actual_projected_distance_limit
#print axioms actual_projected_complete_scattering
end LQG.Phenomenology.GowdyPhysicalProjectedWaveRepair
