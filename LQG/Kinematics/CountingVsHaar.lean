import LQG.Kinematics.WilsonOrbitRigging
/-! The translation-counting rigging state for each nontrivial color is
nonzero and not represented by a vector of the kinematical AL Hilbert
space. On the same states every atomless probability average is zero.
No full diffeomorphism-group or Hamiltonian rigging claim. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Wilson
open MeasureTheory TopologicalSpace
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

theorem colored_mean (i:Label) : mean (colored i)=0 := by
  have pull := integral_map (faceLaw i.2).measurable.aemeasurable
    ((char i.1).continuous.aestronglyMeasurable (μ:=law.map (face i.2)))
  rw [(faceLaw _).map_eq] at pull
  calc _ = ∫a,char i.1 (face i.2 a) ∂law := integral_congr_ae (color_rep i)
    _ = ∫g,char i.1 g ∂H := pull.symm
    _ = 0 := by simpa [char] using Spin.single_leg_selection (i.1+1)

theorem no_kinematical_representative (n:ℕ) :
    ¬∃v:Hilbert, ∀s:ℝ, inner ℂ (colored (n,s)) v=1 := by
  rintro ⟨v,h⟩
  obtain ⟨B,cb,e⟩ := coefficient_off_countable (colored (n,0)) v
  obtain ⟨t,ht⟩ := (cb.dense_compl ℝ).nonempty
  have z := e t ht
  rw [color_shift,add_zero,colored_mean,star_zero,mul_zero,h] at z
  exact one_ne_zero z

theorem atomless_kills (μ:Measure ℝ) [NullSingletonClass μ] [IsProbabilityMeasure μ] (i:Label) (v:Hilbert) :
    (∫t,inner ℂ (trans t (colored i)) v ∂μ)=0 := by
  rw [averaged_coefficient,vacuum_inner,colored_mean,star_zero,mul_zero]

theorem same_color_counting (n:ℕ) (z w:ℝ) :
    (∑'t:ℝ,inner ℂ (trans t (colored (n,z))) (colored (n,w)))=1 := by
  rw [(orbit_pair _ _).tsum_eq]
  simp [colorKet,lp.inner_single_left,RCLike.inner_apply]

theorem null_vectors (u:Packet) :
    (∑'t:ℝ,inner ℂ (trans t (kin u)) (kin u))=0 ↔
      ∀n:ℕ, (∑ i∈u.support, if i.1=n then u i else 0)=0 := by
  rw [null_iff]
  constructor
  · intro eq n; rw [←reduced_at,eq]; rfl
  · intro z; ext n; rw [reduced_at,z n]; rfl

#print axioms no_kinematical_representative
#print axioms same_color_counting
#print axioms null_vectors
end LQG.Kinematics.Graph.PL.Wilson
