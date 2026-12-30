import LQG.SpinFoam.SaturatedLocusDimension
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-! Positive-dimensional saturation has finite points arbitrarily far out,
not merely complex roots at infinity in a projective compactification:
an actual polynomial on the gauge-fixed affine roots takes every complex
value. This uses finite Noether normalization and lying over of closed
points, not compact/noncompact state-integral limit exchange. -/
namespace LQG.SpinFoam.SaturatedFrameVariety
open Complex MvPolynomial Ideal Set
noncomputable section
theorem nontrivial_presentation(ξ η:B)(u:V→ℂ)(root:∀j,eval u (eqn ξ η j)=0):
    Nontrivial (P ⧸ presentation ξ η):=by
  apply Ideal.Quotient.nontrivial_iff.mpr
  have h:presentation ξ η≤ RingHom.ker (eval u):=by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩;exact root i
  exact (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr (RingHom.ker_ne_top _))).ne
theorem normalization_positive {A:Type} [CommRing A][Nontrivial A][Algebra ℂ A][Algebra.FiniteType ℂ A]
    (hd:2≤ringKrullDim A):∃s,∃g:MvPolynomial (Fin (s+1)) ℂ→ₐ[ℂ]A,Function.Injective g ∧ g.Finite:=by
  obtain ⟨s,g,inj,fin⟩:=exists_finite_inj_algHom_of_fg ℂ A
  cases s with
  | succ s=>exact ⟨s,g,inj,fin⟩
  | zero=>
    let e:=MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
    have ce:C=(e.symm.toRingHom):=by exact (MvPolynomial.isEmptyAlgEquiv_symm_toRingHom ..).symm
    have cmp:g.toRingHom.comp (e.symm.toRingHom)=algebraMap ℂ A:=by
      ext c;change g (e.symm c)=_;simp [e]
    have finite:(algebraMap ℂ A).Finite:=cmp ▸ RingHom.Finite.comp (g:=g.toRingHom) (f:=e.symm.toRingHom) fin e.symm.toRingEquiv.finite
    have dz:Ring.KrullDimLE 0 A:=(Module.finite_iff_krullDimLE_zero ℂ A).mp (RingHom.finite_algebraMap.mp finite)
    have dz':ringKrullDim A≤0:=by simpa using (Ring.krullDimLE_iff.mp dz)
    have bad:=hd.trans dz'
    norm_num at bad
theorem polynomial_onto(ξ η:B)(u:V→ℂ)(root:∀j,eval u (eqn ξ η j)=0):
    ∃f:P,∀t:ℂ,∃v:V→ℂ,(∀j,eval v (eqn ξ η j)=0) ∧ eval v f=t:=by
  classical
  let I:=presentation ξ η
  let A:=P ⧸ I
  letI : Nontrivial A:=nontrivial_presentation ξ η u root
  obtain ⟨s,g,inj,fin⟩:=normalization_positive (dimension_at_root ξ η u root)
  let Q:=MvPolynomial (Fin (s+1)) ℂ
  let π:=Ideal.Quotient.mk I
  obtain ⟨f,hf⟩:=Ideal.Quotient.mk_surjective (I:=I) (g (X 0))
  refine ⟨f,?_⟩
  intro t
  let tv:Fin (s+1)→ℂ:=fun _=>t
  let m:Ideal Q:=vanishingIdeal ℂ {tv}
  letI : Algebra Q A:=g.toRingHom.toAlgebra
  letI : Algebra.IsIntegral Q A:=⟨RingHom.Finite.to_isIntegral (f:=g.toRingHom) fin⟩
  have kerh:RingHom.ker (algebraMap Q A)=(⊥):= (RingHom.injective_iff_ker_eq_bot _).mp inj
  obtain ⟨M,hM,under⟩:=Ideal.exists_ideal_over_maximal_of_isIntegral (S:=A) m (kerh ▸ bot_le)
  letI : M.IsMaximal:=hM
  have mx:(M.comap π).IsMaximal:=Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective
  obtain ⟨v,hv⟩:=MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ mx
  refine ⟨v,?_,?_⟩
  · intro j
    apply (mem_vanishingIdeal_singleton_iff v _).mp
    rw [←hv];change π _∈M
    have hi:eqn ξ η j∈I:=Ideal.subset_span (Set.mem_range_self j)
    have hπ:π (eqn ξ η j)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hi
    rw [hπ];exact M.zero_mem
  · have ht:(X 0-C t:Q)∈m:=by
      apply (mem_vanishingIdeal_singleton_iff tv _).mpr;simp [tv]
    rw [←under] at ht
    change g (X 0-C t)∈M at ht
    have hp:(f-C t)∈M.comap π:=by
      change π (f-C t) ∈ M
      rw [map_sub];rw [map_sub] at ht
      change Ideal.Quotient.mk I f - algebraMap ℂ A t ∈ M
      rw [hf];simpa using ht
    rw [hv] at hp
    have hv':eval v (f-C t)=0:=(mem_vanishingIdeal_singleton_iff v _).mp hp
    simpa [sub_eq_zero] using hv'
#print axioms polynomial_onto
end
end LQG.SpinFoam.SaturatedFrameVariety
