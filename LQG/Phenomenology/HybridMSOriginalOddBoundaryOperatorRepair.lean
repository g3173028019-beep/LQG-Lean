import LQG.Phenomenology.HybridMSOriginalParityLimitRepair
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Genuine complex Hilbert boundary form and partial-operator
conclusion of the original odd MS non-ESA proof. The actual inverse
parity column and physical Λ row are used above; the Green-spectral
cross-domain identity M(g)=-h_g(1) is the separate analytic input,
not an assumed essential-selfadjointness conclusion. -/
namespace LQG.Phenomenology.HybridMSOriginalOddBoundaryOperatorRepair
open HybridMSOriginalParityInverseRepair
open HybridMSOriginalParityLimitRepair
open HybridMSOriginalEnergyRepair (Geo)
open scoped ENNReal InnerProductSpace Topology
open Set
local instance : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 400000

noncomputable def corrected (c : ℝ) (d : ℕ→ℂ) (raw m0 : Geo) : Geo :=
  raw-(Complex.I*(Real.sqrt c:ℂ)*oddCharge d) • m0

/-- Actual original finite parity output's Hilbert boundary form. The
total charge is represented by the genuine Riesz vector m0, and the
bounded-direction correction has the exact dissipative sign. -/
theorem actual_dissipative_boundary (c : ℝ) (d : ℕ→ℂ)
    (hd : Summable (fun n=>‖d n‖)) (hds : Summable d)
    (h z b raw m0 : Geo)
    (hh : ∀ n,h n=physicalInverse d n)
    (hz : ∀ n,z n=Lambda c (physicalInverse d) n)
    (hraw : ⟪b,raw⟫_ℂ =
      ⟪z,h⟫_ℂ-Complex.I*(Real.sqrt c:ℂ)*(starRingEnd ℂ) (oddCharge d)*h 1)
    (hM : ⟪m0,b⟫_ℂ=totalCharge d) :
    (⟪b,corrected c d raw m0⟫_ℂ).im = -Real.sqrt c*‖oddCharge d‖^2 := by
  have hreal := actual_odd_parity_self_pair_real c d hd h z hh hz
  have hfirst : h 1=oddCharge d-totalCharge d := by
    rw [hh,physicalInverse,actual_parity_first_value d hds]
    norm_num
  have hbm : ⟪b,m0⟫_ℂ=(starRingEnd ℂ) (totalCharge d) := by
    rw [← inner_conj_symm,hM]
  rw [corrected,inner_sub_right,inner_smul_right,hraw,hfirst,hbm,
    Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.sub_re,hreal]
  ring

/-- Exact cross-domain cancellation for every actual literal inverse
input. The original spectral identity M(g)=-h_g(1) supplies the
bounded Riesz correction. -/
theorem actual_inverse_cross_correction (c : ℝ) (d : ℕ→ℂ)
    (g Bg b raw m0 : Geo) (hfirst : ℂ)
    (hraw : ⟪g,raw⟫_ℂ=⟪Bg,b⟫_ℂ-
      Complex.I*(Real.sqrt c:ℂ)*oddCharge d*(starRingEnd ℂ) hfirst)
    (hM : ⟪m0,g⟫_ℂ= -hfirst) :
    ⟪g,corrected c d raw m0⟫_ℂ=⟪Bg,b⟫_ℂ := by
  have hgm : ⟪g,m0⟫_ℂ= -(starRingEnd ℂ) hfirst := by
    rw [← inner_conj_symm,hM,map_neg]
  rw [corrected,inner_sub_right,inner_smul_right,hraw,hgm]
  ring

/-- The genuine partial-operator consequence of the original strict
cross-domain dissipative witness. This proves non-ESA using the actual
graph closure and maximal Hilbert adjoint API, rather than a finite
non-symmetric matrix. -/
theorem no_essential_selfadjointness_from_inverse_boundary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hker : A.ker=⊥) (hclose : A.IsClosable)
    (b p : H)
    (hcross : ∀ g : A.inverse.domain, ⟪(g:H),p⟫_ℂ=⟪A.inverse g,b⟫_ℂ)
    (hnegative : (⟪b,p⟫_ℂ).im<0) :
    ¬ IsSelfAdjoint A.closure := by
  intro hSA
  have hpair : ∀ u : A.domain,⟪b,(u:H)⟫_ℂ=⟪p,A u⟫_ℂ := by
    intro u
    have hg : A u∈A.inverse.domain := by
      rw [LinearPMap.inverse_domain]
      exact ⟨u,rfl⟩
    have he : A.inverse ⟨A u,hg⟩=(u:H) :=
      LinearPMap.inverse_apply_eq hker hg u.prop rfl
    have h := hcross ⟨A u,hg⟩
    change ⟪A u,p⟫_ℂ=⟪A.inverse ⟨A u,hg⟩,b⟫_ℂ at h
    rw [he] at h
    rw [← inner_conj_symm b (u:H),← h,inner_conj_symm]
  let S : Set (H×H) := {v | ⟪b,v.1⟫_ℂ=⟪p,v.2⟫_ℂ}
  have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : (A.graph : Set (H×H))⊆S := by
    intro v hv
    obtain ⟨u,hu,hv'⟩ := A.mem_graph_iff.mp hv
    change ⟪b,v.1⟫_ℂ=⟪p,v.2⟫_ℂ
    rw [← hu,← hv']
    exact hpair u
  have hcl : (A.closure.graph:Set (H×H))⊆S := by
    rw [← hclose.graph_closure_eq_closure_graph]
    exact closure_minimal hsub hS
  have hpair' : ∀ u : A.closure.domain,⟪b,(u:H)⟫_ℂ=⟪p,A.closure u⟫_ℂ :=
    fun u => hcl (A.closure.mem_graph u)
  have hp : p∈A.closure.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists p ⟨b,hpair'⟩
  have he := LinearPMap.adjoint_apply_eq hSA.dense_domain ⟨p,hp⟩ hpair'
  have hself : A.closure.adjoint=A.closure := LinearPMap.isSelfAdjoint_def.mp hSA
  have hp' : p∈A.closure.domain := by rwa [hself] at hp
  have hb : A.closure ⟨p,hp'⟩=b := by
    have hg := A.closure.adjoint.mem_graph ⟨p,hp⟩
    change (p,A.closure.adjoint ⟨p,hp⟩)∈A.closure.adjoint.graph at hg
    rw [he,hself] at hg
    obtain ⟨v,hv,hval⟩ := A.closure.mem_graph_iff.mp hg
    have hsub : v=⟨p,hp'⟩ := Subtype.ext hv
    rw [← hsub]
    exact hval
  have hReal := hpair' ⟨p,hp'⟩
  rw [hb] at hReal
  have hconj : (starRingEnd ℂ) (⟪b,p⟫_ℂ)=⟪b,p⟫_ℂ := by rw [inner_conj_symm,← hReal]
  have hzero : (⟪b,p⟫_ℂ).im=0 := Complex.conj_eq_iff_im.mp hconj
  linarith

/-- Original literal odd operator non-ESA from the previously derived
finite inverse output's actual strict boundary and full cross-domain
compatibility. No finite dimensional extension is substituted. -/
theorem actual_literal_odd_nonESA (A : Geo →ₗ.[ℂ] Geo)
    (hker : A.ker=⊥) (hclose : A.IsClosable)
    (c : ℝ) (hc : 0<c) (d : ℕ→ℂ) (hd : Summable (fun n=>‖d n‖)) (hds : Summable d)
    (h z b raw m0 : Geo)
    (hh : ∀ n,h n=physicalInverse d n) (hz : ∀ n,z n=Lambda c (physicalInverse d) n)
    (hraw : ⟪b,raw⟫_ℂ =
      ⟪z,h⟫_ℂ-Complex.I*(Real.sqrt c:ℂ)*(starRingEnd ℂ) (oddCharge d)*h 1)
    (hM : ⟪m0,b⟫_ℂ=totalCharge d) (hL : oddCharge d≠0)
    (hcross : ∀ g : A.inverse.domain,∃ hfirst : ℂ,
      ⟪(g:Geo),raw⟫_ℂ=⟪A.inverse g,b⟫_ℂ-
        Complex.I*(Real.sqrt c:ℂ)*oddCharge d*(starRingEnd ℂ) hfirst ∧
      ⟪m0,(g:Geo)⟫_ℂ= -hfirst) :
    ¬ IsSelfAdjoint A.closure := by
  apply no_essential_selfadjointness_from_inverse_boundary A hker hclose b (corrected c d raw m0)
  · intro g
    obtain ⟨hfirst,hr,hm⟩ := hcross g
    exact actual_inverse_cross_correction c d (g:Geo) (A.inverse g) b raw m0 hfirst hr hm
  · rw [actual_dissipative_boundary c d hd hds h z b raw m0 hh hz hraw hM]
    have hp : 0<Real.sqrt c*‖oddCharge d‖^2 := mul_pos (Real.sqrt_pos.2 hc)
      (sq_pos_of_pos (norm_pos_iff.mpr hL))
    linarith

#print axioms actual_dissipative_boundary
#print axioms actual_inverse_cross_correction
#print axioms no_essential_selfadjointness_from_inverse_boundary
#print axioms actual_literal_odd_nonESA
end LQG.Phenomenology.HybridMSOriginalOddBoundaryOperatorRepair
