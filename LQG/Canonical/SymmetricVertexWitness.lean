import LQG.Canonical.FirstLayerAdjoint
import LQG.Canonical.VarVertexNorm
/-! A particular normalized physical four-spin state witnesses the finite
domain/sign issue; the test does not posit a normalized Gauss tensor.
The origin is the graph-preserving diagonal, hence the conclusion is
independent of any child-to-child entries. -/
namespace LQG.Canonical.SpecialLoop
noncomputable section
open Matrix Finset LQG.Geometry.HalfSpinActual LQG.Geometry.ALFinite
open LQG.Canonical.WedgeDynamics (leg)
open LQG.Canonical.VarTetra.VertexNorm (mag normalize convention preserves_gauss)
open LQG.Canonical.CoarseTetra (S physical)
open LQG.Geometry.HalfSpinAngles (S_nonzero)
open scoped ComplexOrder
def witness:B→ℂ:=(1/2:ℂ) •normalize S
theorem self_weight (v:B→ℂ):star v ⬝ᵥv=(mag v:ℂ):=by
  simp only [dotProduct,mag,Pi.star_apply,Complex.sq_norm,Complex.ofReal_sum,Complex.star_def,
    Complex.normSq_eq_conj_mul_self]
theorem valid_witness:gauss leg witness ∧ star witness ⬝ᵥwitness=1:=by
  constructor
  · intro a;unfold witness;rw [mulVec_smul,preserves_gauss leg physical.1 a,smul_zero]
  · rw [witness,rescale_pair,self_weight,convention S_nonzero];norm_num [map_ofNat]
theorem first_child_norm (κ:ℝ) (v w:B→ℂ) (hw:gauss leg w):
    star (Cmat κ*ᵥv) ⬝ᵥ(Cmat κ*ᵥw)=(12*κ^2:ℝ)*(star v ⬝ᵥw):=by
  change (∑r:Child,star ((Cmat κ*ᵥv) r)*((Cmat κ*ᵥw) r))=_
  rw [Fintype.sum_prod_type]
  have eq(s:Label):(∑p:B,star ((Cmat κ*ᵥv) (s,p))*((Cmat κ*ᵥw) (s,p)))=
      (4*κ^2:ℝ)*(star (hands (wi s.1) (wj s.1) s.2*ᵥv) ⬝ᵥ(hands (wi s.1) (wj s.1) s.2*ᵥw)):=by
    simp only [born,dotProduct,Pi.star_apply,Finset.mul_sum]
    apply sum_congr rfl;intro p _
    push_cast;simp only [star_mul,Complex.star_def,Complex.conj_ofReal,map_ofNat];ring
  simp only [eq,←Finset.mul_sum,six_gram v w hw];push_cast;ring
theorem symmetric_two_moments (β κ₁ κ₂ c:ℝ) (Q:Mat Child):
    let y:=sym β κ₁ κ₂ c Q*ᵥseed witness
    star (seed witness) ⬝ᵥy=(2*rayleigh β κ₂ c:ℝ) ∧
    star y ⬝ᵥy=((2*rayleigh β κ₂ c)^2+12*κ₁^2:ℝ):=by
  obtain ⟨hw,hu⟩:=valid_witness
  dsimp only;constructor
  · exact symmetric_first_moment _ _ _ _ _ _ hw hu
  · rw [symmetric_seed _ _ _ _ _ _ hw,Function.star_sumElim,sumElim_dotProduct_sumElim,
        rescale_pair,first_child_norm _ _ _ hw,hu]
    push_cast;simp only [star_mul,Complex.star_def,Complex.conj_ofReal,map_ofNat];ring
theorem no_full_positive_root (β κ₁ κ₂:ℝ) (hp:0<κ₂) (c:ℕ) (hc:9≤c) (Q:Mat Child):
    ¬∃P:Mat (B⊕Child),P.IsHermitian ∧ P*P=sym β κ₁ κ₂ c Q:=by
  rintro ⟨P,hP,hs⟩
  have h:=Matrix.posSemidef_conjTranspose_mul_self P
  rw [hP.eq,hs] at h
  exact not_positive_on_all_states _ _ _ hp _ hc _ _ valid_witness.1 valid_witness.2 h
#print axioms valid_witness
#print axioms symmetric_two_moments
#print axioms no_full_positive_root
end
end LQG.Canonical.SpecialLoop
