import LQG.Canonical.SingleLoopSelfAdjoint
import LQG.Kinematics.SpinFourier
/-! The infinite Hilbert basis used by Eq. (37) of arXiv:1904.07046
is built from genuine gauge-invariant SU(2) Wilson characters of one
Haar loop. Strictly positive-spin sector = closure of the span of
all j = 1/2, 1, ...; spin zero is an independent invariant state. -/
namespace LQG.Canonical.SingleLoop.CharacterSpace
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open scoped InnerProductSpace
abbrev Space:=Lp ℂ 2 H
def chiC(n:ℕ):C(SU2,ℂ):=⟨Spin.character n,(Spin.Dc n).matrix_trace⟩
def chi(n:ℕ):Space:=ContinuousMap.toLp 2 H ℂ (chiC n)
theorem chi_inner (m n:ℕ):inner ℂ (chi m) (chi n)=if m=n then 1 else 0:=by
  rw [L2.inner_def]
  calc
    _ = ∫g:SU2,Spin.character n g*star (Spin.character m g) ∂H:=by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (chiC m),
        ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (chiC n)] with g gm gn
      change inner ℂ (chi m g) (chi n g)=_
      change chi m g=Spin.character m g at gm
      change chi n g=Spin.character n g at gn
      rw [gm,gn,RCLike.inner_apply];rfl
    _ = _:=by
      rw [Spin.character_orthonormal];by_cases h:n=m
      · subst n;rfl
      · rw [if_neg h,if_neg (Ne.symm h)]
def rotated(n:ℕ):Space:=(-Complex.I)^n •chi (n+1)
theorem rotated_orth:Orthonormal ℂ rotated:=by
  classical
  rw [orthonormal_iff_ite];intro m n
  rw [rotated,rotated,inner_smul_left,inner_smul_right,chi_inner]
  by_cases h:m=n
  · subst n;simp only [if_pos rfl,ite_true,mul_one]
    have e:star ((-Complex.I)^m)*(-Complex.I)^m=1:=by
      simp only [star_pow,←mul_pow,star_neg,Complex.star_def,Complex.conj_I,neg_neg,
        mul_neg,Complex.I_mul_I,one_pow]
    simpa only [Complex.star_def,mul_comm] using e
  · simp [h]
def sector:Submodule ℂ Space:=(Submodule.span ℂ (Set.range rotated)).topologicalClosure
instance:CompleteSpace sector:=(Submodule.span ℂ (Set.range rotated)).isClosed_topologicalClosure.completeSpace_coe
def mode(n:ℕ):sector:=⟨rotated n,(Submodule.span ℂ (Set.range rotated)).le_topologicalClosure (Submodule.subset_span ⟨n,rfl⟩)⟩
theorem orth:Orthonormal ℂ mode:=by
  classical
  rw [orthonormal_iff_ite];intro i j
  exact orthonormal_iff_ite.mp rotated_orth i j
theorem total:(Submodule.span ℂ (Set.range mode))ᗮ=⊥:=by
  refine (Submodule.eq_bot_iff _).mpr ?_
  intro x hx
  let L:Space→L[ℂ]ℂ:=innerSL ℂ (x:Space)
  have inc:Submodule.span ℂ (Set.range rotated)≤L.ker:=by
    apply Submodule.span_le.mpr;rintro _ ⟨n,rfl⟩
    exact inner_eq_zero_symm.mp (hx (mode n) (Submodule.subset_span ⟨n,rfl⟩))
  have sec:sector≤L.ker:=(Submodule.span ℂ (Set.range rotated)).topologicalClosure_minimal inc L.isClosed_ker
  have h:inner ℂ (x:Space) (x:Space)=0:=sec x.property
  exact Subtype.ext (inner_self_eq_zero.mp h)
def basis:HilbertBasis ℕ ℂ sector:=HilbertBasis.mkOfOrthogonalEqBot orth total
@[simp] theorem basis_apply(n:ℕ):basis n=mode n:=by rw [basis,HilbertBasis.coe_mkOfOrthogonalEqBot]
theorem zero_decouples(n:ℕ):inner ℂ (chi 0) ((basis n:sector):Space)=0:=by
  rw [basis_apply];change inner ℂ (chi 0) ((-Complex.I)^n •chi (n+1))=_
  rw [inner_smul_right,chi_inner];simp
theorem selfAdjoint:IsSelfAdjoint (Maximal.op basis):=Maximal.selfAdjoint basis
theorem finite_adjoint:(Maximal.finitePart basis).adjoint=Maximal.op basis:=Maximal.finite_adjoint basis
#print axioms total
#print axioms selfAdjoint
#print axioms finite_adjoint
end
end LQG.Canonical.SingleLoop.CharacterSpace
