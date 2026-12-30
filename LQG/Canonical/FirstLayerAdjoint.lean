import LQG.Canonical.AALMQuantumMoments
/-! On the finite span of the old magnetic coefficients and the 18
orthogonal one-loop modes on the chosen Haar refinement, the Euclidean
creation row has an actual matrix adjoint. No postulate of symmetry of
the Lorentzian factor: it follows from its real one-wedge expression.
An arbitrary operator in the higher child block cannot affect this
symmetric first column or its vacuum quadratic form. -/
namespace LQG.Canonical.SpecialLoop
noncomputable section
open Matrix Finset LQG.Geometry.HalfSpinActual LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir
open LQG.Canonical.WedgeDynamics
open scoped ComplexOrder
theorem affine_wedge (c:ℝ) (i j:Fin 4) (hi:i≠j):
    wedge c i j=(((antisym c+3*symmVal c)/4:ℝ):ℂ) •(1:Mat B)+
      ((symmVal c-antisym c:ℝ):ℂ) •D i j:=by
  apply Matrix.ext_iff_mulVec.mpr;intro w
  rw [resolve c i j hi,(sector_affine w i j hi).1,(sector_affine w i j hi).2]
  funext p;simp [Matrix.add_mulVec,smul_mulVec,smul_sub,smul_add];ring
theorem wedge_hermitian (c:ℝ) (i j:Fin 4) (hi:i≠j):(wedge c i j)ᴴ=wedge c i j:=by
  have h(a): (leg i a*leg j a)ᴴ=leg i a*leg j a:=by
    rw [conjTranspose_mul,legs_herm,legs_herm,legs_commute n j i hi.symm]
  have d:(D i j)ᴴ=D i j:=by simp only [D,dot,conjTranspose_add,h]
  rw [affine_wedge c i j hi];simp [d]
theorem lorentz_hermitian (β κ₂ c:ℝ):(diagonalBlock β κ₂ c)ᴴ=diagonalBlock β κ₂ c:=by
  have h:(operator c)ᴴ=operator c:=by
    unfold operator;simp only [conjTranspose_sum]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j hj
    exact wedge_hermitian _ _ _ (mem_erase.mp hj).1.symm
  simp [diagonalBlock,h]
abbrev Child:=Label×B
def Cmat (κ₁:ℝ):Matrix Child B ℂ:=fun r s=>2*(κ₁:ℂ)*hands (wi r.1.1) (wj r.1.1) r.1.2 r.2 s
def seed (v:B→ℂ):B⊕Child→ℂ:=Sum.elim v 0
def trunc (β κ₁ κ₂ c:ℝ) (Q:Mat Child):Mat (B⊕Child):=
  fromBlocks (diagonalBlock β κ₂ c) 0 (Cmat κ₁) Q
def sym (β κ₁ κ₂ c:ℝ) (Q:Mat Child):Mat (B⊕Child):=trunc β κ₁ κ₂ c Q+(trunc β κ₁ κ₂ c Q)ᴴ
theorem blocks (β κ₁ κ₂ c:ℝ) (Q:Mat Child):sym β κ₁ κ₂ c Q=
    fromBlocks (diagonalBlock β κ₂ c+diagonalBlock β κ₂ c) (Cmat κ₁)ᴴ (Cmat κ₁) (Q+Qᴴ):=by
  simp only [sym,trunc,fromBlocks_conjTranspose,fromBlocks_add,lorentz_hermitian,
    conjTranspose_zero,zero_add,add_zero]
theorem born (κ₁:ℝ) (w:B→ℂ) (r:Child):
    (Cmat κ₁*ᵥw) r=2*(κ₁:ℂ)*(hands (wi r.1.1) (wj r.1.1) r.1.2*ᵥw) r.2:=by
  simp only [mulVec,dotProduct,Cmat,Finset.mul_sum];apply sum_congr rfl;intro q _;ring
theorem symmetric_seed (β κ₁ κ₂ c:ℝ) (Q:Mat Child) (w:B→ℂ) (hw:gauss leg w):
    sym β κ₁ κ₂ c Q*ᵥseed w=
      Sum.elim (((2*rayleigh β κ₂ c:ℝ):ℂ) •w) (Cmat κ₁*ᵥw):=by
  rw [blocks,seed,fromBlocks_mulVec]
  change Sum.elim (((diagonalBlock β κ₂ c+diagonalBlock β κ₂ c)*ᵥw)+(Cmat κ₁)ᴴ*ᵥ0)
    ((Cmat κ₁)*ᵥw+(Q+Qᴴ)*ᵥ0)=_
  rw [mulVec_zero,mulVec_zero,add_zero,add_zero,add_mulVec,diagonal_actual _ _ _ _ hw,←add_smul]
  push_cast;rw [two_mul]
theorem symmetric_first_moment (β κ₁ κ₂ c:ℝ) (Q:Mat Child) (w:B→ℂ) (hw:gauss leg w)
    (u:star w ⬝ᵥw=1):star (seed w) ⬝ᵥ (sym β κ₁ κ₂ c Q*ᵥ seed w)=((2*rayleigh β κ₂ c:ℝ):ℂ):=by
  rw [symmetric_seed _ _ _ _ _ _ hw,seed,Function.star_sumElim,sumElim_dotProduct_sumElim]
  simp [dotProduct_smul,u]
theorem not_positive_on_all_states (β κ₁ κ₂:ℝ) (hp:0<κ₂) (c:ℕ) (hc:9≤c) (Q:Mat Child)
    (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1):¬(sym β κ₁ κ₂ c Q).PosSemidef:=by
  intro h
  have t:=RCLike.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (seed w)) |>.1
  rw [symmetric_first_moment _ _ _ _ _ _ hw u] at t
  have hneg:rayleigh β κ₂ c<0:=
    mul_neg_of_pos_of_neg (by unfold rweight;positivity) ((incidence_sign c (by omega)).2.mpr hc)
  exact (not_le_of_gt (mul_neg_of_pos_of_neg (by norm_num) hneg)) t
#print axioms lorentz_hermitian
#print axioms symmetric_seed
#print axioms symmetric_first_moment
#print axioms not_positive_on_all_states
end
end LQG.Canonical.SpecialLoop
