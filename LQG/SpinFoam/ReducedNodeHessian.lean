import LQG.SpinFoam.AngularHessianBlock

/-! Elimination of ten coupled CP¹ projective perturbations at the
positive Lorentzian 5:2 Regge saddle. The full 44-dimensional local
Hessian factors into the 20-dimensional angular block and an invertible
24-dimensional Schur complement on the four actual SL₂(C) node frames.
This Schur complement, not the group-group block alone, enters stationary
phase after angular integration. Coordinates need not be orthonormal. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Finset Matrix Module
open scoped BigOperators Matrix
noncomputable section
variable {ι κ:Type*}[Fintype ι][Fintype κ][DecidableEq ι][DecidableEq κ]
def gg(γ:ℝ)(b:Basis ι ℝ GroupDom):Matrix ι ι ℂ:=fun i j=>hessian (vertexLog γ) (b j,0) (b i,0)
def gp(γ:ℝ)(b:Basis ι ℝ GroupDom)(c:Basis κ ℝ SpinDom):Matrix ι κ ℂ:=fun i j=>hessian (vertexLog γ) (0,c j) (b i,0)
def pg(γ:ℝ)(b:Basis ι ℝ GroupDom)(c:Basis κ ℝ SpinDom):Matrix κ ι ℂ:=fun i j=>hessian (vertexLog γ) (b j,0) (0,c i)
def pp(γ:ℝ)(c:Basis κ ℝ SpinDom):Matrix κ κ ℂ:=hessMatrix (spinH γ) c
def reducedNode(γ:ℝ)(b:Basis ι ℝ GroupDom)(c:Basis κ ℝ SpinDom):Matrix ι ι ℂ:=gg γ b-gp γ b c*(pp γ c)⁻¹*pg γ b c
def stationaryAngular(γ:ℝ)(b:Basis ι ℝ GroupDom)(c:Basis κ ℝ SpinDom)(x:ι→ℂ):κ→ℂ:=
   - ((pp γ c)⁻¹ *ᵥ (pg γ b c *ᵥ x))

theorem hessian_blocks(γ:ℝ)(b:Basis ι ℝ GroupDom)(c:Basis κ ℝ SpinDom):
    hessMatrix (hessian (vertexLog γ)) (b.prod c)=Matrix.fromBlocks (gg γ b) (gp γ b c) (pg γ b c) (pp γ c):=by
  ext i j;cases i <;>cases j <;>
    simp [hessMatrix,Basis.prod_apply,gg,gp,pg,pp,spinH,spinIn]

theorem eliminate_angular(γ:ℝ)(b:Basis ι ℝ GroupDom)(c:Basis κ ℝ SpinDom)(x:ι→ℂ)(y:κ→ℂ):
  pg γ b c *ᵥ x+pp γ c *ᵥ y=0 ↔ y=stationaryAngular γ b c x:=by
  let D:=pp γ c;let C:=pg γ b c
  have unit:IsUnit D:=spin_block_unit γ c
  have detU:=D.isUnit_iff_isUnit_det.mp unit
  change C *ᵥ x+D *ᵥ y=0 ↔ y= -(D⁻¹ *ᵥ (C *ᵥ x))
  constructor
  · intro h
    have hy:D *ᵥ y= -(C *ᵥ x):=by rw [add_comm] at h;exact eq_neg_of_add_eq_zero_left h
    have q:=congrArg (fun z=>D⁻¹ *ᵥ z) hy
    rwa [mulVec_mulVec,D.nonsing_inv_mul detU,one_mulVec,mulVec_neg] at q
  · intro h;rw [h,mulVec_neg,mulVec_mulVec,D.mul_nonsing_inv detU,one_mulVec,add_neg_cancel]

theorem group_after_elimination(γ:ℝ)(b:Basis ι ℝ GroupDom)(c:Basis κ ℝ SpinDom)(x:ι→ℂ):
   gg γ b *ᵥ x+gp γ b c *ᵥ stationaryAngular γ b c x=reducedNode γ b c *ᵥ x:=by
  simp only [stationaryAngular,reducedNode,mulVec_neg,sub_mulVec,mulVec_mulVec,sub_eq_add_neg,add_mulVec,neg_mulVec,Matrix.mul_assoc]
theorem reduced_det_identity(γ:ℝ)(b:Basis ι ℝ GroupDom)(c:Basis κ ℝ SpinDom):
   (hessMatrix (hessian (vertexLog γ)) (b.prod c)).det=(pp γ c).det*(reducedNode γ b c).det:=by
  letI :Invertible (pp γ c):=(spin_block_unit γ c).nonempty_invertible.some
  rw [hessian_blocks,Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv];rfl

theorem reduced_node_nondegenerate(γ:ℝ)(b:Basis ι ℝ GroupDom)(c:Basis κ ℝ SpinDom):
   (reducedNode γ b c).det≠0:=by
  intro bad;have H:=full_determinant γ (b.prod c)
  apply H;rw [reduced_det_identity,bad,mul_zero]

#print axioms eliminate_angular
#print axioms reduced_det_identity
#print axioms reduced_node_nondegenerate
end
end LQG.SpinFoam.GroupHessian
