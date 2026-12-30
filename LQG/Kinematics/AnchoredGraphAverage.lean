import LQG.Kinematics.AnchoredLittleGroup
/-! Canonically normalized *finite* graph-symmetry sum equals the
orthogonal projector inside each actual finite Gauss intertwiner block.
The division is by the realized residual group, not by an assigned
combinatorial automorphism group or by the infinite ambient stabilizer. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
open PL MeasureTheory
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
theorem gauss_mul (F K:G) (x:SpinChart.fixed):gauss F (gauss K x)=gauss (F*K) x:=Subtype.ext (U_mul F K x.val)
theorem gauss_one (x:SpinChart.fixed):gauss 1 x=x:=Subtype.ext (U_one x.val)
abbrev Residue (n:Pin.Color):=↥(residual n).range
instance (n:Pin.Color):Fintype (Residue n):=Fintype.ofFinite _
def liftPerm (n:Pin.Color) (p:Residue n):Little n:=(residual n).rangeRestrict_surjective p |>.choose
theorem lift_eq (n:Pin.Color) (p:Residue n):residual n (liftPerm n p)=p.val:=congrArg Subtype.val ((residual n).rangeRestrict_surjective p).choose_spec
def size (n:Pin.Color):ℂ:=Fintype.card (Residue n)
theorem size_ne (n:Pin.Color):size n≠0:=by unfold size;exact_mod_cast (Fintype.card_pos (α:=Residue n)).ne'
def average (n:Pin.Color) (v:SpinChart.fixed):SpinChart.fixed:=(size n)⁻¹ • ∑p:Residue n,gauss (liftPerm n p).val v
theorem averaged_fixed (n:Pin.Color) (u:block n):average n u.val∈fixedBlock n:=by
  refine ⟨(block n).smul_mem _ ((block n).sum_mem (fun p _=>?_)),?_⟩
  · have e:=block_moves (liftPerm n p).val n u.property
    rw [show (liftPerm n p).val•n=n from (liftPerm n p).property] at e;exact e
  · intro A;unfold average;rw [map_smul,map_sum];apply congrArg
    let α:Residue n:=(residual n).rangeRestrict A
    have product (p:Residue n):gauss A.val (gauss (liftPerm n p).val u.val)=gauss (liftPerm n (α*p)).val u.val:=by
      rw [gauss_mul];apply residual_factors n (A*liftPerm n p) (liftPerm n (α*p)) _ u.val u.property
      rw [map_mul,lift_eq,lift_eq];rfl
    simp_rw [product];exact Equiv.sum_comp (Equiv.mulLeft α) (fun p=>gauss (liftPerm n p).val u.val)
theorem average_is_projector (n:Pin.Color) (u:block n):⟨average n u.val,averaged_fixed n u⟩=project n u.val:=by
  let w:fixedBlock n:=⟨average n u.val,averaged_fixed n u⟩
  have h:project n w.val=w:=(fixedBlock n).orthogonalProjectionOnto_mem_subspace_eq_self w
  change w=project n u.val;rw [←h]
  change project n ((size n)⁻¹ • ∑p:Residue n,gauss (liftPerm n p).val u.val)=_
  rw [map_smul,map_sum];simp_rw [projected_little];rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  change ((size n)⁻¹*size n) • project n u.val=_
  rw [inv_mul_cancel₀ (size_ne n),one_smul]
#print axioms averaged_fixed
#print axioms average_is_projector
end LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
