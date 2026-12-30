import LQG.Geometry.VertexAreaAdmissible

namespace LQG.Geometry.VertexAreaExactSupport
noncomputable section
open Matrix Finset Complex
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.VertexAreaGeneral (Side area)
open LQG.Geometry.VertexSideSpectrum
open LQG.Geometry.VertexJointAreaSpectrum
open LQG.Geometry.VertexPartitionTensor (tensor3_mul tensor3_entry)
open LQG.Geometry.VertexPartitionProjectors (joint_tensor)
open LQG.Geometry.HighValenceMeasuredSpin (spin_orth)
open LQG.Geometry.VertexJointGaussRank (joint_idem)
open LQG.Geometry.VertexAreaAdmissible
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem joint_product (n:ι→ℕ) (sides:ι→Side) (u u':SideTop n sides .up) (d d':SideTop n sides .down) (t t':SideTop n sides .tangent) : joint n sides u d t*joint n sides u' d' t' = if u=u' ∧ d=d' ∧ t=t' then joint n sides u d t else 0 := by
  by_cases hu:u=u'
  · subst u'
    by_cases hd:d=d'
    · subst d'
      by_cases ht:t=t'
      · subst t';simp only [true_and,if_pos rfl,and_self];exact joint_idem n sides u d t
      · simp only [true_and,if_neg ht]
        simp only [joint_tensor,tensor3_mul]
        rw [spin_orth (sideColor n sides .tangent) (fun h=>ht (Fin.ext h))]
        ext p q;simp [tensor3_entry]
    · simp only [true_and,hd,false_and,if_false]
      simp only [joint_tensor,tensor3_mul]
      rw [spin_orth (sideColor n sides .down) (fun h=>hd (Fin.ext h))]
      ext p q;simp [tensor3_entry]
  · simp only [hu,false_and,if_false]
    simp only [joint_tensor,tensor3_mul]
    rw [spin_orth (sideColor n sides .up) (fun h=>hu (Fin.ext h))]
    ext p q;simp [tensor3_entry]

theorem joint_extract (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) (v:SpinBasis n→ℂ)
    (f:SideTop n sides .up→SideTop n sides .down→SideTop n sides .tangent→ℂ) :
    joint n sides u d t*ᵥ(∑u',∑d',∑t',f u' d' t' •(joint n sides u' d' t'*ᵥv))=f u d t •(joint n sides u d t*ᵥv) := by
  simp only [mulVec_sum,Matrix.mulVec_smul,mulVec_mulVec,joint_product]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ ht;simp [ht.symm]
      · simp
    · intro d' _ hd;apply sum_eq_zero;intro t' _;simp [hd.symm]
    · simp
  · intro u' _ hu;apply sum_eq_zero;intro d' _;apply sum_eq_zero;intro t' _;simp [hu.symm]
  · simp

theorem nonzero_component (n:ι→ℕ) (sides:ι→Side) (v:SpinBasis n→ℂ) (hn:v≠0) : ∃u:SideTop n sides .up,∃d:SideTop n sides .down,∃t:SideTop n sides .tangent,joint n sides u d t*ᵥv≠0 := by
  by_contra h
  push_neg at h
  have hh:=congrArg (fun A=>A*ᵥv) (joint_sum n sides)
  simp only [sum_mulVec,one_mulVec,h,sum_const_zero] at hh
  exact hn hh.symm

theorem exact_area_support (κ lam:ℝ) (n:ι→ℕ) (sides:ι→Side) :
    (∃v:SpinBasis n→ℂ,v≠0 ∧ gauss (geomLegs n) v ∧ area κ n sides*ᵥv=(lam:ℂ) •v) ↔
    ∃u:SideTop n sides .up,∃d:SideTop n sides .down,∃t:SideTop n sides .tangent,admissibleSector n sides u d t ∧ lam=areaValue κ u d t := by
  constructor
  · rintro ⟨v,hn,hg,he⟩
    obtain ⟨u,d,t,hw⟩:=nonzero_component n sides v hn
    let w:=joint n sides u d t*ᵥv
    have hgauss : gauss (geomLegs n) w := joint_closed n sides u d t v hg
    have hj : joint n sides u d t*ᵥw=w := by unfold w;rw [mulVec_mulVec,joint_idem]
    have hadm := (realized_sector_iff n sides u d t).mp ⟨w,hw,hgauss,hj⟩
    refine ⟨u,d,t,hadm,?_⟩
    have hh : (lam:ℂ) •w=(areaValue κ u d t:ℂ) •w := by
      calc
        _=joint n sides u d t*ᵥ((lam:ℂ) •v) := (Matrix.mulVec_smul _ _ _).symm
        _=joint n sides u d t*ᵥ(area κ n sides*ᵥv) := by rw [he]
        _=joint n sides u d t*ᵥ(∑u':SideTop n sides .up,∑d':SideTop n sides .down,∑t':SideTop n sides .tangent,(areaValue κ u' d' t':ℂ) •(joint n sides u' d' t'*ᵥv)) := by rw [actual_area_resolution κ n sides v hg]
        _=_ := joint_extract n sides u d t v (fun u' d' t'=>(areaValue κ u' d' t':ℂ))
    exact_mod_cast (smul_left_injective ℂ hw hh)
  · rintro ⟨u,d,t,hadm,rfl⟩
    obtain ⟨v,hn,hg,_,ha⟩:=attained_area κ n sides u d t hadm
    exact ⟨v,hn,hg,ha⟩

#print axioms joint_product
#print axioms exact_area_support
end
end LQG.Geometry.VertexAreaExactSupport
