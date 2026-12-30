import LQG.Geometry.VertexSideSpectrum
import LQG.Geometry.WedgeFlux

namespace LQG.Geometry.VertexJointAreaSpectrum
noncomputable section
open Matrix Finset Complex
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ALGauss
open LQG.Geometry.GeneralGraspCasimir (cas dot)
open LQG.Geometry.VertexAreaGeneral
open LQG.Geometry.VertexSideSpectrum
open LQG.Geometry.HighValenceMeasuredSpin (casReal)
open LQG.Geometry.PauliGrasp (Axis)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem groupCas_total (n:ι→ℕ) (sides:ι→Side) (s:Side) (a:Axis) : Commute (groupCas n sides s) (∑k,geomLegs n k a) := by
  let G (b:Axis) := ∑k,geomLegs n k b
  have h:=LQG.Geometry.WedgeFlux.dot_invariant (group n sides s) (group n sides s) G (group_rot n sides s) (group_rot n sides s) a
  exact (sub_eq_zero.mp h).symm

theorem groupCas_cross (n:ι→ℕ) (sides:ι→Side) (s t:Side) (hne:s≠t) : Commute (groupCas n sides s) (groupCas n sides t) := by
  have h (a b:Axis) : Commute (group n sides s a) (group n sides t b) := group_commute n sides s t hne a b
  have hA (a:Axis) : Commute (group n sides s a) (groupCas n sides t) :=
    (((h a .x).mul_right (h a .x)).add_right ((h a .y).mul_right (h a .y))).add_right ((h a .z).mul_right (h a .z))
  exact (((hA .x).mul_left (hA .x)).add_left ((hA .y).mul_left (hA .y))).add_left ((hA .z).mul_left (hA .z))

theorem side_total (n:ι→ℕ) (sides:ι→Side) (s:Side) (c:SideTop n sides s) (a:Axis) : Commute (sideProjector n sides s c) (∑k,geomLegs n k a) := by
  rw [side_is_cfc]
  exact (groupCas_total n sides s a).cfc_real _

theorem side_closed (n:ι→ℕ) (sides:ι→Side) (s:Side) (c:SideTop n sides s) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) : gauss (geomLegs n) (sideProjector n sides s c*ᵥv) := by
  intro a
  rw [mulVec_mulVec,←(side_total n sides s c a).eq,←mulVec_mulVec,hv a,mulVec_zero]

theorem group_side_cross (n:ι→ℕ) (sides:ι→Side) (s t:Side) (hne:s≠t) (d:SideTop n sides t) : Commute (groupCas n sides s) (sideProjector n sides t d) := by
  rw [side_is_cfc]
  exact ((groupCas_cross n sides t s hne.symm).cfc_real _).symm

theorem side_cross (n:ι→ℕ) (sides:ι→Side) (s t:Side) (hne:s≠t) (c:SideTop n sides s) (d:SideTop n sides t) : Commute (sideProjector n sides s c) (sideProjector n sides t d) := by
  rw [side_is_cfc n sides s c]
  exact (group_side_cross n sides s t hne d).cfc_real _

def joint (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) : Mat (SpinBasis n) :=
  sideProjector n sides .up u*sideProjector n sides .down d*sideProjector n sides .tangent t

theorem joint_sum (n:ι→ℕ) (sides:ι→Side) :
    (∑u:SideTop n sides .up,∑d:SideTop n sides .down,∑t:SideTop n sides .tangent,joint n sides u d t)=1 := by
  unfold joint
  simp only [←Finset.mul_sum,side_sum,mul_one]

theorem joint_closed (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) : gauss (geomLegs n) (joint n sides u d t*ᵥv) := by
  unfold joint
  rw [←mulVec_mulVec,←mulVec_mulVec]
  exact side_closed _ _ _ _ _ (side_closed _ _ _ _ _ (side_closed _ _ _ _ _ hv))

theorem joint_up (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) : groupCas n sides .up*joint n sides u d t=(casReal u:ℂ) •joint n sides u d t := by
  unfold joint
  rw [←mul_assoc,←mul_assoc,side_casimir,smul_mul_assoc,smul_mul_assoc]

theorem joint_down (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) : groupCas n sides .down*joint n sides u d t=(casReal d:ℂ) •joint n sides u d t := by
  unfold joint
  rw [←mul_assoc,←mul_assoc,(group_side_cross n sides .down .up (by decide) u).eq,mul_assoc (sideProjector n sides .up u),side_casimir,mul_smul_comm,smul_mul_assoc]

theorem joint_tangent (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) : groupCas n sides .tangent*joint n sides u d t=(casReal t:ℂ) •joint n sides u d t := by
  unfold joint
  rw [←mul_assoc,←mul_assoc,(group_side_cross n sides .tangent .up (by decide) u).eq,mul_assoc (sideProjector n sides .up u),(group_side_cross n sides .tangent .down (by decide) d).eq]
  rw [Matrix.mul_assoc (sideProjector n sides .up u) (sideProjector n sides .down d*groupCas n sides .tangent) (sideProjector n sides .tangent t), Matrix.mul_assoc (sideProjector n sides .down d) (groupCas n sides .tangent) (sideProjector n sides .tangent t),side_casimir,mul_smul_comm,mul_smul_comm,←Matrix.mul_assoc]

def areaValue (κ:ℝ) (u d t:ℕ) : ℝ := κ/2*Real.sqrt (2*casReal u+2*casReal d-casReal t)

theorem area_joint (κ:ℝ) (n:ι→ℕ) (sides:ι→Side) (u:SideTop n sides .up) (d:SideTop n sides .down) (t:SideTop n sides .tangent) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    area κ n sides*ᵥ(joint n sides u d t*ᵥv)=(areaValue κ u d t:ℂ) •(joint n sides u d t*ᵥv) := by
  have hu : groupCas n sides .up*ᵥ(joint n sides u d t*ᵥv)=(casReal u:ℂ) •(joint n sides u d t*ᵥv) := by rw [mulVec_mulVec,joint_up,smul_mulVec]
  have hd : groupCas n sides .down*ᵥ(joint n sides u d t*ᵥv)=(casReal d:ℂ) •(joint n sides u d t*ᵥv) := by rw [mulVec_mulVec,joint_down,smul_mulVec]
  have ht : groupCas n sides .tangent*ᵥ(joint n sides u d t*ᵥv)=(casReal t:ℂ) •(joint n sides u d t*ᵥv) := by rw [mulVec_mulVec,joint_tangent,smul_mulVec]
  exact linked_area κ n sides _ (joint_closed n sides u d t v hv) _ _ _ hu hd ht

theorem actual_area_resolution (κ:ℝ) (n:ι→ℕ) (sides:ι→Side) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    area κ n sides*ᵥv=∑u:SideTop n sides .up,∑d:SideTop n sides .down,∑t:SideTop n sides .tangent,(areaValue κ u d t:ℂ) •(joint n sides u d t*ᵥv) := by
  calc
    _=area κ n sides*ᵥ((∑u:SideTop n sides .up,∑d:SideTop n sides .down,∑t:SideTop n sides .tangent,joint n sides u d t)*ᵥv) := by rw [joint_sum,one_mulVec]
    _=∑u:SideTop n sides .up,∑d:SideTop n sides .down,∑t:SideTop n sides .tangent,area κ n sides*ᵥ(joint n sides u d t*ᵥv) := by simp only [sum_mulVec,mulVec_sum]
    _=_ := by simp only [area_joint κ n sides _ _ _ v hv]

#print axioms side_closed
#print axioms joint_sum
#print axioms area_joint
#print axioms actual_area_resolution
end
end LQG.Geometry.VertexJointAreaSpectrum
