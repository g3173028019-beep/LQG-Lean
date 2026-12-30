import LQG.Geometry.HighValenceMeasuredSpin
import LQG.Geometry.LegSubsetLift
import LQG.Geometry.VertexAreaGeneral

namespace LQG.Geometry.VertexSideSpectrum
noncomputable section
open Matrix Finset Complex
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir (cas dot)
open LQG.Geometry.VertexGaugeFlow (total)
open LQG.Geometry.VertexAreaGeneral (Side group group_herm)
open LQG.Geometry.LegSubsetLift
open LQG.Geometry.HighValenceCasimir (totalCas casValue)
open LQG.Geometry.HighValenceMeasuredSpin
open LQG.Geometry.HighValenceChannelCount (Top)
open LQG.Geometry.PauliGrasp (Axis)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem lift_sum {τ:Type} [DecidableEq τ] (n:ι→ℕ) (s:Finset ι) (t:Finset τ) (f:τ→Mat (SpinBasis (selectedColor n s))) :
    lift n s (∑k∈t,f k)=∑k∈t,lift n s (f k) := by
  induction t using Finset.induction_on with
  | empty => ext p q;simp [lift_entry]
  | insert a t ha ih => rw [sum_insert ha,sum_insert ha,lift_add,ih]

def sideSet (sides:ι→Side) (s:Side) : Finset ι := univ.filter (fun i=>sides i=s)
abbrev sideColor (n:ι→ℕ) (sides:ι→Side) (s:Side) := selectedColor n (sideSet sides s)
abbrev SideTop (n:ι→ℕ) (sides:ι→Side) (s:Side) := Top (sideColor n sides s)

theorem group_lift (n:ι→ℕ) (sides:ι→Side) (s:Side) (a:Axis) : group n sides s a=lift n (sideSet sides s) (total (sideColor n sides s) a) := by
  unfold total
  rw [lift_sum]
  have h (i:Selected (sideSet sides s)) : lift n (sideSet sides s) (geomLegs (sideColor n sides s) i a)=geomLegs n i.val a := by
    exact lift_place n (sideSet sides s) i (LQG.Geometry.SpinParity.localSpin (n i.val) a)
  simp_rw [h]
  change (∑i∈sideSet sides s,geomLegs n i a) = ∑i:Selected (sideSet sides s),geomLegs n i.val a
  exact (Finset.sum_coe_sort (sideSet sides s) (fun i=>geomLegs n i a)).symm

def groupCas (n:ι→ℕ) (sides:ι→Side) (s:Side) := cas (group n sides s)

theorem groupCas_lift (n:ι→ℕ) (sides:ι→Side) (s:Side) : groupCas n sides s=lift n (sideSet sides s) (totalCas (sideColor n sides s)) := by
  unfold groupCas totalCas cas dot
  simp only [group_lift,←lift_mul,←lift_add]

def sideProjector (n:ι→ℕ) (sides:ι→Side) (s:Side) (c:ℕ) : Mat (SpinBasis n) := lift n (sideSet sides s) (spinProjector (sideColor n sides s) c)

theorem side_casimir (n:ι→ℕ) (sides:ι→Side) (s:Side) (c:ℕ) : groupCas n sides s*sideProjector n sides s c=(casReal c:ℂ) •sideProjector n sides s c := by
  rw [groupCas_lift,sideProjector,←lift_mul,spin_casimir,casReal_cast,lift_smul]

theorem side_sum (n:ι→ℕ) (sides:ι→Side) (s:Side) : (∑c:SideTop n sides s,sideProjector n sides s c)=1 := by
  unfold sideProjector
  rw [←lift_sum,spin_sum,lift_one]

theorem groupCas_herm (n:ι→ℕ) (sides:ι→Side) (s:Side) : (groupCas n sides s).IsHermitian := by unfold groupCas cas dot Matrix.IsHermitian;simp only [conjTranspose_add,conjTranspose_mul,group_herm]

theorem side_cfc_resolution (n:ι→ℕ) (sides:ι→Side) (s:Side) (f:ℝ→ℝ) : cfc f (groupCas n sides s)=∑c:SideTop n sides s,(f (casReal c):ℂ) •sideProjector n sides s c := by
  let A:=groupCas n sides s
  let hA:=groupCas_herm n sides s
  rw [hA.cfc_eq]
  have he (c:SideTop n sides s) (v:SpinBasis n→ℂ) : A*ᵥ(sideProjector n sides s c*ᵥv)=(casReal c:ℂ) •(sideProjector n sides s c*ᵥv) := by
    rw [mulVec_mulVec];change (groupCas n sides s*sideProjector n sides s c)*ᵥv=_;rw [side_casimir,smul_mulVec]
  have h (c:SideTop n sides s) : hA.cfc f*sideProjector n sides s c=(f (casReal c):ℂ) •sideProjector n sides s c := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [←mulVec_mulVec,smul_mulVec]
    exact LQG.Geometry.ALVolumeSpectral.function_on_eigen A hA f _ _ (he c v)
  calc
    _=hA.cfc f*∑c:SideTop n sides s,sideProjector n sides s c := by rw [side_sum,mul_one]
    _=∑c:SideTop n sides s,hA.cfc f*sideProjector n sides s c := by rw [mul_sum]
    _=_ := by simp only [h]

theorem side_is_cfc (n:ι→ℕ) (sides:ι→Side) (s:Side) (c:SideTop n sides s) :
    sideProjector n sides s c=cfc (fun x:ℝ=>if x=casReal c then 1 else 0) (groupCas n sides s) := by
  rw [side_cfc_resolution]
  symm
  have h (d:SideTop n sides s) : casReal d=casReal c ↔ d=c := ⟨fun hh=>Fin.ext (casReal_injective hh),fun hh=>congrArg (fun z:SideTop n sides s=>casReal z) hh⟩
  simp_rw [h]
  rw [sum_eq_single c]
  · simp
  · intro d _ hd;simp [hd]
  · simp

#print axioms group_lift
#print axioms side_sum
#print axioms side_cfc_resolution
#print axioms side_is_cfc
end
end LQG.Geometry.VertexSideSpectrum
