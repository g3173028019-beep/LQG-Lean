import LQG.Geometry.ActualAL
import LQG.Geometry.GeneralGraspCasimir
import LQG.Kinematics.PhysicalSpinCasimir

namespace LQG.Geometry.PhysicalGraspCasimir
noncomputable section
open Matrix Finset
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.ActualAL LQG.Geometry.FiniteLegGauss LQG.Geometry.FiniteLegLift
open LQG.Geometry.SpinParity LQG.Geometry.GeneralGraspCasimir
open LQG.Kinematics.Graph.SpinDiff (casimir casimir_from_rotations J)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (d : ι→Type) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

theorem place_add (i : ι) (A B : Matrix (d i) (d i) ℂ) : place d i (A+B)=place d i A+place d i B := by
  rw [←sub_neg_eq_add,place_sub,place_neg,sub_neg_eq_add]

theorem place_one (i : ι) : place d i (1:Matrix (d i) (d i) ℂ)=1 := by
  ext a b
  by_cases h : a=b
  · subst b; simp [place,Matrix.one_apply]
  · by_cases hrest : ∀ k, k≠i → a k=b k
    · have hi : a i≠b i := by
        intro hi
        apply h
        funext k
        by_cases hk : k=i
        · subst k; exact hi
        · exact hrest k hk
      simp [place,Matrix.one_apply,hrest,hi,h]
    · simp [place,Matrix.one_apply,hrest,h]

def spinCoeff (n : ℕ) : ℂ := ((n:ℂ)/2)*((n:ℂ)/2+1)

theorem geom_leg_casimir (n : ι→ℕ) (i : ι) : cas (geomLegs n i) = spinCoeff (n i) • (1:Mat (SpinBasis n)) := by
  have h : cas (localSpin (n i)) = spinCoeff (n i) • (1:Matrix (dim n i) (dim n i) ℂ) := by
    exact casimir_from_rotations (n i)
  change cas (fun a=>place (dim n) i (localSpin (n i) a)) = _
  simp only [cas,dot,←place_mul,←place_add]
  change place (dim n) i (cas (localSpin (n i))) = _
  rw [h,place_smul,place_one]

theorem geom_leg_lie (n : ι→ℕ) (i : ι) (a b : Axis) : br (geomLegs n i a) (geomLegs n i b)=rot a b (geomLegs n i) :=
  lift_su2 (dim n) (fun k=>localSpin (n k)) (fun k=>local_lie (n k)) i a b

theorem actual_casimir_grasp (n : ι→ℕ) (t : Triple ι) (hd : distinct t) :
    (Complex.I/4) • br (pairCas (geomLegs n t.1) (geomLegs n t.2.1))
      (pairCas (geomLegs n t.2.1) (geomLegs n t.2.2))=grasp (geomLegs n) t :=
  casimir_grasp _ _ hd (legs_commute n) (geom_leg_lie n) (fun i=>spinCoeff (n i)) (geom_leg_casimir n)

#print axioms place_one
#print axioms geom_leg_casimir
#print axioms geom_leg_lie
#print axioms actual_casimir_grasp
end
end LQG.Geometry.PhysicalGraspCasimir
