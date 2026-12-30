import LQG.Canonical.ExtraordinaryVolume
import LQG.Geometry.PhysicalGraspCasimir

/-! A gauge-invariant three-valent vertex has zero actual AL volume,
irrespective of the three tangent directions or the three SU(2)
representations. It need not be geometrically coplanar. This Gauss
argument must not be applied to open matrix indices after insertion. -/
namespace LQG.Canonical.ThreeGauss
noncomputable section
open Matrix Finset
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.GeneralGraspCasimir
open LQG.Geometry.PhysicalGraspCasimir LQG.Geometry.FluxTetrahedron
set_option backward.isDefEq.respectTransparency false
abbrev Z (n:Fin 3→ℕ):=SpinBasis n→ℂ

theorem square_cancel {I:Type} [Fintype I] [DecidableEq I] {A B:Mat I} {v:I→ℂ}
    (h:A*ᵥv= -(B*ᵥv)) (c:A*B=B*A) : (A*A)*ᵥv=(B*B)*ᵥv :=by
  simp only [←mulVec_mulVec]
  calc A*ᵥ(A*ᵥv)= -(A*ᵥ(B*ᵥv)):=by rw [h,mulVec_neg]
       _= -(B*ᵥ(A*ᵥv)):=by rw [mulVec_mulVec,mulVec_mulVec,c]
       _=_:=by rw [h,mulVec_neg,neg_neg]

theorem pair_on_gauss (n:Fin 3→ℕ) (v:Z n) (i j k:Fin 3)
    (hi:i≠k) (hj:j≠k) (h:∀a,((geomLegs n i a+geomLegs n j a)+geomLegs n k a)*ᵥv=0) :
    pairCas (geomLegs n i) (geomLegs n j)*ᵥv=spinCoeff (n k) • v :=by
  have sq (a:Axis):
    ((geomLegs n i a+geomLegs n j a)*(geomLegs n i a+geomLegs n j a))*ᵥv=(geomLegs n k a*geomLegs n k a)*ᵥv :=by
    apply square_cancel
    · exact eq_neg_of_add_eq_zero_left (by simpa only [add_mulVec] using h a)
    · rw [add_mul,mul_add,legs_commute n i k hi,legs_commute n j k hj]
  change (cas (fun a=>geomLegs n i a+geomLegs n j a))*ᵥv=_
  calc _=cas (geomLegs n k)*ᵥv :=by simp only [cas,dot,add_mulVec,sq]
       _=_ :=by rw [geom_leg_casimir,smul_mulVec,one_mulVec]

theorem trivalent_zero_Q (n:Fin 3→ℕ) (T:Fin 3→V) (v:Z n) (hv:gauss (geomLegs n) v):
    actualQ n T*ᵥv=0 :=by
  have a (c:Axis): ((geomLegs n 0 c+geomLegs n 1 c)+geomLegs n 2 c)*ᵥv=0:=by
    simpa only [Fin.sum_univ_three,add_assoc] using hv c
  have b (c:Axis): ((geomLegs n 1 c+geomLegs n 2 c)+geomLegs n 0 c)*ᵥv=0:=by
    rw [add_comm];simpa only [add_assoc] using a c
  have ab:=pair_on_gauss n v 0 1 2 (by decide) (by decide) a
  have bc:=pair_on_gauss n v 1 2 0 (by decide) (by decide) b
  have ht:(triples (ι:=Fin 3))={(0,1,2)}:=by decide
  rw [actualQ,raw,ht,Finset.sum_singleton,←actual_casimir_grasp _ _ (by unfold distinct;decide)]
  simp only [smul_mulVec,br,sub_mulVec,←mulVec_mulVec,ab,bc,mulVec_smul,smul_smul]
  rw [mul_comm (spinCoeff (n 0)) (spinCoeff (n 2))];simp

theorem trivalent_volume_zero (κ:ℝ) (n:Fin 3→ℕ) (T:Fin 3→V) (v:Z n) (hv:gauss (geomLegs n) v):
    Vop κ n T*ᵥv=0:=by
  have h:=V_eigen κ n T v 0 (by simpa using trivalent_zero_Q n T v hv)
  simpa [shape] using h

#print axioms trivalent_zero_Q
#print axioms trivalent_volume_zero
end
end LQG.Canonical.ThreeGauss
