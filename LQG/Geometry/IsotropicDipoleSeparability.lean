import LQG.Geometry.IsotropicDipoleCoefficients
/-! Exact separability boundary for the *full* isotropic four-half-spin
dipole density array, not merely for some coincident diagonal
correlations. Tensor tomography and a constructive product mixture
supply the converse. The quantum states and all statements are local to
this finite graph. -/
namespace LQG.Geometry.IsotropicDipoleSeparability
open Lean.Grind Std
open LQG.Geometry.IsotropicDipoleCoefficients LQG.Geometry.DipoleProductDensity
open LQG.Geometry.DipoleSeparableShapeBound LQG.Geometry.DipoleSeparableShapeModel
open LQG.Geometry.DipoleShapeTomographicBasis LQG.Geometry.HermitianSpinorCriterion
open LQG.Geometry.TetraShapePolarization LQG.Geometry.TetraShapeRealization
open LQG.Geometry.TetraDipoleJointReadout
variable {R C:Type} [Field R] [Field C]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem from_model (e:Inclusion R C) (i inv:C) (hi:i*i= -1) (h24:24*inv=1)
    (v:R) (L:List (Term R)) (hm:model (noisy v) L) :
    ens e i L=density (e.f v) := by
  apply joint_injective i inv hi h24
  intro o q
  have a:=ensemble_mean e i hi L hm.1 o q
  have b:=congrArg e.f (target_double v L hm o q)
  simp only [e.mul,mapTwo,natural_table] at b
  have h:=dipole_table i (e.f v) hi o q
  have eq:2*DipoleShapeTomographicBasis.joint i (ens e i L) o q=
    2*DipoleShapeTomographicBasis.joint i (density (e.f v)) o q := by rw [a,h,←b];grind
  have H:=congrArg (fun v=>12*inv*v) eq;grind

theorem from_density (e:Inclusion R C) (i inv:C) (hi:i*i= -1) (h24:24*inv=1)
    (v:R) (L:List (Term R)) (hl:allowed L) (hz:ens e i L=density (e.f v)) (o q:Obs) :
    2*sumF L (fun z=>z.w*localValue z.l o*localValue z.r q)=tab2 v o q := by
  apply e.injective
  rw [e.mul,mapTwo,natural_table]
  have a:=ensemble_mean e i hi L hl o q
  have h:=dipole_table i (e.f v) hi o q
  rw [hz] at a;rw [a] at h
  have hu:576*(inv*inv)=1 :=by calc
    _=(24*inv)^2:=by grind
    _=_:=by rw [h24];grind
  have hh:=congrArg (fun z=>inv*inv*z) h;grind

theorem expanded (L:List (Term R)) (h:allowed L) :
    correlation L .e02 .e02=correlation L .e01 .e01+correlation L .e01 .e12+
    correlation L .e12 .e01+correlation L .e12 .e12 := by
  induction L with
  | nil=>simp [correlation,sumF];grind
  | cons a L ih=>
    have h0:=h a (.head _);have ht:=ih (fun x hx=>h x (.tail _ hx))
    have x:a.l .e02= -a.l .e01-a.l .e12:=by have ht:=h0.2.1.1;grind
    have y:a.r .e02= -a.r .e01-a.r .e12:=by have ht:=h0.2.2.1;grind
    simp only [correlation,sumF,List.map_cons,List.sum_cons] at ht ⊢;rw [x,y];grind

/-- Each accepted local factor is a positive physical density by shape_iff
and positive_coeffs. Conversely the witness precludes *any* product
decomposition above one-third. Exactly at one-third a mixture already
exists; this is not a Bell-locality threshold. -/
theorem density_iff (roots:HasRoots R) (e:Inclusion R C) (i inv:C) (hi:i*i= -1) (h24:24*inv=1)
    (v:R) (v0:0≤v) :
    (∃L:List (Term R),allowed L ∧ weight L=1 ∧ ens e i L=density (e.f v)) ↔ 3*v≤1 := by
  constructor
  · rintro ⟨L,h,hw,hz⟩
    have M:=from_density e i inv hi h24 v L h hz
    have a:=M .angle01 .angle01;have b:=M .angle12 .angle12
    have c:=M .angle01 .angle12;have d:=M .angle12 .angle01;have q:=M .orient .orient
    simp only [localValue,tab2,setting,correlation2] at a b c d q
    have hr:=witness L h;rw [expanded L h,hw] at hr;unfold correlation at hr;grind
  · intro hv
    obtain ⟨L,h⟩:=(exact_threshold roots v v0).mpr hv
    exact ⟨L,h.1,h.2.1,from_model e i inv hi h24 v L h⟩

#print axioms from_model
#print axioms density_iff
end LQG.Geometry.IsotropicDipoleSeparability
