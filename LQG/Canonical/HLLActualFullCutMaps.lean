import LQG.Canonical.HLLActualRawMagneticAlgebra
import LQG.Canonical.HLLActualVolumeScale
import LQG.Canonical.HLLActualFluxNorm

/-! The true finite normalized Haar cut maps (both source and target
magnetic indices), with their rectangular operator composition and
physical AL matrices. No dimension-dependent entrywise estimates. -/
namespace LQG.Canonical.HLLActualFullCutMaps
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.PauliGrasp
open LQG.Geometry.ALFinite
open HLLActualGaussSpinCore HLLActualHolonomyBandGrowth HLLActualRawMagneticAlgebra
open HLLActualSpinCutProjection HLLClosedGraphCutLimit ReducedDustSpinCore HLLNativeFiniteWords
open HLLActualALVolumeWord
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder
open Matrix ContinuousLinearMap
noncomputable section
variable {E : Type} [Fintype E] [LinearOrder E]

abbrev Cut (E : Type) [Fintype E] (J : ℕ) := cut (basis E) rawCap J

noncomputable instance cutFiniteDimensional (J : ℕ) : FiniteDimensional ℂ (Cut E J) :=
  cutFinDim (basis E) rawCap rawFiniteCap J

def cutLift (J K : ℕ) (A : preCore (E:=E)→ₗ[ℂ] preCore (E:=E))
    (hA : ∀ x : preCore (E:=E),x.val∈Cut E J → (A x).val∈Cut E K) :
    Cut E J→L[ℂ] Cut E K :=
  LinearMap.toContinuousLinearMap
    (((preCore (E:=E)).subtype.comp (A.comp (cutInclusion (basis E) rawCap J))).codRestrict _
      (fun x=>hA _ x.property))

@[simp] theorem cutLift_apply (J K : ℕ) (A : preCore (E:=E)→ₗ[ℂ] preCore (E:=E))
    (hA : ∀ x : preCore (E:=E),x.val∈Cut E J → (A x).val∈Cut E K) (x : Cut E J) :
    (cutLift J K A hA x : Space E)=(A (cutInclusion (basis E) rawCap J x):Space E) := rfl

def mCut (J : ℕ) (F : MatFamily E) : Cut E J→L[ℂ] Cut E J :=
  cutLift J J (mMap F) (fun x hx=>mMap_cut F J x hx)

theorem mCut_apply (J : ℕ) (F : MatFamily E) (x : Cut E J) :
    (mCut J F x : Space E)=(mMap F (cutInclusion (basis E) rawCap J x):Space E) := rfl

theorem cutInclusion_mCut (J : ℕ) (F : MatFamily E) (x : Cut E J) :
    cutInclusion (basis E) rawCap J (mCut J F x)=mMap F (cutInclusion (basis E) rawCap J x) :=
  Subtype.ext rfl

theorem mCut_mul (J : ℕ) (F G : MatFamily E) :
    mCut J (fun n=>F n*G n)=mCut J F*mCut J G := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (mMap (fun n=>F n*G n) (cutInclusion (basis E) rawCap J x) : Space E)=
    (mMap F (cutInclusion (basis E) rawCap J (mCut J G x)):Space E)
  rw [mMap_mul,LinearMap.comp_apply,cutInclusion_mCut]

theorem mCut_add (J : ℕ) (F G : MatFamily E) :
    mCut J (fun n=>F n+G n)=mCut J F+mCut J G := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (mMap (fun n=>F n+G n) (cutInclusion (basis E) rawCap J x):Space E)=_
  rw [mMap_add,LinearMap.add_apply,Submodule.coe_add]
  rfl

theorem mCut_smul (J : ℕ) (z : ℂ) (F : MatFamily E) :
    mCut J (fun n=>z•F n)=z•mCut J F := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (mMap (fun n=>z•F n) (cutInclusion (basis E) rawCap J x):Space E)=_
  rw [mMap_smul,LinearMap.smul_apply,Submodule.coe_smul]
  rfl

theorem mCut_one (J : ℕ) :
    mCut J (fun n : E→ℕ=>(1:Matrix (SpinBasis n) (SpinBasis n) ℂ))=1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (mMap (fun n : E→ℕ=>(1:Matrix (SpinBasis n) (SpinBasis n) ℂ))
    (cutInclusion (basis E) rawCap J x):Space E)=x.val
  rw [mMap_one,LinearMap.id_apply]
  rfl

theorem mCut_symmetric (J : ℕ) (F : MatFamily E) (h : ∀ n,(F n)ᴴ=F n)
    (x y : Cut E J) :
    inner ℂ (mCut J F x) y=inner ℂ x (mCut J F y) := by
  change inner ℂ (mMap F (cutInclusion (basis E) rawCap J x):Space E) y.val =
    inner ℂ x.val (mMap F (cutInclusion (basis E) rawCap J y):Space E)
  have he : (fun n=>(F n)ᴴ)=F := funext h
  have hp := mMap_pair F (cutInclusion (basis E) rawCap J x) (cutInclusion (basis E) rawCap J y)
  rw [he] at hp
  exact hp

def fluxCut (J : ℕ) (e : E) (axis : Axis) : Cut E J→L[ℂ] Cut E J :=
  mCut J (fun n=>geomLegs n e axis)


def qCut (J : ℕ) (T : E→LQG.Geometry.FluxTetrahedron.V) : Cut E J→L[ℂ] Cut E J :=
  mCut J (fun n=>actualQ n T)

def vCut (J : ℕ) (κ : ℝ) (T : E→LQG.Geometry.FluxTetrahedron.V) : Cut E J→L[ℂ] Cut E J :=
  mCut J (fun n=>Vop κ n T)

theorem qCut_symmetric (J : ℕ) (T : E→LQG.Geometry.FluxTetrahedron.V) (x y : Cut E J) :
    inner ℂ (qCut J T x) y=inner ℂ x (qCut J T y) :=
  mCut_symmetric J _ (fun n=>actual_herm n T) x y

theorem vCut_fourth (J : ℕ) (κ : ℝ) (hκ : 0≤κ) (T : E→LQG.Geometry.FluxTetrahedron.V) :
    (vCut J κ T*vCut J κ T)*(vCut J κ T*vCut J κ T)=
    ((HLLActualVolumeScale.scale κ)^2 : ℝ) • (qCut J T*qCut J T) := by
  simp only [qCut,vCut,←mCut_mul]
  have he : (fun n:E→ℕ=>(Vop κ n T*Vop κ n T)*(Vop κ n T*Vop κ n T)) =
      (fun n => (((HLLActualVolumeScale.scale κ)^2:ℝ):ℂ) • (actualQ n T*actualQ n T)) := by
    funext n
    rw [HLLActualVolumeScale.volume_fourth κ hκ n T]
    rfl
  rw [he,mCut_smul]
  rfl

theorem vCut_positive (J : ℕ) (κ : ℝ) (T : E→LQG.Geometry.FluxTetrahedron.V) (x : Cut E J) :
    0≤(inner ℂ x (vCut J κ T x)).re := by
  let R : MatFamily E := fun n=>cfc (fun r:ℝ=>Real.sqrt (shape κ r)) (actualQ n T)
  have hp n : 0≤R n := cfc_nonneg (fun _ _=>Real.sqrt_nonneg _)
  have hr n : (R n)ᴴ=R n := IsSelfAdjoint.of_nonneg (hp n)
  have he : (fun n=>R n*R n)=(fun n=>Vop κ n T) := by
    funext n
    dsimp [R,Vop]
    rw [←cfc_mul _ _ _ (by unfold shape;fun_prop) (by unfold shape;fun_prop)]
    apply cfc_congr
    intro r _
    exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  rw [vCut,←he,mCut_mul]
  change 0≤(inner ℂ x (mCut J R (mCut J R x))).re
  rw [←mCut_symmetric J R hr]
  exact @inner_self_nonneg ℂ (Cut E J) _ _ _ (mCut J R x)

#print axioms mCut_mul
#print axioms vCut_fourth
#print axioms vCut_positive
end
end LQG.Canonical.HLLActualFullCutMaps
