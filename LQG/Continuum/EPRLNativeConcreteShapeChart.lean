import LQG.Continuum.EPRLNativeIntrinsicRodReadout
import LQG.Continuum.EPRLNativeSewnInverse
import LQG.Continuum.EPRLNativeSixRodInverse

/-! Literal native shape chart: the five selected normalized Gram
entries are those of the actual intrinsic spacelike tetrahedra,
with their true six squared edge variables and shared type table. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLNativeIntrinsicRodReadout EPRLNativeFluxGramReadout
open EPRLNativeAreaJacobian EPRLBulkGeometricPencil Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def tetRodMask (ty:Nat×Nat×Nat) (k:Fin 6) : Nat :=
  let (i,j):=sharedTetRod k
  let v:=typeVertices ty
  v[j.val]!-v[i.val]!
def tetRodOffset (ty:Nat×Nat×Nat) (k:Fin 6) : Nat :=
  (typeVertices ty)[(sharedTetRod k).1.val]!
def tetBaseSquaredI (ty:Nat×Nat×Nat) (k:Fin 6) : Int := EPRLBulkGeometricPencil.sq (tetRodMask ty k)
def tetBaseSquared (ty:Nat×Nat×Nat) (k:Fin 6) : ℝ := (tetBaseSquaredI ty k:ℝ)/324

def localTetRodIdx (a:Fin 5) (k:Fin 6):Fin 10 :=
  let (i,j):=sharedTetRod k
  Fin.ofNat 10 (ed.idxOf ((a.succAbove i).val,(a.succAbove j).val))
def tetRodInc (t:TetInc) (k:Fin 6):RodInc := rodInc (localTetFlag t) (localTetRodIdx (localTetIdx t) k)
def intrinsicLocalRods (p:Selected) (a:Fin 5) : C6 := fun k=>p (localTetRodIdx a k)
def concreteNativeShape (f:Fin 24) (p:Selected) (i:Fin 5×Fin 5):ℂ :=
  complexReadout (tetBaseSquared (tetType (tetInc f i.1))) (intrinsicLocalRods p i.1) (.inr i.2)

theorem actual_tetra_rod_incidence : ∀ t:TetInc,∀ k:Fin 6,
    containsRod t (tetRodInc t k) ∧ rodMask (tetRodInc t k)=tetRodMask (tetType t) k ∧
    rodBase (tetRodInc t k)=tetBase t+tetRodOffset (tetType t) k := by decide +kernel

theorem concreteNativeShape_zero (f:Fin 24) : concreteNativeShape f 0=0 := by
  funext i
  unfold concreteNativeShape complexReadout intrinsicLocalRods
  change (realReadout _ (0:R6) _ : ℂ)+Complex.I*(realReadout _ (0:R6) _ : ℂ)=0
  simp

/-- Exact ordinary squared rods of all native tetrahedra express
their own intrinsic determinant; denominator 648 clears the six
paired metric products in the real physical reference. -/
def metricDetI (ty:Nat×Nat×Nat) : Int :=
  let x:=2*tetBaseSquaredI ty 0;let y:=2*tetBaseSquaredI ty 1;let z:=2*tetBaseSquaredI ty 2
  let p:=tetBaseSquaredI ty 0+tetBaseSquaredI ty 1-tetBaseSquaredI ty 5
  let q:=tetBaseSquaredI ty 0+tetBaseSquaredI ty 2-tetBaseSquaredI ty 4
  let r:=tetBaseSquaredI ty 1+tetBaseSquaredI ty 2-tetBaseSquaredI ty 3
  x*(y*z-r*r)-p*(p*z-q*r)+q*(p*r-q*y)

def faceRods (i:Fin 4):Fin 6×Fin 6×Fin 6 := ![(1,2,3),(0,2,4),(0,1,5),(3,4,5)] i
def faceHeronI (ty:Nat×Nat×Nat) (i:Fin 4):Int :=
  let (a,b,c):=faceRods i
  heronRadI (tetBaseSquaredI ty a) (tetBaseSquaredI ty b) (tetBaseSquaredI ty c)

theorem actual_tetra_det_positive (ty:Nat×Nat×Nat) (ht:ty∈tetTypes) :
    0<rodMetricDet (tetBaseSquared ty) := by
  have hh:∀ ty∈tetTypes,0<metricDetI ty:=by decide +kernel
  have hI:0<(metricDetI ty:ℝ):=by exact_mod_cast hh ty ht
  have hEq:rodMetricDet (tetBaseSquared ty)=(metricDetI ty:ℝ)/(648:ℝ)^3 := by
    simp [rodMetricDet,innerSix,tetBaseSquared,metricDet,metricDetI]
    ring
  rw [hEq]
  positivity

theorem actual_gram_diag_Heron (r:R6) (i:Fin 4) :
    gramOfRods r i i=heronRad (r (faceRods i).1) (r (faceRods i).2.1) (r (faceRods i).2.2)/16 := by
  fin_cases i <;> simp [gramOfRods,innerSix,signedAreaGram,areaGram,cofactorG,faceBasis,outwardSign,
    Matrix.mulVec,dotProduct,Fin.sum_univ_three,faceRods,heronRad] <;> ring

theorem actual_tetra_area_positive (ty:Nat×Nat×Nat) (ht:ty∈tetTypes) (i:Fin 4) :
    0<gramOfRods (tetBaseSquared ty) i i := by
  have hh:∀ ty∈tetTypes,∀ i:Fin 4,0<faceHeronI ty i:=by decide +kernel
  have hI:0<(faceHeronI ty i:ℝ):=by exact_mod_cast hh ty ht i
  rw [actual_gram_diag_Heron]
  have hEq:heronRad (tetBaseSquared ty (faceRods i).1) (tetBaseSquared ty (faceRods i).2.1)
      (tetBaseSquared ty (faceRods i).2.2)=(faceHeronI ty i:ℝ)/(324:ℝ)^2 := by
    rcases hp:faceRods i with ⟨a,b,c⟩
    simp [hp,tetBaseSquared,faceHeronI,heronRadI,heronRad]
    ring
  rw [hEq]
  positivity

#print axioms actual_tetra_rod_incidence
#print axioms actual_tetra_det_positive
#print axioms actual_tetra_area_positive
end
end LQG.Continuum.EPRLNativeSewnIncidence
