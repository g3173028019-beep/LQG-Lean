import LQG.Geometry.ReggeFaceTraction
import LQG.Geometry.ReggeNormalVariation
import LQG.Geometry.FourDimensionalEinsteinHistory
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Actual full signed Lorentzian Regge weak Einstein tensor of paper
28. All three strata carry their actual metric-induced tensors and
densities. Normal fan wedges have fixed regular real causal branches. -/
namespace LQG.Geometry.SignedReggeDistribution
open LQG.Geometry.FourDimensionalMetricJet
open LQG.Geometry.ReggeFaceTraction
open LQG.Geometry.ReggeNormalVariation
open MeasureTheory Matrix
noncomputable section

abbrev HingeTangents := Fin 2→Point
abbrev CoordMat := Matrix I I ℝ
abbrev FaceCoord := Fin 3→ℝ
abbrev HingeCoord := Fin 2→ℝ

def asMatrix (m : Mat) : CoordMat := fun i j=>m i j

def hingeInduced (m : Mat) (T : HingeTangents) : M2 :=
  fun a b => covPair m (T a) (T b)

def basisMatrix (T : HingeTangents) : Matrix I (Fin 2) ℝ := fun i a=>T a i

/-- The true normal-plane Schur complement of the ambient Lorentzian
Gram form after projection orthogonal to the actual hinge tangents. -/
def normalProjected (m : Mat) (T R : HingeTangents) : Matrix I (Fin 2) ℝ :=
  let A := basisMatrix T
  let B := basisMatrix R
  B-A*(A.transpose*asMatrix m*A)⁻¹*(A.transpose*asMatrix m*B)

def normalPlane (m : Mat) (T R : HingeTangents) : M2 :=
  (normalProjected m T R).transpose*asMatrix m*normalProjected m T R

theorem actual_normal_projection (m : Mat) (T R : HingeTangents)
    (h : IsUnit ((basisMatrix T).transpose*asMatrix m*basisMatrix T).det) :
    (basisMatrix T).transpose*asMatrix m*normalProjected m T R=0 := by
  unfold normalProjected
  let A := basisMatrix T
  let B := basisMatrix R
  change A.transpose*asMatrix m*(B-A*(A.transpose*asMatrix m*A)⁻¹*(A.transpose*asMatrix m*B))=0
  rw [Matrix.mul_sub]
  rw [show A.transpose*asMatrix m*(A*(A.transpose*asMatrix m*A)⁻¹*(A.transpose*asMatrix m*B)) =
    ((A.transpose*asMatrix m*A)*(A.transpose*asMatrix m*A)⁻¹)*(A.transpose*asMatrix m*B) by
      simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_nonsing_inv _ h,one_mul,sub_self]

inductive Branch where
  | positive | lorentzMixed | lorentzSamePositive | lorentzSameNegative

def sectionalAngle (branch : Branch) (z : ℝ) : ℝ :=
  match branch with
  | .positive => Real.arccos z
  | .lorentzMixed => Real.arsinh z
  | .lorentzSamePositive => Real.arcosh z
  | .lorentzSameNegative => -Real.arcosh (-z)

structure Wedge where
  metric : Point→Mat
  tangent : HingeTangents
  normalBasis : HingeTangents
  outward1 : V2
  outward2 : V2
  branch : Branch
  sign : ℝ
  refAngle : Point→ℝ

def actualWedge (w : Wedge) (x : Point) : ℝ :=
  w.sign*(sectionalAngle w.branch (normalizedCross
    (normalPlane (w.metric x) w.tangent w.normalBasis)⁻¹ w.outward1 w.outward2)
    -w.refAngle x)

def deficit (fan : List Wedge) (x : Point) : ℝ := (fan.map (fun w=>actualWedge w x)).sum

def hingeDensity (m : Mat) (T : HingeTangents) (fan : List Wedge) (x : Point)
    (σ : Mat) : ℝ :=
  let gH := hingeInduced m T
  (-deficit fan x)*(∑ i,∑ j,gH⁻¹ i j*hingeInduced σ T j i)*density gH

def bulkDensity (m mi : Point→Mat) (x : Point) (σ : Mat) : ℝ :=
  raisedContract (asMatrix (mi x)) (asMatrix (geometricEinstein m mi x))
    (asMatrix σ)*density (asMatrix (m x))

structure Cell where
  Ω : Set Point
  metric : Point→Mat
  inv : Point→Mat

structure Face where
  Ω : Set FaceCoord
  chart : FaceCoord→Point
  minus : Point→Mat
  minusInv : Point→Mat
  plus : Point→Mat
  plusInv : Point→Mat
  conormal : Point
  tangent : Tangents
  eps : ℝ

structure Hinge where
  Ω : Set HingeCoord
  chart : HingeCoord→Point
  metric : Point→Mat
  tangent : HingeTangents
  fan : List Wedge

def cellTerm (K : Cell) (σ : Point→Mat) : ℝ :=
  ∫ x in K.Ω, bulkDensity K.metric K.inv x (σ x)
def faceTerm (F : Face) (σ : Point→Mat) : ℝ :=
  ∫ y in F.Ω, signedFace F.eps F.minus F.minusInv F.plus F.plusInv
    (F.chart y) F.conormal F.tangent (σ (F.chart y))
def hingeTerm (H : Hinge) (σ : Point→Mat) : ℝ :=
  ∫ y in H.Ω, hingeDensity (H.metric (H.chart y)) H.tangent H.fan (H.chart y) (σ (H.chart y))

/-- Full variational tensor distribution (paper 28 Eq. residual).
Reference turning is subtracted before multiplying by hinge density. -/
def weakEinstein (cells : List Cell) (faces : List Face) (hinges : List Hinge)
    (σ : Point→Mat) : ℝ :=
  (cells.map fun K=>cellTerm K σ).sum+
  (faces.map fun F=>faceTerm F σ).sum+
  (hinges.map fun H=>hingeTerm H σ).sum

theorem smooth_face_zero (F : Face) (σ : Point→Mat)
    (hm : F.minus=F.plus) (hi : F.minusInv=F.plusInv) : faceTerm F σ=0 := by
  unfold faceTerm signedFace
  simp [hm,hi,raisedContract]

theorem reference_fan_zero (fan : List Wedge) (x : Point)
    (h : ∀ w∈fan, sectionalAngle w.branch (normalizedCross
      (normalPlane (w.metric x) w.tangent w.normalBasis)⁻¹ w.outward1 w.outward2)=w.refAngle x) :
    deficit fan x=0 := by
  induction fan with
  | nil => rfl
  | cons w rest ih =>
    change actualWedge w x+deficit rest x=0
    have h0 := h w (by simp)
    rw [ih (fun w hw=>h w (by simp [hw]))]
    simp [actualWedge,h0]

theorem smooth_hinge_zero (H : Hinge) (σ : Point→Mat)
    (href : ∀ y∈H.Ω, ∀ w∈H.fan, sectionalAngle w.branch
      (normalizedCross (normalPlane (w.metric (H.chart y)) w.tangent w.normalBasis)⁻¹
        w.outward1 w.outward2)=w.refAngle (H.chart y)) : hingeTerm H σ=0 := by
  unfold hingeTerm
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  simp [hingeDensity,reference_fan_zero H.fan (H.chart y) (href y hy)]

/-- The full distribution collapses on the genuine smooth reference
fan to its ordinary smooth tensor density, not merely an action value. -/
theorem no_singular_reference (cells : List Cell) (faces : List Face) (hinges : List Hinge)
    (σ : Point→Mat) (hf : ∀ F∈faces,F.minus=F.plus ∧ F.minusInv=F.plusInv)
    (hh : ∀ H∈hinges, ∀ y∈H.Ω, ∀ w∈H.fan, sectionalAngle w.branch
      (normalizedCross (normalPlane (w.metric (H.chart y)) w.tangent w.normalBasis)⁻¹
        w.outward1 w.outward2)=w.refAngle (H.chart y)) :
    weakEinstein cells faces hinges σ=(cells.map fun K=>cellTerm K σ).sum := by
  have hF : (faces.map fun F=>faceTerm F σ).sum=0 := by
    induction faces with
    | nil=>rfl
    | cons F fs ih =>
      have h := hf F (by simp)
      simp [smooth_face_zero F σ h.1 h.2,ih (fun F hF=>hf F (by simp [hF]))]
  have hH : (hinges.map fun H=>hingeTerm H σ).sum=0 := by
    induction hinges with
    | nil=>rfl
    | cons H hs ih =>
      simp [smooth_hinge_zero H σ (hh H (by simp)), ih (fun H hH=>hh H (by simp [hH]))]
  simp [weakEinstein,hF,hH]

#print axioms actual_normal_projection
#print axioms smooth_face_zero
#print axioms no_singular_reference
end
end LQG.Geometry.SignedReggeDistribution
