import LQG.Geometry.FourDimensionalActualCurvature
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Paper 28's actual signed affine-face second fundamental form.
Normal covector is fixed by the affine stratum; normalize it with
the actual inverse Lorentzian metric. Induced metric and raised
traction use their actual tensor contraction. -/
namespace LQG.Geometry.ReggeFaceTraction
open LQG.Geometry.FourDimensionalMetricJet
open Matrix
noncomputable section

abbrev FaceVec := Fin 3→ℝ
abbrev FaceMat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Tangents := Fin 3 → Point

def covPair (g : Mat) (u v : Point) : ℝ :=
  sumR fun i => sumR fun j => g i j*u i*v j
def normalLength (mi : Mat) (ν : Point) : ℝ := Real.sqrt |covPair mi ν ν|
def unitConormal (mi : Mat) (ν : Point) : Point :=
  fun i => ν i/normalLength mi ν
def unitNormal (mi : Mat) (ν : Point) : Point :=
  fun i => sumR fun j => mi i j*unitConormal mi ν j

def induced (m : Mat) (T : Tangents) : FaceMat :=
  fun a b => covPair m (T a) (T b)

/-- Exactly the affine face K=g(∇_t n,t'), since the fixed
conormal kills the derivative of the normalization along tangents. -/
def secondFundamental (m mi : Point→Mat) (x : Point)
    (ν : Point) (T : Tangents) : FaceMat :=
  fun a b => -sumR (fun i => sumR (fun j => sumR (fun k =>
    unitConormal (mi x) ν k*christoffelField m mi x k i j*T a i*T b j)))

def trace3 (A B : FaceMat) : ℝ := ∑ i, ∑ j, A i j*B j i
def meanCurvature (m mi : Point→Mat) (x : Point) (ν : Point) (T : Tangents) : ℝ :=
  trace3 (induced (m x) T)⁻¹ (secondFundamental m mi x ν T)
def traction (m mi : Point→Mat) (x : Point) (ν : Point) (T : Tangents) : FaceMat :=
  secondFundamental m mi x ν T-(meanCurvature m mi x ν T) • induced (m x) T

def raisedContract {n : ℕ} (gi A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i,∑ j,∑ p,∑ q,gi i p*gi j q*A i j*B p q

def density {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) : ℝ := Real.sqrt |g.det|

/-- A signed face distribution coefficient is the actual cooriented
traction jump, raised using the common induced tangential metric. -/
def signedFace (eps : ℝ) (minus minusInv plus plusInv : Point→Mat)
    (x : Point) (ν : Point) (T : Tangents) (sigma : Mat) : ℝ :=
  let gF := induced (minus x) T
  (-eps) * raisedContract gF⁻¹
    (traction plus plusInv x ν T-traction minus minusInv x ν T)
    (induced sigma T) * density gF

theorem constant_pd (a : I) (x : Point) (c : ℝ) :
    pd (fun _ : Point => c) a x=0 := by simp [pd]

/-- True Levi-Civita normal geodesic in synchronous/Gaussian normal
coordinates. Only constant normal row and column of the metric are
needed; no Einstein source or time homogeneity is assumed. -/
theorem gaussian_normal_Gamma00 (m mi : Point→Mat) (eps : ℝ)
    (hrow : ∀ y j, m y 0 j=if j=0 then eps else 0)
    (hcol : ∀ y j, m y j 0=if j=0 then eps else 0)
    (x : Point) (a : I) : christoffelField m mi x a 0 0=0 := by
  have hp (j k : I) : pd (fun y => m y 0 j) k x=0 := by
    have he : (fun y => m y 0 j) = fun _ => if j=0 then eps else 0 := funext fun y=>hrow y j
    rw [he,constant_pd]
  have hpc (j k : I) : pd (fun y => m y j 0) k x=0 := by
    have he : (fun y => m y j 0) = fun _ => if j=0 then eps else 0 := funext fun y=>hcol y j
    rw [he,constant_pd]
  simp [christoffelField,hp,hpc,sumR]

def spatialIndex (a : Fin 3) : I := ⟨a.val+1,by omega⟩
def coord (a : I) : Point := fun i => if i=a then 1 else 0
def coordinateTangents : Tangents := fun a => coord (spatialIndex a)

theorem gaussian_normal_inverse_row (m mi : Point→Mat) (eps : ℝ) (he : eps=1 ∨ eps=-1)
    (hm : inverseField m mi) (hrow : ∀ y j, m y 0 j=if j=0 then eps else 0)
    (x : Point) (j : I) : mi x 0 j=if j=0 then eps else 0 := by
  have hh := congrFun (congrFun (hm x).2 0) j
  simp only [mp,sumR,hrow] at hh
  norm_num at hh
  rcases he with h|h <;> subst eps <;> by_cases hj : j=0 <;> simp [ident,hj,eq_comm] at hh ⊢ <;> linarith

theorem normal_christoffel_spatial (m mi : Point→Mat) (eps : ℝ)
    (he : eps=1 ∨ eps=-1) (hm : inverseField m mi)
    (hrow : ∀ y j, m y 0 j=if j=0 then eps else 0)
    (hcol : ∀ y j, m y j 0=if j=0 then eps else 0)
    (x : Point) (a b : Fin 3) :
    christoffelField m mi x 0 (spatialIndex a) (spatialIndex b) =
      -eps/2*pd (fun y => m y (spatialIndex a) (spatialIndex b)) 0 x := by
  have hp (j k : I) : pd (fun y => m y 0 j) k x=0 := by
    rw [show (fun y => m y 0 j) = fun _ => if j=0 then eps else 0 from funext fun y=>hrow y j,
      constant_pd]
  simp only [christoffelField,gaussian_normal_inverse_row m mi eps he hm hrow x,sumR]
  simp [hp]
  ring

/-- On the true Gaussian normal chart, the signed outward normal
conormal ν=ε ds selects n=∂s and K=1/2 ∂s h (both causal types).
Its singular Einstein traction therefore uses the paper's -ε jump. -/
theorem actual_Gaussian_secondFundamental (m mi : Point→Mat) (eps : ℝ)
    (he : eps=1 ∨ eps=-1) (hm : inverseField m mi)
    (hrow : ∀ y j, m y 0 j=if j=0 then eps else 0)
    (hcol : ∀ y j, m y j 0=if j=0 then eps else 0)
    (x : Point) (a b : Fin 3) :
    secondFundamental m mi x (eps • coord 0) coordinateTangents a b =
      (1/2)*pd (fun y => m y (spatialIndex a) (spatialIndex b)) 0 x := by
  have hi := gaussian_normal_inverse_row m mi eps he hm hrow x 0
  have hlen : normalLength (mi x) (eps • coord 0)=1 := by
    unfold normalLength covPair sumR coord
    simp [hi]
    rcases he with h|h <;> norm_num [h]
  have hr (j : I) :
    unitConormal (mi x) (eps • coord 0) j=if j=0 then eps else 0 := by
    simp [unitConormal,hlen,coord,mul_ite]
  have hg := normal_christoffel_spatial m mi eps he hm hrow hcol x a b
  fin_cases a <;> fin_cases b <;>
    simp only [secondFundamental,coordinateTangents,coord,hr,sumR,spatialIndex] <;>
    norm_num <;> norm_num [spatialIndex] at hg <;>
    rw [hg] <;> rcases he with h|h <;> rw [h] <;> ring


/-- Genuine covariant derivative of the unit conormal field, including
its metric-dependent normalization derivative. -/
def covariantConormalDerivative (m mi : Point→Mat) (x : Point)
    (ν : Point) (i j : I) : ℝ :=
  pd (fun y => unitConormal (mi y) ν j) i x -
    sumR (fun k => christoffelField m mi x k i j*unitConormal (mi x) ν k)

def geometricSecondFundamental (m mi : Point→Mat) (x : Point)
    (ν : Point) (T : Tangents) : FaceMat :=
  fun a b => sumR fun i => sumR fun j =>
    covariantConormalDerivative m mi x ν i j*T a i*T b j

theorem actual_normal_derivative (mi : Point→Mat) (x : Point)
    (ν : Point) (i j : I) (hd : DifferentiableAt ℝ
      (fun t => (normalLength (mi (line x i t)) ν)⁻¹) 0) :
    pd (fun y => unitConormal (mi y) ν j) i x =
      ν j*pd (fun y => (normalLength (mi y) ν)⁻¹) i x := by
  unfold pd unitConormal
  simp only [div_eq_mul_inv]
  exact (hd.hasDerivAt.const_mul (ν j)).deriv

/-- On an actual affine face with tangents annihilated by its fixed
conormal, all derivative-of-normalization terms cancel exactly.
Thus the paper's K is really the full connection covariant derivative. -/
theorem actual_affine_K (m mi : Point→Mat) (x : Point)
    (ν : Point) (T : Tangents)
    (hTang : ∀ b, sumR (fun j => ν j*T b j)=0)
    (hd : ∀ i, DifferentiableAt ℝ
      (fun t => (normalLength (mi (line x i t)) ν)⁻¹) 0) :
    geometricSecondFundamental m mi x ν T=secondFundamental m mi x ν T := by
  ext a b
  have hN (i j : I) := actual_normal_derivative mi x ν i j (hd i)
  simp only [geometricSecondFundamental, covariantConormalDerivative, hN,secondFundamental]
  have hz (i : I) : sumR (fun j => ν j*pd (fun y => (normalLength (mi y) ν)⁻¹) i x*T a i*T b j)=0 := by
    rw [show sumR (fun j => ν j*pd (fun y => (normalLength (mi y) ν)⁻¹) i x*T a i*T b j)=
      pd (fun y => (normalLength (mi y) ν)⁻¹) i x*T a i*sumR (fun j => ν j*T b j) by unfold sumR; ring,
      hTang,mul_zero]
  have hterm (i : I) : sumR (fun j =>
      (ν j*pd (fun y => (normalLength (mi y) ν)⁻¹) i x-
        sumR (fun k => christoffelField m mi x k i j*unitConormal (mi x) ν k))*T a i*T b j) =
      -sumR (fun j => sumR (fun k => unitConormal (mi x) ν k*
        christoffelField m mi x k i j*T a i*T b j)) := by
    rw [show sumR (fun j =>
      (ν j*pd (fun y => (normalLength (mi y) ν)⁻¹) i x-
        sumR (fun k => christoffelField m mi x k i j*unitConormal (mi x) ν k))*T a i*T b j) =
      sumR (fun j => ν j*pd (fun y => (normalLength (mi y) ν)⁻¹) i x*T a i*T b j)-
      sumR (fun j => sumR (fun k => unitConormal (mi x) ν k*
        christoffelField m mi x k i j*T a i*T b j)) by unfold sumR; ring]
    rw [hz,zero_sub]
  simp_rw [hterm]
  unfold sumR; ring

#print axioms actual_affine_K

#print axioms gaussian_normal_Gamma00
#print axioms normal_christoffel_spatial
#print axioms actual_Gaussian_secondFundamental
end
end LQG.Geometry.ReggeFaceTraction
