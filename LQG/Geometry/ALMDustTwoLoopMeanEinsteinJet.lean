import Lean

/-! Finite tensor/polarization algebra for mean metric second jets of
the true dust source, not a norm-convergent acceleration theorem. -/
namespace LQG.Geometry.ALMDustTwoLoopMeanEinsteinJet
open Lean.Grind

def sumL {ι : Type} : List ι → (ι→Rat) → Rat
  | [], _ => 0
  | i::is, f => f i+sumL is f

theorem sum_scale {ι : Type} (is : List ι) (a : Rat) (f : ι→Rat) :
    sumL is (fun i => a*f i)=a*sumL is f := by
  induction is with
  | nil => simp [sumL]
  | cons i is ih => simp only [sumL,ih]; grind

theorem sum_add {ι : Type} (is : List ι) (f g : ι→Rat) :
    sumL is (fun i => f i+g i)=sumL is f+sumL is g := by
  induction is with
  | nil => simp only [sumL]; grind
  | cons i is ih => simp only [sumL,ih]; grind

def inner {ι : Type} (is : List ι) (x y : ι→Rat) := sumL is (fun i => x i*y i)
def anti {ι : Type} (x y : ι→Rat) (i j : ι) := x i*y j-y i*x j

theorem tensorScalar {ι : Type} (is : List ι) (x y : ι→Rat) :
    sumL is (fun i => sumL is (fun j => x i*y j)) = (sumL is x)*(sumL is y) := by
  simp only [sum_scale]
  have he : (fun i => x i*sumL is y)=(fun i => (sumL is y)*x i) := by
    funext i; grind
  rw [he,sum_scale]
  grind

/-- Taking the inner product of antisymmetric ordered contact modes.
pq,py,yq,yy are the legitimate single-loop Haar products, not formal
free fit parameters in the application. -/
def antiGram (pq py yq yy : Rat) :=
  pq*yy-py*yq-yq*py+yy*pq

theorem antisymFactor (pq py yq yy : Rat) :
    antiGram pq py yq yy=2*(pq*yy-py*yq) := by
  simp only [antiGram]
  grind

theorem perpendicularColumn (pq yq : Rat) :
    antiGram pq 0 yq 1=2*pq := by
  simp only [antiGram]
  grind

/-- Check the local algebra on two actual magnetic labels before the
Haar sums. The two equal terms and two cross terms yield antiGram. -/
theorem endpointExpansion {ι : Type} (p q y : ι→Rat) (i j : ι) :
    anti p y i j*anti q y i j =
      (p i*q i)*(y j*y j)-(p i*y i)*(y j*q j)-
      (y i*q i)*(p j*y j)+(y i*y i)*(p j*q j) := by
  simp only [anti]
  grind

def spinLevels : List Int := [-2,-1,0,1,2]
theorem traceOdd :
    (spinLevels.map (fun m => m)).sum=0 ∧
    (spinLevels.map (fun m => m^3)).sum=0 ∧
    (spinLevels.map (fun m => m^2)).sum=10 := by decide +kernel

/-- Zero first row on two-loop inputs makes the 12-dimensional
linearization injective once the six one-loop and six antisymmetric
two-loop blocks are. A lower-left block need not vanish. -/
theorem blockDetect {U V : Type} [Zero U] [Zero V] (L M N : U→V)
    (hL : ∀ u, L u=0 → u=0) (hN : ∀ v, N v=0 → v=0)
    (hM : M 0=0) (u v : U) [Add V] (hz : 0+N v=N v)
    (h1 : L u=0) (h2 : M u+N v=0) : u=0 ∧ v=0 := by
  have hu := hL u h1
  rw [hu,hM,hz] at h2
  exact ⟨hu,hN v h2⟩

/-- In Gaussian normal time q''=2K²−2E; retaining the curvature
rather than only the sign of the proper-time speed matters. -/
def accel (k e : Rat) := 2*k^2-2*e
theorem gaussianTide (k e : Rat) : -accel k e/2+k^2=e := by
  simp only [accel]
  grind

theorem curvedNode :
    accel (1/2) (5/32)=3/16 ∧
    accel (-(3/16)) (-(5/16))=89/128 := by decide +kernel

theorem properClockScale (k h y : Rat) :
    k*((h*h)*y)=(h*h)*(k*y) := by grind

end LQG.Geometry.ALMDustTwoLoopMeanEinsteinJet
