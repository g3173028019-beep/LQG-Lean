import LQG.SpinFoam.FutureFrames
import LQG.SpinFoam.GeometricClosure

/-! Future timelike normal geometry and the Lorentzian area-volume identity
needed for quantized spin labels. From the stated normal closure and face
areas this constructs spectral roots; no stationary spin-foam variable or
coherent spinor is part of the input. -/
namespace LQG.SpinFoam
open Complex Matrix Finset
open scoped BigOperators
noncomputable section

def fourHerm : Benchmark.Four →ₗ[ℝ] Mat2 where
  toFun := hermitianFour
  map_add' A B := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [hermitianFour] <;> ring
  map_smul' r A := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [hermitianFour,Complex.real_smul] <;> ring

structure NormalGeometry where
  normal : Tet→Benchmark.Four
  unit : ∀ a,Benchmark.mink (normal a) (normal a)= -1
  future : ∀ a,0<(normal a).1
  separated : ∀ e : Face,1< -Benchmark.mink (normal e.val.1) (normal e.val.2)
  volume : Tet→ℝ
  proper : ∀ a,volume a≠0
  orientedScale : ℝ
  scale_nonzero : orientedScale≠0
  barycentre : (∑ a,volume a • normal a)=0
  twoSpin : Face→ℕ
  area_match : ∀ e,(twoSpin e:ℝ)/2=
    |orientedScale*volume e.val.1*volume e.val.2| *
      Real.sqrt ((-Benchmark.mink (normal e.val.1) (normal e.val.2))^2-1)

namespace NormalGeometry
variable (P : NormalGeometry)
def spinFrame (a : Tet) : Frame := futureFrame (P.normal a) (P.unit a) (by linarith [P.future a])
def cosine (e : Face) := -Benchmark.mink (P.normal e.val.1) (P.normal e.val.2)
def magn (e : Face) := Real.sqrt ((P.cosine e)^2-1)
def orientation (e : Face) := P.orientedScale*P.volume e.val.1*P.volume e.val.2
def sine (e : Face) := if 0<P.orientation e then P.magn e else -P.magn e
def ratio (e : Face) := P.cosine e+P.sine e

theorem spinFrameGram (a : Tet) : boostGram (P.spinFrame a)=hermitianFour (P.normal a) := futureFrame_gram ..
theorem baryGram : (∑ a,P.volume a • boostGram (P.spinFrame a))=0 := by
  have H := congrArg fourHerm P.barycentre
  simp only [map_sum,map_smul,map_zero] at H
  simpa only [P.spinFrameGram,fourHerm,LinearMap.coe_mk,AddHom.coe_mk] using H

theorem orientation_ne (e : Face) : P.orientation e≠0 :=
  mul_ne_zero (mul_ne_zero P.scale_nonzero (P.proper _)) (P.proper _)

theorem magn_pos (e : Face) : 0<P.magn e := by
  apply Real.sqrt_pos.mpr
  have H : 1<P.cosine e := P.separated e
  nlinarith [sq_nonneg (P.cosine e-1)]

theorem sine_ne (e : Face) : P.sine e≠0 := by
  unfold sine;split <;> simp [(P.magn_pos e).ne']

theorem spin_sine (e : Face) : P.orientation e * P.sine e= (P.twoSpin e:ℝ)/2 := by
  rw [P.area_match]
  change P.orientation e*P.sine e=|P.orientation e| *P.magn e
  by_cases h : 0<P.orientation e
  · simp [sine,h,abs_of_pos h]
  · simp [sine,h,abs_of_nonpos (le_of_not_gt h)]

theorem cs_identity (e : Face) : P.cosine e^2-P.sine e^2=1 := by
  have H : 1<P.cosine e := P.separated _
  have M : P.magn e^2=P.cosine e^2-1 := Real.sq_sqrt (by nlinarith [sq_nonneg (P.cosine e-1)])
  unfold sine;split <;> nlinarith [M]

theorem ratio_pos (e : Face) : 0<P.ratio e := by
  have H := P.cs_identity e
  have h : 1<P.cosine e := P.separated e
  unfold ratio;by_contra! hn
  nlinarith [mul_nonneg (show 0≤-(P.cosine e+P.sine e) by linarith) (show 0≤P.cosine e-P.sine e by linarith)]

theorem ratio_inv (e : Face) : (P.ratio e)⁻¹=P.cosine e-P.sine e := by
  apply inv_eq_of_mul_eq_one_right;unfold ratio;nlinarith [P.cs_identity e]

theorem trace_ratio (e : Face) : (boostGram ((P.spinFrame e.val.1)⁻¹*P.spinFrame e.val.2)).trace=
    (P.ratio e:ℂ)+(P.ratio e:ℂ)⁻¹ := by
  rw [relative_trace_from_normals,P.spinFrameGram,P.spinFrameGram,normal_trace_pair,←ofReal_inv,P.ratio_inv,ratio,cosine]
  push_cast;ring

theorem ratio_components (e : Face) :
    boostC (P.ratio e)=(P.cosine e:ℂ) ∧ boostS (P.ratio e)=(P.sine e:ℂ) := by
  unfold boostC boostS
  rw [←ofReal_inv,P.ratio_inv,ratio];push_cast;constructor <;> ring

#print axioms baryGram
#print axioms trace_ratio
#print axioms spin_sine
end NormalGeometry
end
end LQG.SpinFoam
