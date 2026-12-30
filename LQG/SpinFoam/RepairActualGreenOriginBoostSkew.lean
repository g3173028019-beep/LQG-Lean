import LQG.SpinFoam.RepairCompactChartUnitary
import LQG.SpinFoam.RepairHigherGreenTrace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Genuine higher compact charge states are transported to the principal
plane by the constructed surjective isometry. At the Green source the
actual minimal projector therefore has trace only in the first type.
The actual unitary principal boost gives its differentiated skew pairing. -/
noncomputable section
namespace LQG.SpinFoam.Magnetic
open Complex Matrix Finset MeasureTheory Filter Real LightlikePort
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactCarrierChart
open LQG.SpinFoam.CompactChartMeasure
open scoped InnerProductSpace
set_option maxHeartbeats 350000

def higherState (n k:ℕ) (p:ℝ) (i:I (n+2*k)):L2C :=
  selectedChart n p ⟨typeColumn n k i,typeColumn_charge n k i⟩

theorem actual_higherState_gram (n k r:ℕ) (p:ℝ)
    (i:I (n+2*k))(j:I (n+2*r)):
    ⟪higherState n k p i,higherState n r p j⟫_ℂ=
      if typeColumn n k i=typeColumn n r j then 1 else 0:=by
  rw [←(planeToCompact n p).inner_map_map]
  unfold higherState
  rw [actual_selected_transport,actual_selected_transport]
  exact orthonormal_iff_ite.mp state_orthonormal _ _

theorem actual_higherState_base (n:ℕ)(p:ℝ)(i:I (n+2*0)):
    higherState n 0 p i=minimalMagnetic n p i:=by
  unfold higherState selectedChart typeColumn
  exact chart_lowest_matches n p i

theorem actual_higherState_formula (n k:ℕ)(p:ℝ)(i:I (n+2*k)):
    higherState n k p i=chartColumn (n+2*k) p i ⟨k,by omega⟩:=rfl

lemma actual_cartan_zero : mirrorFrame (cartanFrame 0)=1:=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mirrorFrame,cartanFrame,SL2C.mk]

lemma translatedMagnetic_zero (n:ℕ)(γ:ℝ)(k:MagIx n):
    translatedMagnetic n γ (cartanFrame 0) k=minimalMagnetic n (γ*((n:ℝ)/2)) k:=by
  unfold translatedMagnetic
  rw [actual_cartan_zero,principalSeries_one]
  rfl

/-- The genuine higher Green source trace is exactly d_n at the
minimal type and zero at every distinct higher type. -/
theorem actual_higher_green_origin (n k:ℕ)(γ:ℝ):
    higherGreenTrace n (n+2*k) γ ⟨k,by omega⟩ 0 =
      if k=0 then (n:ℝ)+1 else 0:=by
  unfold higherGreenTrace
  simp_rw [actualMagneticProjector_energy,translatedMagnetic_zero,←actual_higherState_formula]
  by_cases hk:k=0
  · subst k
    simp_rw [actual_higherState_base,minimalMagnetic_gram]
    have e (i j:MagIx n): ‖(if j=i then (1:ℂ) else 0)‖^2=(if j=i then (1:ℝ) else 0):=by
      split_ifs <;> norm_num
    simp_rw [e]
    simp
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [←actual_higherState_base n (γ*((n:ℝ)/2)) j,actual_higherState_gram]
    have hn:typeColumn n 0 j≠typeColumn n k i:=by
      intro h
      have e:=congrArg Label.twiceJ h
      change n+2*0=n+2*k at e
      omega
    simp [hn]

/-- This is the actual principal radial unitary, not a freely chosen
one-parameter family. -/
def actualBoost (n:ℕ)(p t:ℝ)(f:L2C):L2C :=
  principalSeries (n:ℤ) p (mirrorFrame (cartanFrame t)) f

lemma actualBoost_zero (n:ℕ)(p:ℝ)(f:L2C):actualBoost n p 0 f=f:=by
  unfold actualBoost
  rw [actual_cartan_zero,principalSeries_one]
  rfl

lemma actualBoost_inner (n:ℕ)(p t:ℝ)(f g:L2C):
    ⟪actualBoost n p t f,actualBoost n p t g⟫_ℂ=⟪f,g⟫_ℂ:=
  principalSeries_inner _ _ _ _ _

/-- Exact skew pairing of true boost Hilbert derivatives, whenever the
given two actual column derivatives were constructed from their chart
flow. Only those derivatives remain to be separately checked. -/
theorem actual_boost_skew (n:ℕ)(p:ℝ)(f g df dg:L2C)
    (hf:HasDerivAt (fun t:ℝ=>actualBoost n p t f) df 0)
    (hg:HasDerivAt (fun t:ℝ=>actualBoost n p t g) dg 0):
    ⟪f,dg⟫_ℂ+⟪df,g⟫_ℂ=0:=by
  have h:=hf.inner ℂ hg
  rw [actualBoost_zero,actualBoost_zero] at h
  simp_rw [actualBoost_inner] at h
  exact h.unique (hasDerivAt_const 0 (⟪f,g⟫_ℂ))

/-- The actual generator matrix on any finite set of smooth true
principal states is skew-Hermitian, even when the finite set need not
be invariant under the boost. -/
theorem actual_boost_matrix_skew {A:Type*}[Fintype A]
    (n:ℕ)(p:ℝ)(f df:A→L2C)
    (h:∀ i,HasDerivAt (fun t:ℝ=>actualBoost n p t (f i)) (df i) 0):
    (Matrix.of (fun i j=>⟪f i,df j⟫_ℂ) : Matrix A A ℂ)ᴴ=
      -(Matrix.of (fun i j=>⟪f i,df j⟫_ℂ) : Matrix A A ℂ):=by
  ext i j
  simp only [Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.neg_apply]
  rw [←inner_conj_symm]
  simp only [Complex.star_def,Complex.conj_conj]
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  exact actual_boost_skew n p (f i) (f j) (df i) (df j) (h i) (h j)

#print axioms actual_higherState_gram
#print axioms actual_higher_green_origin
#print axioms actual_boost_skew
#print axioms actual_boost_matrix_skew
end LQG.SpinFoam.Magnetic
