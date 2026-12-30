import LQG.SpinFoam.RepairScreenedCross
import LQG.SpinFoam.RepairScreenedCompactRotation
import LQG.SpinFoam.RepairActualGreenAngularSchur

/-! Actual compact Schur off-diagonal zero for the original screened
principal form, from its true Haar covariance and genuine compact
matrix action. -/
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Finset LightlikePort
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactChartMeasure LQG.SpinFoam.Edge
open scoped InnerProductSpace ComplexConjugate ENNReal
noncomputable section
set_option maxHeartbeats 250000

lemma screenCross_sum_left {ι:Type*}(A:Finset ι)(n:ℕ)(γ a:ℝ)(ha:1<a)
    (f:ι→L2C)(w:L2C):
    screenCross n γ a (∑i∈A,f i) w=∑i∈A,screenCross n γ a (f i) w:=
  map_sum (screenCrossLeft n γ a ha w) f A

lemma screenCross_sum_right {ι:Type*}(A:Finset ι)(n:ℕ)(γ a:ℝ)(ha:1<a)
    (v:L2C)(f:ι→L2C):
    screenCross n γ a v (∑i∈A,f i)=∑i∈A,screenCross n γ a v (f i):=
  map_sum (screenCrossRight n γ a ha v) f A

theorem screenCross_higher_distinct(n k q:ℕ)(γ a:ℝ)(ha:1<a)(hk:k≠q)
    (i:I (n+2*k))(j:I (n+2*q)):
    screenCross n γ a (higherState n k (γ*((n:ℝ)/2)) i) (higherState n q (γ*((n:ℝ)/2)) j)=0:=by
  let p:=γ*((n:ℝ)/2)
  let v:=higherState n k p i
  let w:=higherState n q p j
  let B: I (n+2*k) → I (n+2*q) → ℂ:=
    fun h t=>screenCross n γ a (higherState n k p h) (higherState n q p t)
  have Rot(r:ℕ)(U:SU2)(h:I (n+2*r)):
      screenU n γ (embed U) (higherState n r p h)=
        ∑b:I (n+2*r),star (D (n+2*r) U b h)•higherState n r p b:=
    actual_rotate_higher n r p U h
  have E(U:SU2):
      screenCross n γ a (screenU n γ (embed U) v) (screenU n γ (embed U) w)=
      ∑h:I (n+2*k),∑t:I (n+2*q),
      (D (n+2*k) U h i*star (D (n+2*q) U t j))*B h t:=by
    unfold v w
    rw [Rot,Rot,screenCross_sum_left _ n γ a ha]
    apply Finset.sum_congr rfl
    intro h _
    rw [screenCross_smul_left,star_star,screenCross_sum_right _ n γ a ha,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [screenCross_smul_right]
    unfold B
    ring
  have e:screenCross n γ a v w=∫U:SU2,screenCross n γ a
      (screenU n γ (embed U) v) (screenU n γ (embed U) w) ∂H:=by
    simp_rw [actual_screenCross_K]
    simp
  change screenCross n γ a v w=0
  rw [e]
  simp_rw [E]
  have hC(h:I (n+2*k))(t:I (n+2*q)):
      Continuous (fun U:SU2=>(D (n+2*k) U h i*star (D (n+2*q) U t j))*B h t):=
    (((Dc _).matrix_elem _ _).mul ((Dc _).matrix_elem _ _).star).mul continuous_const
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum univ (fun t _=>(hC _ t).integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_mul_const]
    have hzero(h:I (n+2*k))(t:I (n+2*q)):
        (∫U:SU2,D (n+2*k) U h i*star (D (n+2*q) U t j) ∂H)=0:=by
      have hne:(⟨n+2*k,h,i⟩:Label)≠⟨n+2*q,t,j⟩:=by
        intro e
        have h:=congrArg Label.twiceJ e
        change n+2*k=n+2*q at h
        omega
      have H:=schur_label (⟨n+2*k,h,i⟩:Label) (⟨n+2*q,t,j⟩:Label)
      rw [if_neg hne] at H
      exact H
    simp_rw [hzero,zero_mul,sum_const_zero]
  · intro h _
    exact integrable_finsetSum _ fun t _=>(hC h t).integrable_of_hasCompactSupport (.of_compactSpace _)

#print axioms screenCross_higher_distinct
end
end LQG.SpinFoam.Magnetic
