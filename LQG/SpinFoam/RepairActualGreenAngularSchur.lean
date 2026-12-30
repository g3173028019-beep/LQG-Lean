import LQG.SpinFoam.RepairCompactCarrierLeftK
import LQG.SpinFoam.RepairActualGreenOriginBoostSkew
namespace LQG.SpinFoam.Magnetic
open Complex Matrix Finset MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactChartMeasure
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 120000

/-- The actual true K action on a compact normalized test column.
All angular matrix coefficients are integrated with the actual Haar law. -/
theorem compact_angular_pair(n k q:ℕ)(i:I (n+2*k))(j:I (n+2*q))(w:Hilbert):
    (∫g:SU2,⟪leftK g (CompactCarrier.state (typeColumn n k i)),w⟫_ℂ*
      ⟪w,leftK g (CompactCarrier.state (typeColumn n q j))⟫_ℂ ∂H)=
      if typeColumn n k i=typeColumn n q j then
        (∑a:I (n+2*k),⟪CompactCarrier.state (typeColumn n k a),w⟫_ℂ*
          ⟪w,CompactCarrier.state (typeColumn n k a)⟫_ℂ)/((n+2*k:ℕ)+1:ℂ)
      else 0:=by
  classical
  have eq (r:ℕ)(b:I (n+2*r))(g:SU2):
      leftK g (CompactCarrier.state (typeColumn n r b))=
        ∑a:I (n+2*r),star (D (n+2*r) g a b) • CompactCarrier.state (typeColumn n r a):=by
    exact actual_left_row_matrix g (n+2*r) b ⟨r,by omega⟩
  have hpt (g:SU2):⟪leftK g (CompactCarrier.state (typeColumn n k i)),w⟫_ℂ*
      ⟪w,leftK g (CompactCarrier.state (typeColumn n q j))⟫_ℂ=
      ∑a:I (n+2*k),∑b:I (n+2*q),
      (D (n+2*k) g a i*⟪CompactCarrier.state (typeColumn n k a),w⟫_ℂ)*
      (star (D (n+2*q) g b j)*⟪w,CompactCarrier.state (typeColumn n q b)⟫_ℂ):=by
    rw [eq k i g, eq q j g]
    simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,Complex.star_def,Complex.conj_conj]
    change _ = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
  simp_rw [hpt]
  have hC(a:I (n+2*k))(b:I (n+2*q)):
      Continuous (fun g:SU2=> (D (n+2*k) g a i*⟪CompactCarrier.state (typeColumn n k a),w⟫_ℂ)*
        (star (D (n+2*q) g b j)*⟪w,CompactCarrier.state (typeColumn n q b)⟫_ℂ)) :=
    (((Dc _).matrix_elem _ _).mul continuous_const).mul
      ((((Dc _).matrix_elem _ _).star).mul continuous_const)
  have he(g:SU2)(a:I (n+2*k))(b:I (n+2*q)):
      (D (n+2*k) g a i*⟪CompactCarrier.state (typeColumn n k a),w⟫_ℂ)*
        (star (D (n+2*q) g b j)*⟪w,CompactCarrier.state (typeColumn n q b)⟫_ℂ)=
      (D (n+2*k) g a i*star (D (n+2*q) g b j))*
       (⟪CompactCarrier.state (typeColumn n k a),w⟫_ℂ*
       ⟪w,CompactCarrier.state (typeColumn n q b)⟫_ℂ):=by ring
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum univ (fun b _=>(hC _ b).integrable_of_hasCompactSupport (.of_compactSpace _)),he,
      integral_mul_const]
    simp_rw [show ∀ a:I (n+2*k),∀ b:I (n+2*q),
      (∫g:SU2,D (n+2*k) g a i*star (D (n+2*q) g b j) ∂H)=
        if (⟨n+2*k,a,i⟩:Label)=⟨n+2*q,b,j⟩ then ((n+2*k:ℕ)+1:ℂ)⁻¹ else 0 by
          intro a b
          exact schur_label ⟨n+2*k,a,i⟩ ⟨n+2*q,b,j⟩]
    by_cases hk:k=q
    · subst q
      by_cases hij:i=j
      · subst j
        simp only [ite_true]
        have ht(a b:I (n+2*k)):(⟨n+2*k,a,i⟩:Label)=⟨n+2*k,b,i⟩ ↔ a=b:=by
          simp [Label.mk.injEq]
        simp only [ht,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]
        rw [div_eq_mul_inv,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
      · have ht:typeColumn n k i≠typeColumn n k j:=by
          intro e;apply hij;simpa [typeColumn,Label.mk.injEq] using e
        rw [if_neg ht]
        have hzero (a b:I (n+2*k)):(⟨n+2*k,a,i⟩:Label)≠⟨n+2*k,b,j⟩:=by
          intro e;apply hij;exact (by simpa [Label.mk.injEq] using e : a=b ∧ i=j).2
        simp [hzero]
    · have hzero(a:I (n+2*k))(b:I (n+2*q)):(⟨n+2*k,a,i⟩:Label)≠⟨n+2*q,b,j⟩:=by
        intro e;have h:=congrArg Label.twiceJ e
        change n+2*k=n+2*q at h;omega
      have ht:typeColumn n k i≠typeColumn n q j:=by
        intro e;have h:=congrArg Label.twiceJ e
        change n+2*k=n+2*q at h;omega
      simp [hzero,ht]
  · intro a _
    exact integrable_finsetSum _ (fun b _=>(hC a b).integrable_of_hasCompactSupport (.of_compactSpace _))

#print axioms compact_angular_pair
end
end LQG.SpinFoam.Magnetic
