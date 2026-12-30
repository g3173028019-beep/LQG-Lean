import LQG.SpinFoam.GeometricHessian
import LQG.SpinFoam.NormalSaddles

/-! The Lorentz-invariant rank test is explicitly positive on the 5:2
boundary and its parity reversed mate. Both non-gauge-equivalent phase
values now come with nonzero determinants of the actual 44-variable
complex Hessians. Also applies to quantized geometric data when their
three-normal rapidity Gram determinants cover the free nodes. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Benchmark Module
open scoped Matrix
noncomputable section

theorem frame_cosh (i j:Tet)(h:i<j):coshBetween (frames i) (frames j)=cFace ⟨(i,j),h⟩:=by
  let e:Face:=⟨(i,j),h⟩
  unfold coshBetween;rw [face_trace e];simp [Complex.mul_re,e]
theorem benchmark_gram (i j:Fin 4)(h:i<j):rapidityGram frames i j=2/121:=by
  rw [rapidityGram,frame_cosh 0 i.succ (show (0:Fin 5) < i.succ from Nat.zero_lt_succ _),frame_cosh 0 j.succ (show (0:Fin 5) < j.succ from Nat.zero_lt_succ _),frame_cosh i.succ j.succ (Fin.succ_lt_succ_iff.mpr h)]
  have t:triangleGram cBase cBase cSide=2/121:=by
    unfold triangleGram cBase cSide
    have sq:Real.sqrt 22 ^2=22:=Real.sq_sqrt (by norm_num)
    have nz:Real.sqrt 22≠0:=(Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp;nlinarith
  exact t
set_option maxHeartbeats 400000 in
theorem benchmark_cover:RapidityCover frames:=by
  intro i
  have p(a b:Fin 4)(h:a<b):0<rapidityGram frames a b:=by rw [benchmark_gram a b h];norm_num
  have a:=p 0 1 (by decide)
  have b:=p 2 3 (by decide)
  fin_cases i
  · exact ⟨0,1,by decide,Or.inl rfl,a⟩
  · exact ⟨0,1,by decide,Or.inr rfl,a⟩
  · exact ⟨2,3,by decide,Or.inl rfl,b⟩
  · exact ⟨2,3,by decide,Or.inr rfl,b⟩

theorem benchmark_positive(e:Face):0<data.twoSpin e:=by change 0<spins e;unfold spins;split <;>decide
theorem paired_regge_hessian{ι:Type*}[Fintype ι][DecidableEq ι](γ:ℝ)(b:Basis ι ℝ LieDomain):
   let p:=shiftLabel γ 0 data
   let plus:=CriticalConfiguration.ofStationary p data (stationary γ) benchmark_positive
   let minus:=CriticalConfiguration.ofStationary p (parityData data) (paired_stationary p data (stationary γ)) benchmark_positive
   (hessMatrix (hessian (plus.action p)) b).det≠0 ∧ (hessMatrix (hessian (minus.action p)) b).det≠0 ∧
    labelledVertex p data=exp (↑(γ*(20*aBoost-12*bBoost))*I) ∧
    labelledVertex p (parityData data)=exp (-↑(γ*(20*aBoost-12*bBoost))*I):=by
  obtain ⟨h,k⟩:=CriticalConfiguration.paired_determinants (shiftLabel γ 0 data) data (stationary γ) benchmark_positive benchmark_cover b
  exact ⟨h,k,plusValue γ,minusValue γ⟩

theorem quantized_normal_stationary_hessians{ι:Type*}[Fintype ι][DecidableEq ι]
    (P:NormalGeometry)(γ:ℝ)(b:Basis ι ℝ LieDomain)(cover:RapidityCover P.spinFrame):
    ∃(D:VertexDatum)(pos:∀e,0<D.twoSpin e)(h:StationaryData (shiftLabel γ 0 D) D),
       D.frame=P.spinFrame ∧ D.twoSpin=P.twoSpin ∧
       let p:=shiftLabel γ 0 D
       (hessMatrix (hessian ((CriticalConfiguration.ofStationary p D h pos).action p)) b).det≠0 ∧
       (hessMatrix (hessian ((CriticalConfiguration.ofStationary p (parityData D) (paired_stationary p D h) pos).action p)) b).det≠0:=by
  obtain ⟨D⟩:=P.resolved
  have positive(e:Face):0<D.D.twoSpin e:=by
    rw [D.spin];have z:=P.spin_sine e
    have nz:P.orientation e*P.sine e≠0:=mul_ne_zero (P.orientation_ne e) (P.sine_ne e)
    by_contra! bad;have n:P.twoSpin e=0:=Nat.eq_zero_of_le_zero bad
    rw [n,Nat.cast_zero,zero_div] at z;exact nz z
  exact ⟨D.D,positive,P.solution D γ,D.frame,D.spin,CriticalConfiguration.paired_determinants _ D.D (P.solution D γ) positive (D.frame ▸ cover) b⟩

#print axioms benchmark_gram
#print axioms paired_regge_hessian
#print axioms quantized_normal_stationary_hessians
end
end LQG.SpinFoam.GroupHessian
