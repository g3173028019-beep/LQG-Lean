import LQG.SpinFoam.GeometricHessianRows
import LQG.SpinFoam.HessianBasisMatrix

/-! Lorentzian EPRL vertex nondegeneracy with an explicit geometric
hypothesis: finite positive spins, actual saturation and projective
stationarity, and a cover by noncollinear triples of future normals.
The local integrand is the product of original coherent wedge kernels.
The geometric condition and conclusion hold on both parity branches. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Finset Benchmark
open scoped Matrix BigOperators
noncomputable section
namespace CriticalConfiguration
variable (S:CriticalConfiguration)

theorem attenuation_nonpositive(e:Face)(v:LieDomain):S.attenuation e v≤0:=by
  apply le_of_eq_of_le (coupled_second (S.D.twoSpin e) (S.atlas e).a (S.atlas e).c (S.jx e v) (S.jy e v) (v.2 e)).deriv
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (add_nonneg (drop_nonneg ..) (drop_nonneg ..))
theorem nonpositive(p:Face→ℝ)(v:LieDomain):(hessian (S.action p) v v).re≤0:=by
  rw [S.total_real];exact sum_nonpos (fun _ _=>S.attenuation_nonpositive _ _)
theorem no_real_null(p:Face→ℝ)(lock:LockedNormals S.D.frame)(v:LieDomain)
    (re:(hessian (S.action p) v v).re=0)(im:∀u,(hessian (S.action p) v u).im=0):v=0:=by
  rw [S.total_real] at re
  have per(e:Face):S.attenuation e v=0:=(sum_eq_zero_iff_of_nonpos (fun e _=>S.attenuation_nonpositive e v)).mp re e (mem_univ e)
  have phase(e:Face)(z:ℂ):S.angularRow p e v z=0:=by rw [←S.total_mixed];exact im _
  have cone(e:Face):(S.jx e v).c+v.2 e=0 ∧ (S.jy e v).c+v.2 e=0 ∧ (S.jx e v).b=(S.jy e v).b:=by
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (S.positive e).ne'
    apply (wedge_hessian_null k (p e) one_ne_zero (S.atlas e).c _ _ (v.2 e)).mp
    have a:=per e;have b:=phase e 1;have c:=phase e I
    simp only [attenuation,angularRow,hk] at a b c
    exact ⟨a,b,c⟩
  have zero:velocity v=0:=by
    apply lock _ (velocity_fixed v) (velocity_trace v)
    intro i j h;let e:Face:=⟨(i,j),h⟩
    exact actual_null_centralizes (S.D.nonzero e) (S.D.unitFront e) (S.D.unitBack e) (S.saturates e) (S.angular e)
      _ _ (cone e).2.2 (add_right_cancel ((cone e).1.trans (cone e).2.1.symm))
  apply velocity_detects v zero;funext e
  have h:=(cone e).1
  simp only [jx,WedgeAtlas.jet,zero,Pi.zero_apply,localVelocity,readJet,conjugate,mul_zero,zero_mul,Matrix.zero_apply,zero_add] at h
  exact h
theorem kernel_zero(p:Face→ℝ)(lock:LockedNormals S.D.frame)(x y:LieDomain)
    (zero:∀u:LieDomain,hessian (S.action p) x u+I*hessian (S.action p) y u=0):x=0 ∧ y=0:=
  complexified_radical _ (fun a b=>(S.action_smooth p).isSymmSndFDerivAt (by simp) a b) (S.nonpositive p) (S.no_real_null p lock) x y zero
theorem determinant{ι:Type*}[Fintype ι][DecidableEq ι](p:Face→ℝ)(b:Module.Basis ι ℝ LieDomain)(cover:RapidityCover S.D.frame):
   (hessMatrix (hessian (S.action p)) b).det≠0:=
  ((Matrix.isUnit_iff_isUnit_det _).mp (hessMatrix_isUnit _ b (S.kernel_zero p (invariant_lock _ cover)))).ne_zero

def ofStationary(p:Face→ℝ)(D:VertexDatum)(h:StationaryData p D)(positive:∀e,0<D.twoSpin e):CriticalConfiguration:=
  ⟨D,fun e=>(faceRatio_saturated D e).mpr ((rate_eq_one D).mp h.maximal e (positive e).ne'),h.spinor,positive⟩
theorem paired_determinants{ι:Type*}[Fintype ι][DecidableEq ι](p:Face→ℝ)(D:VertexDatum)(h:StationaryData p D)
    (pos:∀e,0<D.twoSpin e)(cover:RapidityCover D.frame)(b:Module.Basis ι ℝ LieDomain):
   (hessMatrix (hessian ((ofStationary p D h pos).action p)) b).det≠0 ∧
   (hessMatrix (hessian ((ofStationary p (parityData D) (paired_stationary p D h) pos).action p)) b).det≠0:=by
  exact ⟨determinant _ p b cover,determinant _ p b ((parity_cover D.frame).mpr cover)⟩

#print axioms kernel_zero
#print axioms paired_determinants
end CriticalConfiguration
end
end LQG.SpinFoam.GroupHessian
