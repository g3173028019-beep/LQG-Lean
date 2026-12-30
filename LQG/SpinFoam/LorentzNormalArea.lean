import LQG.SpinFoam.BenchmarkGroupRigidity

/-! The rigidity determinant does not rely on a symmetric 5:2 numerical
accident. In the rest frame of one tetrahedron it equals exactly twice
the Euclidean squared area of the parallelogram of the two other
spatial normals. Their time components drop out for arbitrary Lorentzian
normals. Three noncoplanar timelike normals give positive squared area. -/
namespace LQG.SpinFoam.GroupHessian
open Matrix Complex Benchmark
noncomputable section

def spaceAxis(u:Spatial):Mat2:=hermitianFour (0,u)
def gramConst(N M:Four):ℝ:=N.1*M.1-eu N.2 M.2
def faceAxis(N M:Four):Mat2:=(hermitianFour N).adjugate*hermitianFour M-(gramConst N M:ℂ) • 1
def areaSq(u v:Spatial):ℝ:=eu u u*eu v v-(eu u v)^2
theorem area_squared(u v:Spatial):areaSq u v=
    (u.2.1*v.2.2-u.2.2*v.2.1)^2+(u.2.2*v.1-u.1*v.2.2)^2+(u.1*v.2.1-u.2.1*v.1)^2:=by unfold areaSq eu;ring
theorem spatial_normal_trace(u:Spatial):(spaceAxis u).trace=0:=by simp [spaceAxis,hermitianFour,trace_fin_two]
theorem pair_trace(N M:Four):(faceAxis N M).trace=0:=by
  apply Complex.ext <;> simp [trace_fin_two,faceAxis,gramConst,eu,hermitianFour,adjugate_fin_two_of,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im] <;>ring
theorem three_normal_area(N M:Four):
    (threeAxes (spaceAxis N.2) (spaceAxis M.2) (faceAxis N M)).det=(2*areaSq N.2 M.2:ℝ):=by
  apply Complex.ext <;> simp [threeAxes,spaceAxis,faceAxis,det_fin_three,gramConst,eu,areaSq,pow_two,hermitianFour,adjugate_fin_two_of,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im] <;>ring
theorem normal_ranks_nonzero(N M:Four)(area:0<areaSq N.2 M.2):
   (threeAxes (spaceAxis N.2) (spaceAxis M.2) (faceAxis N M)).det≠0:=by
  rw [three_normal_area];exact_mod_cast (mul_pos (by norm_num:0<(2:ℝ)) area).ne'
theorem traceless_commuter_nonzero(X B:Mat2)(x:X.trace=0)(b:B.trace=0)(nz:B≠0)(comm:X*B=B*X):
    ∃s:ℂ,X=s • B:=by
  by_cases q:B 0 1≠0
  · exact tracefree_commuter X B x b q comm
  by_cases p:B 1 0≠0
  · have C:Xᵀ*Bᵀ=Bᵀ*Xᵀ:=by simpa only [transpose_mul] using congrArg Matrix.transpose comm.symm
    obtain ⟨s,S⟩:=tracefree_commuter Xᵀ Bᵀ (by simpa using x) (by simpa using b) p C
    exact ⟨s,by simpa using congrArg Matrix.transpose S⟩
  push_neg at p q
  rw [trace_fin_two] at x b
  have m:B 0 0≠0:=by
    intro eq;apply nz;ext i j;fin_cases i <;>fin_cases j
    · exact eq
    · exact q
    · exact p
    · change B 1 1=0;linear_combination b-eq
  have E(i j:Fin 2):X i 0*B 0 j+X i 1*B 1 j=B i 0*X 0 j+B i 1*X 1 j:=by
    simpa only [Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun A:Mat2=>A i j) comm
  have d:B 1 1= -B 0 0:=by linear_combination b
  have up:X 0 1=0:=by
    apply mul_right_cancel₀ m;change X 0 1*B 0 0=0*B 0 0
    have v:=E 0 1;rw [q,d] at v;linear_combination -v/2
  have dn:X 1 0=0:=by
    apply mul_right_cancel₀ m;change X 1 0*B 0 0=0*B 0 0
    have v:=E 1 0;rw [p,d] at v;linear_combination v/2
  refine ⟨X 0 0 / B 0 0,?_⟩
  ext i j;fin_cases i <;>fin_cases j <;>simp [smul_eq_mul,div_mul_cancel₀,m,p,q,d,up,dn]
  linear_combination x
#print axioms three_normal_area
#print axioms traceless_commuter_nonzero
end
end LQG.SpinFoam.GroupHessian
