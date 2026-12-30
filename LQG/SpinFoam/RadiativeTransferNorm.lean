import LQG.SpinFoam.MagneticSchattenLimit
import LQG.SpinFoam.MagneticBasisTransport

/-! Forward/backward contraction of a physical boost, with finite magnetic
basis changes on both ends. At nonzero R=2r the limiting squared HS mass is
exactly 2/((1+γ²)sinh²R); at R=0 the same contraction equals n+1. -/
namespace LQG.SpinFoam.Magnetic
open Complex Finset Matrix Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section

theorem boost_hs (γ r:ℝ)(n:ℕ):
  ((boostMatrix γ r n)ᴴ*boostMatrix γ r n).trace=
    (↑(∑k∈range (n+1),‖magneticTransfer γ r n k‖^2):ℂ):=by
  rw [boostMatrix,diagonal_conjTranspose,diagonal_mul_diagonal,trace_diagonal,←Fin.sum_univ_eq_sum_range,ofReal_sum]
  apply sum_congr rfl;intro i _
  change conj (magneticTransfer γ r n i)*magneticTransfer γ r n i=↑(‖magneticTransfer γ r n i‖^2)
  simpa only [ofReal_pow] using Complex.conj_mul' (magneticTransfer γ r n i)

theorem two_sided_hs {d:ℕ}(U M V:Matrix (Fin d) (Fin d) ℂ)(hu:Uᴴ*U=1)(hv:V*Vᴴ=1):
  ((U*M*V)ᴴ*(U*M*V)).trace=(Mᴴ*M).trace:=by
  simp only [conjTranspose_mul]
  have E:Vᴴ*(Mᴴ*Uᴴ)*(U*M*V)=Vᴴ*(Mᴴ*(Uᴴ*U)*M)*V:=by simp only [mul_assoc]
  rw [E,hu,Matrix.mul_one,trace_mul_cycle,hv,Matrix.one_mul]

theorem hs_limit (γ r:ℝ)(hr:0 < separation r):
    Tendsto (fun n:ℕ=>∑k∈range (n+1),‖magneticTransfer γ r n k‖^2) atTop
      (𝓝 (2/((1+γ^2)*Real.sinh (2*r)^2))):=by
  have u:2*r≠0:=by intro h;rw [separation,h,Real.cosh_zero,sub_self,mul_zero] at hr;exact lt_irrefl _ hr
  have nz:Real.sinh (2*r)≠0:=by simpa using u
  have x:(1+γ^2)*Real.sinh (2*r)^2 > 0:=mul_pos (by positivity) (sq_pos_of_ne_zero nz)
  have T:=schatten_power_limit γ r hr (m:=2) (by omega)
  rw [ratio_norm_sq] at T
  convert T using 1
  congr 1
  field_simp <;> ring

theorem invariant_hs_limit (γ r:ℝ)(hr:0 < separation r)
    (U V:(n:ℕ)→Matrix (MagIx n) (MagIx n) ℂ)(hu:∀n,(U n)ᴴ*U n=1)(hv:∀n,V n*(V n)ᴴ=1):
    Tendsto (fun n:ℕ=>(((U n*boostMatrix γ r n*V n)ᴴ*(U n*boostMatrix γ r n*V n)).trace).re) atTop
      (𝓝 (2/((1+γ^2)*Real.sinh (2*r)^2))):=by
  simpa only [two_sided_hs _ _ _ (hu _) (hv _),boost_hs,ofReal_re] using hs_limit γ r hr
#print axioms boost_hs
#print axioms invariant_hs_limit
end
end LQG.SpinFoam.Magnetic
