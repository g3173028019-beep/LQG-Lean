import LQG.SpinFoam.BoostInteriorTail
import LQG.SpinFoam.MagneticWeylReflection

/-! Exact asymptotic density and coefficient of the linearly divergent
fixed-spin radial return, not only a lower bound. Both extreme channels
survive. The kernel calculation keeps every other magnetic label. -/
namespace LQG.SpinFoam.Magnetic
open Finset Filter Set Complex Laplace
open scoped Topology
noncomputable section

theorem outgoing_modulus (γ:ℝ){n:ℕ}(hn:0<n):
   (‖outgoingCoeff γ n‖/2)^2=((n:ℝ)+1)^2/((n:ℝ)^2*(1+γ^2)):=by
  let g:ℂ:=1+(γ:ℂ)*I
  have N:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn.ne'
  have G:g≠0:=by intro h;have t:=congrArg re h;simp [g,mul_re] at t
  have C:outgoingCoeff γ n=2*((n:ℂ)+1)/((n:ℂ)*g):=by
    unfold outgoingCoeff outgoingPower;change ((n:ℂ)+1)*(-1/(-1-(n:ℂ)/2*g+1))=_
    rw [show -1-(n:ℂ)/2*g+1= -((n:ℂ)*g)/2 by ring];field_simp
  have gs:‖g‖^2=1+γ^2:=by simp [g,←normSq_eq_norm_sq,normSq_apply,mul_re,mul_im];ring
  rw [C,norm_div,norm_mul,norm_mul,norm_ofNat,norm_natCast,div_pow,div_pow,mul_pow,mul_pow,gs,
    show (n:ℂ)+1=↑((n:ℝ)+1) by norm_cast,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  ring

theorem finite_spin_radial_limit (γ:ℝ){n:ℕ}(hn:0<n):
  Tendsto (radialReturn γ n) atTop (𝓝 (2*((n:ℝ)+1)^2/((n:ℝ)^2*(1+γ^2)))):=by
  let w(R:ℝ)(k:ℕ):=Real.sinh R^2*‖magneticTransfer γ (R/2) n k‖^2
  let L:ℝ:=(‖outgoingCoeff γ n‖/2)^2
  let target(k:ℕ):=if k=0 then L else if k=n then L else 0
  have e(k:ℕ)(hk:k∈range (n+1)):Tendsto (fun R=>w R k) atTop (𝓝 (target k)):=by
    by_cases h:k=0
    · subst k;simpa only [target,if_pos rfl] using edge_return_limit γ hn
    by_cases h':k=n
    · subst k
      have H:=edge_return_limit γ hn
      have flipEq (R:ℝ):w R n=w R 0:=by
        have c:=conjugate_magnetic_weights γ (R/2) (n:=n) (k:=0) (Nat.zero_le _)
        simp only [Nat.sub_zero] at c;unfold w;rw [c,norm_conj]
      simpa only [flipEq,target,if_neg h,if_true,ite_true] using H
    have H:=(sinh_scaled_exp.mul (scaled_interior γ (Nat.pos_of_ne_zero h) (by have a:=mem_range.mp hk;omega : k<n))).pow 2
    simp only [mul_zero,zero_pow (by decide : 2≠0)] at H
    simp only [target,h,h',↓reduceIte]
    apply H.congr;intro R;unfold w;field_simp
  have T:=tendsto_finsetSum (range (n+1)) e
  have S:(∑k∈range (n+1),target k)=L+L:=by
    have eval(k:ℕ):target k=(if k=0 then L else 0)+(if k=n then L else 0):=by
      by_cases h:k=0 <;> by_cases j:k=n <;> simp_all [target]
    simp only [eval,sum_add_distrib,sum_ite_eq',Finset.mem_range]
    simp [Nat.succ_pos]
  rw [S,show L+L=2*((n:ℝ)+1)^2/((n:ℝ)^2*(1+γ^2)) by dsimp [L];rw [outgoing_modulus γ hn];ring] at T
  exact T.congr (fun R=>by simp [radialReturn,w,Finset.mul_sum])
#print axioms outgoing_modulus
#print axioms finite_spin_radial_limit
end
end LQG.SpinFoam.Magnetic
