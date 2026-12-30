import LQG.SpinFoam.PortLowestBeta

/-! Exact CP¹ norms of every magnetic weight. Two indices count the powers
of the two homogeneous coordinates. The one-coordinate radial integral is
extended by Pascal's finite difference; no approximation at either pole. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Set
noncomputable section

def betaKernel (k l:ℕ)(t:ℝ):ℝ:=t^k/(1+t)^(k+l+2)
theorem beta_difference (k l:ℕ){t:ℝ}(ht:0≤t):
   betaKernel k (l+1) t= betaKernel k l t - betaKernel (k+1) l t:=by
  have hp:1+t≠0:=by positivity
  simp only [betaKernel,show k+(l+1)+2=k+l+2+1 by omega,show k+1+l+2=k+l+2+1 by omega,pow_succ]
  field_simp [hp] <;> ring

theorem magnetic_beta_integral (k l:ℕ):
  IntegrableOn (betaKernel k l) (Ioi (0:ℝ)) ∧
  (∫t in Ioi (0:ℝ),betaKernel k l t)=(k.factorial:ℝ)*l.factorial/(k+l+1).factorial:=by
  induction l generalizing k with
  | zero =>
    obtain ⟨h,e⟩:=LightlikePort.radial_integral k
    constructor
    · exact h
    · simp only [betaKernel,Nat.add_zero,e,Nat.factorial_zero,Nat.cast_one,mul_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add]
      field_simp
  | succ l ih =>
    obtain ⟨iK,a⟩:=ih k
    obtain ⟨iL,b⟩:=ih (k+1)
    have E : betaKernel k (l+1) =ᵐ[volume.restrict (Ioi (0:ℝ))] fun t=>betaKernel k l t-betaKernel (k+1) l t:=by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      exact beta_difference k l (le_of_lt ht)
    refine ⟨(iK.sub iL).congr E.symm,?_⟩
    rw [integral_congr_ae E,integral_sub iK iL,a,b,show k+(l+1)+1=(k+l+1)+1 by omega,
      show k+1+l+1=(k+l+1)+1 by omega,Nat.factorial_succ (k+l+1),Nat.factorial_succ k,Nat.factorial_succ l]
    push_cast
    have F:0<((k+l+1).factorial:ℝ):=by positivity
    field_simp <;> ring

theorem radial_magnetic_norm {n k:ℕ}(hk:k≤n):
  ((n:ℝ)+1)*(n.choose k:ℝ)*(∫t in Ioi (0:ℝ),t^k/(1+t)^(n+2))=1:=by
  obtain ⟨h,e⟩:=magnetic_beta_integral k (n-k)
  have t:k+(n-k)=n:=by omega
  simp only [betaKernel,t] at e
  have C:(n.choose k:ℝ)*k.factorial*(n-k).factorial=n.factorial:=by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [e,Nat.factorial_succ]
  push_cast
  have F:0<(n.factorial:ℝ):=by positivity
  field_simp
  exact C

#print axioms radial_magnetic_norm
end
end LQG.SpinFoam.Magnetic
