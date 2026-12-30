import LQG.SpinFoam.DimensionFreeCartan

/-! All magnetic weights of the actual minimal-K-space compression of one
Cartan boost. The coherent generating polynomial reconstructs the exact
projective integral, including the true Lorentzian phase. The magnetic
normalization used here removes only the common unit-modulus π cγ. -/
namespace LQG.SpinFoam.Magnetic
open Complex Finset MeasureTheory Set Laplace
open scoped ComplexConjugate
noncomputable section

def magIntegrand (γ r:ℝ)(n k:ℕ)(t:ℝ):ℂ:=weight γ r n t*(n.choose k:ℂ)*(t:ℂ)^k
def magneticTransfer (γ r:ℝ)(n k:ℕ):ℂ:=((n:ℂ)+1)*∫t in Ioi (0:ℝ),magIntegrand γ r n k t
def polarMonomial (n k:ℕ)(ξ χ:Spinor):ℂ:=(n.choose k:ℂ)*(ξ.1*conj χ.1)^(n-k)*(ξ.2*conj χ.2)^k

theorem coefficients_cancel (r:ℝ)(ξ χ:Spinor)(n k:ℕ):
   coeff n k (weightA r ξ) (weightB r ξ)*coeff n k (weightC r χ) (weightD r χ)=polarMonomial n k ξ χ*(n.choose k:ℂ):=by
  have cancel (s:ℝ):Real.exp (-s)*Real.exp s=1:=by rw [←Real.exp_add];simp
  have A: weightA r ξ*weightC r χ=ξ.1*conj χ.1:=by unfold weightA weightC;rw [mul_mul_mul_comm,←ofReal_mul,cancel];simp
  have B: weightB r ξ*weightD r χ=ξ.2*conj χ.2:=by unfold weightB weightD;rw [mul_mul_mul_comm,←ofReal_mul,mul_comm (Real.exp (r/2)),cancel];simp
  unfold coeff polarMonomial
  rw [←A,←B,mul_pow,mul_pow];ring

theorem magnetic_reconstruction (γ r:ℝ)(n:ℕ)(ξ η:Spinor):
    ((n:ℂ)+1)*(∫z:ℂ,chartDensity γ n (cartanFrame (-r)) (cartanFrame r) ξ η z)=
      (Real.pi:ℂ)*(∑k ∈ range (n+1),polarMonomial n k ξ (antipode η)*magneticTransfer γ r n k):=by
  let χ:=antipode η
  let F:=weight γ r n
  let P(k:ℕ):=polarMonomial n k ξ χ
  have term(k:ℕ)(z:ℂ): F (‖z‖^2)*
    (coeff n k (weightA r ξ) (weightB r ξ)*coeff n k (weightC r χ) (weightD r χ)*(↑(‖z‖^2):ℂ)^k)=
      (P k*(n.choose k:ℂ))*mode F k k z:=by simp only [coefficients_cancel,mode_diagonal,ofReal_pow,P];ring
  have I(k:ℕ)(hk:k∈range (n+1)):Integrable (fun z=>(P k*(n.choose k:ℂ))*mode F k k z):=by
    have l:k≤n:=by simpa [Nat.lt_succ_iff] using hk
    exact (modes_integrable γ r n l l).const_mul _
  simp_rw [symmetric_density]
  rw [project_integral (weight γ r n) _ _ _ _ n (fun k hk l hl=>modes_integrable γ r n hk hl)]
  change ((n:ℂ)+1)*(∫z:ℂ,F (‖z‖^2)*diagonalPoly n (weightA r ξ) (weightB r ξ) (weightC r χ) (weightD r χ) (‖z‖^2))=_
  simp_rw [diagonalPoly,mul_sum,term]
  rw [integral_finsetSum _ I,mul_sum]
  apply sum_congr rfl;intro k _
  rw [integral_const_mul]
  simp_rw [mode_diagonal]
  rw [polar_complex (fun t=>F t*↑(t^k))]
  unfold magneticTransfer magIntegrand
  have K(t:ℝ):weight γ r n t*(n.choose k:ℂ)*(t:ℂ)^k=(n.choose k:ℂ)*(F t*(t^k:ℝ)):=by simp [F];ring
  simp_rw [K,integral_const_mul]
  dsimp only [P,χ];ring

#print axioms magnetic_reconstruction
end
end LQG.SpinFoam.Magnetic
