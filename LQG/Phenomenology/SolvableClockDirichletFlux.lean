import LQG.Phenomenology.SolvableClockVolumeFront

/-! # Complex spectral continuation of the actual positive-volume row
Multiplication by √N turns the original order-two Jacobi eigenrow into
a first order Dirichlet flux pair. The zero-volume boundary supplies
F₀=1/2. The resulting transfer will control all normalizable positive-
frequency states with a positive volume moment, in a disk at k=0. -/
namespace LQG.Phenomenology.ClockReturn.Dirichlet
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityWeyl
open LQG.Phenomenology.DensityVolume Real Complex Polynomial
noncomputable section

def mode (k:ℂ)(n:ℕ):ℂ:=((statePoly n).map Complex.ofRealHom).eval (k^2)
def U (k:ℂ)(n:ℕ):ℂ:=(siteWeight n:ℂ)*mode k n
def F (k:ℂ):ℕ→ℂ
  | 0=>1/2
  | n+1=>(edge (n+1):ℂ)*(U k (n+1)-U k n)

theorem origin (k:ℂ):U k 0=1 ∧ F k 0=1/2:=by simp [U,F,mode,statePoly,siteWeight]

theorem p0 (k:ℂ):(off 0:ℂ)*mode k 1=(diag 0:ℂ)-k^2:=by
  unfold mode;simp only [statePoly,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_sub,map_X,eval_mul,eval_C,eval_sub,eval_X,Complex.ofRealHom_eq_coe,ofReal_inv]
  field_simp [show (off 0:ℂ)≠0 by exact_mod_cast (off_pos 0).ne']

theorem p2 (k:ℂ)(n:ℕ):(off (n+1):ℂ)*mode k (n+2)=
    ((diag (n+1):ℂ)-k^2)*mode k (n+1)-(off n:ℂ)*mode k n:=by
  conv_lhs=>rw [mode,statePoly]
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_sub,map_X,eval_mul,eval_C,eval_sub,eval_X,Complex.ofRealHom_eq_coe,ofReal_inv]
  unfold mode;field_simp [show (off (n+1):ℂ)≠0 by exact_mod_cast (off_pos (n+1)).ne']

private theorem flux_algebra {K l r N a b c X Y Z:ℂ}
    (hv:b^2=N)(hN:N≠0)(hsum:l+r=2*N)
    (h:r*b*c*Z=(2*N^2-K)*Y-l*a*b*X):
    r*(c*Z-b*Y)=l*(b*Y-a*X)-K*(b*Y)/N:=by
  field_simp [hN]
  linear_combination b*h + (r*c*Z+l*a*X)*hv.symm - N*b*Y*hsum

theorem current_step (k:ℂ)(n:ℕ):F k (n+1)=F k n - k^2*U k n/((n:ℂ)+1):=by
  cases n with
  | zero=>
    have h:=p0 k
    have hw:siteWeight 0=1:=by norm_num [siteWeight]
    unfold off diag at h;rw [hw] at h;push_cast at h
    rw [F,F,(origin k).1];unfold U;norm_num [edge] at h ⊢;linear_combination h
  | succ n=>
    rw [F,F];unfold U
    apply flux_algebra (K:=k^2)
    · convert! weight_square (n+1) using 1
    · exact_mod_cast (show (n:ℝ)+1+1≠0 by positivity)
    · unfold edge;push_cast;ring
    · convert! p2 k n using 1 <;> simp only [off,diag] <;> push_cast <;> ring

theorem position_step (k:ℂ)(n:ℕ):U k (n+1)=U k n+F k (n+1)/(edge (n+1):ℂ):=by
  rw [F];field_simp [show (edge (n+1):ℂ)≠0 by exact_mod_cast (edge_pos _).ne'];ring

end
end LQG.Phenomenology.ClockReturn.Dirichlet
#print axioms LQG.Phenomenology.ClockReturn.Dirichlet.current_step
