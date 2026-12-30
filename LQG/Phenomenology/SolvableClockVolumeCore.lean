import LQG.Phenomenology.SolvableClockPhaseDiscrimination
import LQG.Phenomenology.QuantumDensityEndpointPolys
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Krylov preparation of every positive volume state by the true momentum
Rows agree site by site with Craig's symmetric positive-volume Θ/(12πG).
The operator below is algebraic on sequences; all stated ket preparations
are finitely supported. No boundedness of Θ on ℓ² is assumed. -/
namespace LQG.Phenomenology.ClockReturn.Site
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityVolume
open Real Polynomial
noncomputable section

abbrev Core:=ℕ→ℝ
def ket (n:ℕ):Core:=fun j=>if j=n then 1 else 0
def diag (n:ℕ):ℝ:=2*((n+1:ℕ):ℝ)^2
def off (n:ℕ):ℝ:=edge (n+1)*siteWeight n*siteWeight (n+1)
def embed (u:Core):Tape | 0=>0 | n+1=>(u n:ℂ)
def row (u:Core):Core
  | 0=>diag 0*u 0-off 0*u 1
  | n+1=>diag (n+1)*u (n+1)-off (n+1)*u (n+2)-off n*u n

theorem off_pos (n:ℕ):0<off n:=mul_pos (mul_pos (edge_pos _) (weight_pos _)) (weight_pos _)

theorem craig_matrix_row (u:Core)(n:ℕ):jacobi (embed u) n=((row u n:ℝ):ℂ):=by
  cases n <;> unfold jacobi row off diag embed siteWeight <;> push_cast <;> ring

def theta:Module.End ℝ Core where
  toFun:=row
  map_add' f g:=by ext n;cases n <;> simp [row] <;> ring
  map_smul' r f:=by ext n;cases n <;> simp [row,smul_eq_mul] <;> ring

theorem finite_core {u:Core}{N:ℕ}(hu:∀j,N<j→u j=0):∀j,N+1<j→theta u j=0:=by
  intro j hj;cases j with
  | zero=>omega
  | succ n=>change row u (n+1)=0;rw [row,hu n (by omega),hu (n+1) (by omega),hu (n+2) (by omega)];ring

theorem first_column:theta (ket 0)=diag 0 • ket 0-off 0 • ket 1:=by
  funext n;cases n with
  | zero=>simp [theta,row,ket,smul_eq_mul]
  | succ j=>cases j <;> simp [theta,row,ket,smul_eq_mul]

theorem next_column (n:ℕ):theta (ket (n+1))=
    diag (n+1) • ket (n+1)-off (n+1) • ket (n+2)-off n • ket n:=by
  funext j;cases j with
  | zero=>cases n <;> simp [theta,row,ket,smul_eq_mul]
  | succ j=>
    by_cases h₀:j=n
    · subst j;simp [theta,row,ket,smul_eq_mul]
    · by_cases h₁:j+1=n
      · subst n;simp [theta,row,ket,smul_eq_mul,show j≠j+1+1 by omega]
      · by_cases h₂:n+1=j
        · subst j;simp [theta,row,ket,smul_eq_mul,h₁]
        · have h₃:j≠n+1:=Ne.symm h₂
          simp [theta,row,ket,smul_eq_mul,h₀,h₁,h₃]

def statePoly:ℕ→ℝ[X]
  | 0=>1
  | 1=>C (off 0)⁻¹*(C (diag 0)-X)
  | n+2=>C (off (n+1))⁻¹*((C (diag (n+1))-X)*statePoly (n+1)-C (off n)*statePoly n)

theorem actual_site_preparation (n:ℕ):(aeval theta (statePoly n)) (ket 0)=ket n:=by
  induction n using Nat.twoStepInduction with
  | zero=>simp [statePoly]
  | one=>
    rw [statePoly,map_mul,map_sub,aeval_C,aeval_C,aeval_X]
    change (off 0)⁻¹ • (diag 0 • ket 0-theta (ket 0))=ket 1
    rw [first_column,sub_sub_cancel,inv_smul_smul₀ (off_pos 0).ne']
  | more n ih ih'=>
    rw [statePoly,map_mul,map_sub,map_mul,map_mul,map_sub,aeval_C,aeval_C,aeval_C,aeval_X]
    change (off (n+1))⁻¹ • (diag (n+1) • (aeval theta (statePoly (n+1))) (ket 0)-
       theta ((aeval theta (statePoly (n+1))) (ket 0))-off n • ((aeval theta (statePoly n)) (ket 0)))=ket (n+2)
    rw [ih,ih',next_column,show diag (n+1) • ket (n+1)-(diag (n+1) • ket (n+1)-off (n+1) • ket (n+2)-off n • ket n)-off n • ket n=off (n+1) • ket (n+2) by abel,inv_smul_smul₀ (off_pos _).ne']

end
end LQG.Phenomenology.ClockReturn.Site
#print axioms LQG.Phenomenology.ClockReturn.Site.craig_matrix_row
#print axioms LQG.Phenomenology.ClockReturn.Site.actual_site_preparation
