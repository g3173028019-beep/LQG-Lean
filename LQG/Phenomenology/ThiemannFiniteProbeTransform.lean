import Std

/-! # Exact finite-volume preparation polynomial for arbitrary Bessel order
Let p=1/γ, ℓ=arsinh(p), y=tanh ℓ=1/√(1+γ²), and
Fν(p)=exp(−νℓ)/cosh(ℓ). The input is the genuine Bessel Laplace transform.
P_j=pʲ∂ᵖʲFν/Fν obeys P₀=1 and
P_{j+1}=y(1−y²)∂ᵧP_j−(j+y²+ν y)P_j.
This executable integer recurrence computes the *actual* coefficient of
every monomial ν^a y^b. Its leading term is (−yν)ʲ, proved for all orders.
The normalized Laguerre site contributes a further finite binomial sum. -/
namespace LQG.Phenomenology.TRFiniteProbe

def coeff : Nat→Nat→Nat→Int
| 0,a,b => if a=0 ∧ b=0 then 1 else 0
| j+1,a,b =>
    (Int.ofNat b-Int.ofNat j)*coeff j a b
    -(if 2≤b then Int.ofNat (b-1)*coeff j a (b-2) else 0)
    -(if 1≤a ∧ 1≤b then coeff j (a-1) (b-1) else 0)

theorem above_degree {j a:Nat}(lt:j<a)(b:Nat):coeff j a b=0:=by
  induction j generalizing a b with
  | zero=>simp [coeff,show a≠0 by omega]
  | succ j ih=>
    simp only [coeff,ih (show j<a by omega),Int.mul_zero]
    by_cases w:2≤b
    · rw [ite_eq_left w]
      by_cases p:1≤a ∧ 1≤b
      · rw [ite_eq_left p,ih (show j<a-1 by omega)];omega
      · rw [ite_eq_right p];omega
    · rw [ite_eq_right w]
      by_cases p:1≤a ∧ 1≤b
      · rw [ite_eq_left p,ih (show j<a-1 by omega)];omega
      · rw [ite_eq_right p];omega

def sign : Nat→Int
| 0=>1
| j+1=> -sign j

theorem sign_ne_zero(j:Nat):sign j≠0:=by
  induction j with
  | zero=>decide
  | succ j ih=>simp [sign,ih]

/-- Leading degree in ν and unique coefficient in y. Nonzero for every
physical γ>0. Thus no two volume labels of distinct degree can introduce
a spurious linear dependence into the finite preparation basis. -/
theorem leading (j b:Nat):coeff j j b=if b=j then sign j else 0:=by
  induction j generalizing b with
  | zero=>simp [coeff,sign]
  | succ j ih=>
    rw [coeff,above_degree (Nat.lt_succ_self _)]
    by_cases w:2≤b
    · rw [ite_eq_left w,above_degree (Nat.lt_succ_self _)]
      rw [ite_eq_left (show 1≤j+1 ∧ 1≤b by omega),show j+1-1=j by omega,ih]
      by_cases a:b=j+1
      · rw [ite_eq_left a,ite_eq_left (show b-1=j by omega)];simp [sign]
      · rw [ite_eq_right a,ite_eq_right (show b-1≠j by omega)];simp
    · rw [ite_eq_right w]
      cases b with
      | zero=>simp
      | succ v=>
        rw [ite_eq_left (show 1≤j+1 ∧ 1≤v+1 by omega)]
        simp only [Nat.add_one_sub_one,ih]
        by_cases a:v=j
        · subst v;simp [sign]
        · simp [a]

def binom : Nat→Nat→Nat
| _,0=>1
| 0,_+1=>0
| n+1,k+1=>binom n k+binom n (k+1)

def factorial : Nat→Nat
| 0=>1
| k+1=>(k+1)*factorial k

/-- Coefficient of ν^a y^b in √n bₙ(ν)/b₁(ν); 'site' is the
zero-based index, so the actual printed volume label is 4(site+1). -/
def scaledCoeff (site a b:Nat):Int:=
  ((List.range (site+1)).map (fun j =>
    Int.ofNat (binom (site+1) (j+1)*2^j*(factorial site / factorial j)) *
    coeff j a b)).sum

def siteCoeff (site a b:Nat):Rat := (scaledCoeff site a b:Rat)/(factorial site:Rat)

theorem first_two :
    scaledCoeff 0 0 0=1 ∧ scaledCoeff 1 0 0=2 ∧
    scaledCoeff 1 0 2= -2 ∧ scaledCoeff 1 1 1= -2:=by decide +kernel

/-- Clear the denominator 2! at label ν=12. Its actual leading monomial is
2 y²κ². -/
theorem third_lead :scaledCoeff 2 2 2=4 ∧ scaledCoeff 2 2 1=0:=by decide +kernel

end LQG.Phenomenology.TRFiniteProbe
#print axioms LQG.Phenomenology.TRFiniteProbe.above_degree
#print axioms LQG.Phenomenology.TRFiniteProbe.leading
#print axioms LQG.Phenomenology.TRFiniteProbe.first_two
