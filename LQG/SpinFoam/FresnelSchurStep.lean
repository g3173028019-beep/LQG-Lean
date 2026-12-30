import LQG.SpinFoam.FresnelRegulator

/-! One scalar Gaussian pivot for an accretive complex symmetric Hessian.
The boundedness below is Hermitian (tests all complex vectors); terms of
the Schur complement inherit the very same uniform lower bound. -/
namespace LQG.SpinFoam.Fresnel
open Complex Finset Matrix Module
open scoped Matrix ComplexConjugate BigOperators
noncomputable section
variable {n:ℕ}
abbrev Sq(n:ℕ):=Matrix (Fin n) (Fin n) ℂ
def symmetric{n:ℕ}(A:Sq n):Prop:=∀i j,A i j=A j i
def tile(A:Sq (n+1)):Sq n:=fun i j=>A i.succ j.succ
def crossRow(A:Sq (n+1))(y:Fin n→ℂ):ℂ:=∑j,A 0 j.succ*y j
def reduced(A:Sq (n+1)):Sq n:=fun i j=>A i.succ j.succ-(A i.succ 0*(A 0 0)⁻¹)*A 0 j.succ
def extended(A:Sq (n+1))(y:Fin n→ℂ):Fin (n+1)→ℂ:=Fin.cons (-((A 0 0)⁻¹*crossRow A y)) y

theorem tail_mul(A:Sq (n+1))(y:Fin n→ℂ)(i:Fin n):(reduced A *ᵥ y) i=(tile A *ᵥ y) i-(A i.succ 0*(A 0 0)⁻¹)*crossRow A y:=by
  simp only [mulVec,dotProduct,reduced,tile,crossRow,mul_sum,sub_mul,sum_sub_distrib,mul_assoc]
theorem whole_first(A:Sq (n+1))(t:ℂ)(y:Fin n→ℂ):(A *ᵥ Fin.cons t y) 0=A 0 0*t+crossRow A y:=by
  simp only [mulVec,dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,crossRow]
theorem whole_tail(A:Sq (n+1))(t:ℂ)(y:Fin n→ℂ)(i:Fin n):(A *ᵥ Fin.cons t y) i.succ=A i.succ 0*t+(tile A *ᵥ y) i:=by
  simp only [mulVec,dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,tile]

theorem eliminate_first{A:Sq (n+1)}(a:A 0 0≠0)(y:Fin n→ℂ):
  (A *ᵥ extended A y) 0=0 ∧ ∀ i,(A *ᵥ extended A y) i.succ=(reduced A *ᵥ y) i:=by
  simp only [extended,whole_first,whole_tail,tail_mul,mul_neg,←mul_assoc,mul_inv_cancel₀ a,one_mul,neg_add_cancel,neg_add_eq_sub,true_and]
  exact fun _=>True.intro
theorem test_reduced{A:Sq (n+1)}(a:A 0 0≠0)(y:Fin n→ℂ):tested A (extended A y)=tested (reduced A) y:=by
  have row (i:Fin n):conj ((extended A y) i.succ)*(A *ᵥ extended A y) i.succ=conj (y i)*(reduced A *ᵥ y) i:=by
    rw [(eliminate_first a y).2 i];rfl
  unfold tested
  rw [Fin.sum_univ_succ,(eliminate_first a y).1,mul_zero,zero_add]
  exact sum_congr rfl (fun i _=>row i)
theorem mass_cons(t:ℂ)(y:Fin n→ℂ):mass (Fin.cons t y)=normSq t+mass y:=by
  rw [mass,Fin.sum_univ_succ,Fin.cons_zero];rfl
theorem pivot_real{δ:ℝ}(h:coercive δ A)(i:Fin n) :δ≤(A i i).re:=by
  let q:Fin n→ℂ:=Pi.single i 1
  have m:mass q=1:=by
    rw [mass,sum_eq_single i];simp [q]
    · intro j _ neq;simp [q,Pi.single_eq_of_ne neq]
    · simp
  have g:tested A q=A i i:=by
    rw [tested,sum_eq_single i];simp [q,Matrix.mulVec_single]
    · intro j _ neq;simp [q,Pi.single_eq_of_ne neq]
    · simp
  simpa only [m,g,mul_one] using h q
theorem reduced_coercive{δ:ℝ}(d:0<δ)(A:Sq (n+1))(h:coercive δ A):coercive δ (reduced A):=by
  have pos:0<(A 0 0).re:=d.trans_le (pivot_real h 0)
  have a:A 0 0≠0:=by intro q;rw [q,zero_re] at pos;exact lt_irrefl _ pos
  intro y;have l:=h (extended A y)
  rw [test_reduced a y,extended,mass_cons,mul_add] at l
  linarith [mul_nonneg d.le (normSq_nonneg (-((A 0 0)⁻¹*crossRow A y)))]
theorem reduced_symm(A:Sq (n+1))(h:symmetric A):symmetric (reduced A):=by
  intro i j;unfold reduced;rw [h i.succ j.succ,h i.succ 0,h j.succ 0];ring

#print axioms test_reduced
#print axioms reduced_coercive
end
end LQG.SpinFoam.Fresnel
