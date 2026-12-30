import LQG.Continuum.HanFiniteFugacityPolynomial
/-! The original unnormalized, noncompact spin-foam box is a real
polynomial of bounded fugacity degree. Coefficients are controlled
through finite *positive* interpolation nodes. -/
noncomputable section
open Polynomial Finset MeasureTheory
open scoped Polynomial NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar
private def grid (D:ℕ)(i:Fin (D+1)):ℝ:=(i.val:ℝ)+1
private theorem grid_inj (D:ℕ):Set.InjOn (grid D) (↑(univ:Finset (Fin (D+1)))):=by
  intro i _ j _ h;apply Fin.ext;dsimp [grid] at h;exact_mod_cast add_right_cancel h
private theorem integrate_polynomials {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℝ[X])(D:ℕ)
 (degree:∀x,(f x).natDegree ≤ D)(I:∀i:Fin (D+1),Integrable (fun x=>(f x).eval (grid D i)) μ):
 ∃P:ℝ[X],P.natDegree ≤ D ∧ ∀l:ℝ,P.eval l=∫x,(f x).eval l ∂μ:=by
  classical
  let s:= (univ:Finset (Fin (D+1)))
  let v:=grid D
  let w:=fun i=> ∫x,(f x).eval (v i) ∂μ
  let P:=Lagrange.interpolate s v w
  have vs:Set.InjOn v (↑s):=grid_inj D
  have degP:P.degree ≤ (D:WithBot ℕ):=by
    have y:=Lagrange.degree_interpolate_le w vs;simpa only [P,s,card_univ,Fintype.card_fin,Nat.add_sub_cancel] using y
  refine ⟨P,natDegree_le_of_degree_le degP,?_⟩;intro l
  let B:=fun i=>(Lagrange.basis s v i).eval l
  have interp(x:X):(f x).eval l=∑i∈s,(f x).eval (v i)*B i:=by
    have h:(f x).degree < (#s:WithBot ℕ):=by
      apply (f x).degree_le_natDegree.trans_lt
      have z:(f x).natDegree < s.card:=by simpa [s] using Nat.lt_succ_of_le (degree x)
      exact_mod_cast z
    have ee:=congrArg (Polynomial.eval l) (Lagrange.eq_interpolate vs h)
    simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,B] using ee
  simp_rw [interp]
  rw [integral_finsetSum _ (fun i _=>(I i).mul_const (B i))]
  simp only [P,Lagrange.interpolate_apply,eval_finsetSum,eval_C,eval_mul,integral_mul_const,B,w,v]
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem integrated_fugacity (δ:Axis→V){A:ℕ}(ha:3 ≤ A)(g:ℝ)(c:ℝ≥0):
 ∃P:ℝ[X],P.natDegree ≤ polynomialCap V A ∧ ∀l:ℝ,P.eval l=rawBox δ A l g c:=by
  let F:=latticePoly δ A g;let D:=polynomialCap V A;let μ:=changedPolar V c
  have I(i:Fin (D+1)):Integrable (fun x=>(F x).eval (grid D i)) μ:=raw_lattice_polynomial_integrable δ ha (by dsimp [grid];positivity) g c
  obtain ⟨P,deg,H⟩:=integrate_polynomials μ F D (latticePoly_degree δ A g) I
  refine ⟨P,deg,?_⟩;intro l
  rw [H,rawBox]
  have e:rawModel δ A l g=(fun x=>(↑((F x).eval l):ℂ)):=by funext x;exact (latticePoly_observation δ A l g x).symm
  rw [e,integral_complex_ofReal,Complex.ofReal_re]
#print axioms integrated_fugacity
end LQG.Continuum.HanBulk
