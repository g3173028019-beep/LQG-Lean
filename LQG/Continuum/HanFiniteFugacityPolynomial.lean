import LQG.Continuum.HanOriginalSignedBulk
import Mathlib.LinearAlgebra.Lagrange
/-! Exact positive-node interpolation for Han's *unnormalized* finite
stack. Its degree, as a polynomial in the fugacity, is at most the
number of faces times ⌊A/3⌋. All seven noncompact frame integrations
remain. Positive interpolation nodes, where absolute integrability was
proved, avoid integrating each arbitrary singular coefficient in isolation. -/
noncomputable section
open Polynomial Finset MeasureTheory
open scoped Polynomial NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar HanFace
def particles {A:ℕ}(N:Occupation A):ℕ:=∑i,(N i).val
theorem particles_bound {A:ℕ}{N:Occupation A}(h:N∈states A):particles N ≤ A/3:=by
  have low:3*particles N ≤ energy N:=by
    unfold particles energy;rw [mul_sum];apply sum_le_sum;intro i _
    have c:3 ≤ cas (i.val+1):=by unfold cas;nlinarith
    simpa only [Nat.mul_comm 3] using Nat.mul_le_mul_left (N i).val c
  have hi:energy N ≤ A:=(mem_filter.mp h).2.2
  omega
def facePoly (A:ℕ)(z:Fin A→ℝ):ℝ[X]:=
 ∑N∈states A,monomial (particles N) ((weight 1 N)*∏i,z i^(N i).val)
theorem facePoly_degree (A:ℕ)(z:Fin A→ℝ):(facePoly A z).natDegree ≤ A/3:=
 natDegree_sum_le_of_forall_le _ _ (fun N h=>(natDegree_monomial_le _).trans (particles_bound h))
theorem fugacity_weight {A:ℕ}(l:ℝ)(N:Occupation A):weight l N=(weight 1 N)*l^(particles N):=by
  unfold weight particles
  simp only [one_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum];ring
theorem facePoly_observation (A:ℕ)(l:ℝ)(z:Fin A→ℝ):
 (↑((facePoly A z).eval l):ℂ)=rawObservation A l (fun i=>(z i:ℂ)):=by
  unfold facePoly rawObservation
  rw [eval_finsetSum];simp only [eval_monomial,Complex.ofReal_sum];apply sum_congr rfl;intro N _
  rw [fugacity_weight l N];push_cast;ring
variable {V:Type*}[Fintype V][AddCommGroup V]
def latticePoly (δ:Axis→V)(A:ℕ)(g:ℝ)(p:Both V):ℝ[X]:=
 ∏v:V,∏d:Plane,facePoly A (fun i=>(readSpin δ v d (i.val+1) g (fieldOf p.1) p.2).re)
def polynomialCap (V:Type*)[Fintype V](A:ℕ):ℕ:=Fintype.card V*(6*(A/3))
theorem latticePoly_degree (δ:Axis→V)(A:ℕ)(g:ℝ)(p:Both V):(latticePoly δ A g p).natDegree ≤ polynomialCap V A:=by
  unfold latticePoly
  apply (natDegree_prod_le _ _).trans
  calc _ ≤ ∑_v:V,(6*(A/3)):=sum_le_sum fun v _=> (natDegree_prod_le _ _).trans (by
         calc _ ≤ ∑_d:Plane,(A/3):=sum_le_sum fun d _=>facePoly_degree .. 
              _=_:=by simp [Plane])
       _=_:=by simp [polynomialCap]
theorem latticePoly_observation (δ:Axis→V)(A:ℕ)(l g:ℝ)(p:Both V):
 (↑((latticePoly δ A g p).eval l):ℂ)=rawModel δ A l g p:=by
  unfold latticePoly rawModel
  simp only [eval_prod,Complex.ofReal_prod];apply prod_congr rfl;intro v _
  apply prod_congr rfl;intro d _;rw [facePoly_observation]
  apply congrArg (rawObservation A l);funext i
  exact Complex.conj_eq_iff_re.mp (actual_read_real ..)
theorem raw_lattice_polynomial_integrable (δ:Axis→V){A:ℕ}(ha:3 ≤ A){l:ℝ}(p:0<l)(g:ℝ)(c:ℝ≥0):
 Integrable (fun y=>(latticePoly δ A g y).eval l) (changedPolar V c):=by
  have I:Integrable (rawModel δ A l g) (changedPolar V c):=by
    rw [changed_polar]
    apply Integrable.smul_measure_nnreal
    exact ((arbitrary_source_integrable δ ha p g).const_mul _).congr (Filter.Eventually.of_forall (fun x=>(raw_model δ ha p g x).symm))
  have E(y:Both V):((rawModel δ A l g y).re)=(latticePoly δ A g y).eval l:=by rw [←latticePoly_observation,Complex.ofReal_re]
  exact (I.re.congr (Filter.Eventually.of_forall E))
#print axioms latticePoly_degree
#print axioms raw_lattice_polynomial_integrable
end LQG.Continuum.HanBulk
