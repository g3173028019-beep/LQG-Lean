import LQG.SpinFoam.BoundaryCoherentBasis
import LQG.Kinematics.HomogeneousCoordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace LQG.SpinFoam.CompactBoostDerivative
open Complex Matrix Finset
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.Edge
open scoped Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 120000

/-- Exact radial boost of the compact Hopf column, before restoring
the compact unit normalization. The first column has e^(t/2) and
e^(−t/2); the complementary column has the opposite factors. -/
def signFactor(i j:Fin 2):ℝ:=if i=j then 1/2 else -1/2
def rawBoost(g:SU2)(t:ℝ):Matrix (Fin 2) (Fin 2) ℂ:=
  Matrix.of fun i j=>((Real.exp (t*signFactor i j):ℝ):ℂ)*g.val i j

def compactMass(g:SU2)(t:ℝ):ℝ:=
  Real.exp t*normSq (g.val 0 0)+Real.exp (-t)*normSq (g.val 1 0)

lemma compactMass_zero(g:SU2):compactMass g 0=1:=by
  have h:=ray_unit g
  simpa [compactMass,ray,sizeSq] using h

lemma compactMass_deriv(g:SU2):
    HasDerivAt (compactMass g) (normSq (g.val 0 0)-normSq (g.val 1 0)) 0:=by
  have h1:=((Real.hasDerivAt_exp 0).mul_const (normSq (g.val 0 0)))
  have h2:=(((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_id (0:ℝ)).neg).mul_const (normSq (g.val 1 0)))
  convert h1.add h2 using 1
  · funext t; rfl
  · simp; ring

def strSign(l:ℕ)(a b:Lightlike.SU2.Str l):ℝ:=∑i:Fin l,signFactor (a i) (b i)

lemma rawBoost_spinMat_expansion(l:ℕ)(g:SU2)(t:ℝ)(i j:I l):
    Lightlike.SU2.spinMat l (rawBoost g t) i j=
      ∑a:Lightlike.SU2.Str l,∑b:Lightlike.SU2.Str l,
        (conj (Lightlike.SU2.emb l a i)*Lightlike.SU2.emb l b j)*
        ((Real.exp (t*strSign l a b):ℝ):ℂ)*raw (fun k=>(a k,b k)) g:=by
  unfold Lightlike.SU2.spinMat
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Lightlike.SU2.kron_apply,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have H:(∏k:Fin l,rawBoost g t (a k) (b k))=
      ((Real.exp (t*strSign l a b):ℝ):ℂ)*raw (fun k=>(a k,b k)) g:=by
    simp only [rawBoost,Matrix.of_apply,Finset.prod_mul_distrib,raw,ContinuousMap.prod_apply,entry,
      ContinuousMap.coe_mk,Function.comp_apply]
    rw [←Complex.ofReal_prod,←Real.exp_sum,←mul_sum,strSign]
  rw [H]
  ring

/-- The actual derivative of the unnormalized boost polynomial
retains exactly degree l. -/
def rawBoostDerivative(l:ℕ)(i j:I l):FunSpace:=
    ∑a:Lightlike.SU2.Str l,∑b:Lightlike.SU2.Str l,
      (conj (Lightlike.SU2.emb l a i)*Lightlike.SU2.emb l b j*(strSign l a b:ℂ)) •
        raw (fun k=>(a k,b k))

theorem raw_boost_derivative_mem(l:ℕ)(i j:I l):
    rawBoostDerivative l i j∈degree l:=by
  unfold rawBoostDerivative
  exact (degree l).sum_mem fun a _=>(degree l).sum_mem fun b _=>(degree l).smul_mem _ (ordered_mem _)


#print axioms rawBoost_spinMat_expansion
#print axioms raw_boost_derivative_mem
#print axioms compactMass_deriv
end
end LQG.SpinFoam.CompactBoostDerivative
