import LQG.SpinFoam.RepairCompactBoostDerivativeRaw
import LQG.SpinFoam.RepairPhysicalCrossSchur
namespace LQG.SpinFoam.CompactBoostDerivative
open Complex Matrix Finset
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.Edge
open scoped Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 170000

lemma complex_exp_linear_deriv (σ:ℝ):
    HasDerivAt (fun t:ℝ=>((Real.exp (t*σ):ℝ):ℂ)) (σ:ℂ) 0:=by
  have h0:HasDerivAt (fun t:ℝ=>t*σ) σ 0:=by simpa using (hasDerivAt_id (0:ℝ)).mul_const σ
  have h1:HasDerivAt Real.exp 1 (0*σ):=by simpa using Real.hasDerivAt_exp (0:ℝ)
  have h:=h1.comp 0 h0
  simp only [one_mul,Function.comp_def] at h
  exact h.ofReal_comp

theorem raw_boost_hasDerivAt(l:ℕ)(g:SU2)(i j:I l):
    HasDerivAt (fun t=>Lightlike.SU2.spinMat l (rawBoost g t) i j)
      (rawBoostDerivative l i j g) 0:=by
  simp_rw [rawBoost_spinMat_expansion l g]
  unfold rawBoostDerivative
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro a _
  apply HasDerivAt.fun_sum
  intro b _
  exact ((complex_exp_linear_deriv (strSign l a b)).const_mul
      (conj (Lightlike.SU2.emb l a i)*Lightlike.SU2.emb l b j)).mul_const
      (raw (fun k=>(a k,b k)) g)

/-- Actual degree-two polynomial from the derivative of the compact
norm squared. SU2 column identities remove conjugate entries. -/
def compactMassDerivative : FunSpace:=entry (0,0)*entry (1,1)+entry (0,1)*entry (1,0)

theorem compact_mass_derivative_value(g:SU2):
    compactMassDerivative g=((normSq (g.val 0 0)-normSq (g.val 1 0):ℝ):ℂ):=by
  have H:=LQG.SpinFoam.Magnetic.carrier_fundamental_columns g
  unfold compactMassDerivative
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,entry,ContinuousMap.coe_mk,H.1,H.2]
  rw [Complex.ofReal_sub,Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self]
  ring

lemma product_degree {a b:ℕ}{f h:FunSpace}(hf:f∈degree a)(hh:h∈degree b):f*h∈degree (a+b):=by
  apply LinearMap.BilinMap.apply_apply_mem_of_mem_span (degree (a+b)) (Set.range (symMon (n:=a))) (Set.range (symMon (n:=b)))
     (LinearMap.mul ℂ FunSpace) _ f h hf hh
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  change mon s.val * mon t.val ∈degree (a+b)
  rw [show mon s.val * mon t.val=mon (s.val+t.val) by simp [mon]]
  exact raw_mem _ (by simp [s.2,t.2])

lemma compact_mass_derivative_degree:compactMassDerivative∈degree 2:=by
  unfold compactMassDerivative
  apply (degree 2).add_mem
  · have H:(entry (0,0)*entry (1,1))=mon ({(0,0),(1,1)}:Multiset Coord):=by simp [mon]
    rw [H];exact raw_mem _ (by decide)
  · have H:(entry (0,1)*entry (1,0))=mon ({(0,1),(1,0)}:Multiset Coord):=by simp [mon]
    rw [H];exact raw_mem _ (by decide)

def complexExponent(l:ℕ)(p:ℝ):ℂ:=Complex.I*p-1-(l:ℂ)/2

/-- Compact normalized frame flow with the exact homogeneous
principal multiplier. This expression becomes the chart boost by
normalizing the first column; no guessed sparse boost coefficient. -/
def compactBoostColumn(l:ℕ)(p:ℝ)(g:SU2)(i j:I l)(t:ℝ):ℂ:=
  ((compactMass g t:ℝ):ℂ)^(complexExponent l p)*
    Lightlike.SU2.spinMat l (rawBoost g t) i j

def compactBoostDerivative(l:ℕ)(p:ℝ)(i j:I l):FunSpace:=
  (complexExponent l p) • (compactMassDerivative*coefficientC ⟨l,i,j⟩)+rawBoostDerivative l i j

theorem actual_compact_boost_derivative_degree(l:ℕ)(p:ℝ)(i j:I l):
    compactBoostDerivative l p i j∈degree (l+2):=by
  unfold compactBoostDerivative
  apply (degree (l+2)).add_mem
  · apply (degree (l+2)).smul_mem
    rw [Nat.add_comm]
    exact product_degree compact_mass_derivative_degree (spin_mem l i j)
  · exact degree_raise l (raw_boost_derivative_mem l i j)


#print axioms raw_boost_hasDerivAt
#print axioms actual_compact_boost_derivative_degree
end
end LQG.SpinFoam.CompactBoostDerivative
