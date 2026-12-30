import LQG.SpinFoam.DoubleExtremeStarCoherence

/-! Whole high-volume shape projections through the actual theta
identity. Finite Bessel, sewn matrix lower, and even Jacobi block
recurrence algebra. The actual recoupling bonds, spectral rank
comparison and geometric amplitude are analytic prerequisites. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem row_isometry_rightInverse {m n : Nat} (V : Fin m→Fin n→K)
    (hV : ∀i j,dotF (V i) (V j)=if i=j then 1 else 0)
    (y : Fin m→K) : analysis V (adjoint V y)=y := by
  have h : ∀i j, sumF n (fun k=>matrixTranspose V k i*matrixTranspose V k j)=
      if i=j then 1 else 0 := fun i j=>hV i j
  have he:=gram_of_orthonormal_columns (matrixTranspose V) h y
  exact he

/-- Bessel for an arbitrary finite orthonormal family, not only
a complete basis. It is used for the actual common high-volume
preimage subspace in the sewn theta tag spaces. -/
theorem orthonormal_rows_bessel {m n : Nat} (V : Fin m→Fin n→K)
    (hV : ∀i j,dotF (V i) (V j)=if i=j then 1 else 0)
    (x : Fin n→K) : normSq (analysis V x)≤normSq x := by
  let y:=analysis V x
  let z:=adjoint V y
  have hzy:analysis V z=y := row_isometry_rightInverse V hV y
  have hz:normSq z=normSq y := by
    rw [←dot_self,show z=adjoint V y by rfl,adjoint_pair,hzy,dot_self]
  have hxz:dotF x z=normSq y := by
    rw [show z=adjoint V y by rfl,adjoint_pair]
    change dotF y y=_
    rw [dot_self]
  have h0:=normSq_nonneg (fun i=>1*x i+(-1)*z i)
  rw [normSq_linear_combination,hxz,hz] at h0
  change normSq y≤normSq x
  grind

/-- The squared HS norm of ANY map bounds its summed norm on a
non-complete orthonormal family, without an output tag loss. -/
theorem matrix_on_family_floor {k m n : Nat} (M : Fin m→Fin n→K)
    (V : Fin k→Fin n→K)
    (hV : ∀i j,dotF (V i) (V j)=if i=j then 1 else 0) :
    sumF k (fun i=>normSq (analysis M (V i)))≤frobSq M := by
  unfold normSq frobSq analysis dotF
  rw [sumF_swap]
  apply sumF_mono
  intro j
  have h:=orthonormal_rows_bessel V hV (M j)
  unfold normSq analysis dotF at h
  have e:(fun i=>(sumF n (fun x=>M j x*V i x))^2) =
      (fun i=>(sumF n (fun x=>V i x*M j x))^2) := by
    funext i
    have he:(fun x=>M j x*V i x)=(fun x=>V i x*M j x) := by funext x; grind only
    rw [he]
  rw [e]
  exact h

/-- On a genuine orthonormal family contained in the right high-volume
subspace and mapped into the left high-volume subspace, the whole
projected sewing inherits its lower on every vector and its rank. -/
theorem projected_sewn_family_lower {k n : Nat}
    (M P Q : SqMatrix K n) (V : Fin k→Fin n→K) (a : K)
    (hV : ∀i j,dotF (V i) (V j)=if i=j then 1 else 0)
    (hM:∀v,a*normSq v≤normSq (analysis M v))
    (hQ:∀i,analysis Q (V i)=V i)
    (hP:∀i,analysis P (analysis M (V i))=analysis M (V i)) :
    repeatScalar a k≤frobSq (mmul (mmul P M) Q) := by
  have h1:=matrix_on_family_floor (mmul (mmul P M) Q) V hV
  rw [←sumF_const_repeated]
  apply IsPreorder.le_trans _ _ _ _ h1
  apply sumF_mono
  intro i
  have e:analysis (mmul (mmul P M) Q) (V i)=analysis M (V i) := by
    change analysis (composeRows (composeRows P M) Q) (V i)=analysis M (V i)
    rw [compose_analysis,compose_analysis,hQ i,hP i]
  rw [e]
  have hu:normSq (V i)=1 := by
    have t:=hV i i
    rw [dot_self] at t
    simpa using t
  have h:=hM (V i)
  rw [hu,Semiring.mul_one] at h
  exact h

/-- Coercive even constant-chain recurrence bound.
The alternating discrete inverse is estimated in squared norm
without choosing a square root in the ordered field. -/
theorem even_chain_step (m P x y : K)
    (hm:0<m) (h:x^2≤m*P) :
    (y-x)^2≤(m+1)*(P+y^2) := by
  have s:=OrderedRing.sq_nonneg (a:=x+m*y)
  have e:(x+m*y)^2=x^2+2*x*m*y+m^2*y^2 := by grind only
  rw [e] at s
  have z : 0≤m*(P+m*y^2+2*x*y) := by grind only
  by_cases q:(y-x)^2≤(m+1)*(P+y^2)
  · exact q
  · have q':(m+1)*(P+y^2)<(y-x)^2 := by grind
    have q2:P+m*y^2+2*x*y<0 := by grind only
    have q3:=OrderedRing.mul_lt_mul_of_pos_left q2 hm
    rw [Semiring.mul_zero] at q3
    grind

theorem repeat_one_positive (n : Nat) : 0<repeatScalar (1:K) (n+1) := by
  induction n with
  | zero => simp only [repeatScalar]; grind
  | succ n ih =>
    simp only [repeatScalar] at ih ⊢
    grind

/-- An alternating prefix y_n-x_(n-1) is bounded by its accumulated
source energy. The two parity strings of the physical even Jacobi
chain obey exactly this recurrence, in opposite directions. -/
theorem constant_bidiagonal_prefix_bound (x y : Nat→K)
    (h0:x 0=y 0) (hstep:∀n,x (n+1)=y (n+1)-x n) (n : Nat) :
    (x n)^2≤repeatScalar (1:K) (n+1)*prefixEnergy (fun i=>(y i)^2) (n+1) := by
  induction n with
  | zero => rw [h0]; simp only [repeatScalar,prefixEnergy]; grind
  | succ n ih =>
    rw [hstep n]
    have h:=even_chain_step (repeatScalar (1:K) (n+1))
      (prefixEnergy (fun i=>(y i)^2) (n+1)) (x n) (y (n+1))
      (repeat_one_positive n) ih
    simpa only [repeatScalar,prefixEnergy] using h

/-- Integer ledger for the physical low-volume eigenvalue count.
The two endpoint windows, final short block, and maximum rank cost
of the deleted links are all counted explicitly. -/
theorem high_volume_rank_count (d endpoints rest breaks low : Nat)
    (hd:128≤d) (he:16*endpoints≤d) (hr:16*rest≤d)
    (hb:128*breaks≤d+384)
    (hl:low≤endpoints+rest+4*breaks) : 4*low≤d := by
  omega

theorem high_volume_intersection_lower (d rL rR t : Nat)
    (hL:3*d≤4*rL) (hR:3*d≤4*rR)
    (hDim:rL+rR≤d+t) : d≤2*t := by
  omega

/-- Stronger rank ledger for the regular coherent shape POVM:
choose even blocks of length 512 and sufficiently small endpoint
windows. The actual cutoff can be taken once, uniformly on ratios. -/
theorem low_volume_rank_sixteenth (d endpoints rest breaks low : Nat)
    (hd:512≤d) (he:128*endpoints≤d) (hr:128*rest≤d)
    (hb:512*breaks≤d+1536)
    (hl:low≤endpoints+rest+4*breaks) : 16*low≤d := by
  omega

def badFlagCount {n : Nat} (bad : Fin n→Bool) : K :=
  sumF n (fun i=>if bad i then 1 else 0)

/-- Trace of a positive measurement effect controls the dimension
with bad-effect eigenvalue above the threshold. -/
theorem effect_bad_count {n : Nat} (e : Fin n→K)
    (bad : Fin n→Bool) (theta : K)
    (he:∀i,0≤e i) (hbad:∀i,bad i=true→theta≤e i) :
    theta*badFlagCount bad≤sumF n e := by
  unfold badFlagCount
  rw [←sumF_mul_left]
  apply sumF_mono
  intro i
  cases h:bad i
  · simp only [Bool.false_eq_true,ite_false,Semiring.mul_zero]
    exact he i
  · simp only [ite_true,Semiring.mul_one]
    exact hbad i h

/-- Finite scalar squared separation used in the coherent POVM
Chebyshev estimate for a high-volume eigenvector. -/
theorem high_classical_separation (lambda x nu : K)
    (hn:0<nu) (hL:nu≤lambda)
    (hX:x≤nu/2) : (nu/2)^2≤(x-lambda)^2 := by
  have h2:0<(2:K) := by grind
  have hi:0<(2:K)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr h2
  have h3:0<nu/2 := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos hn hi
  have hne:(2:K)≠0 := by grind
  have e:(2:K)*(2:K)⁻¹=1 := Field.mul_inv_cancel hne
  have hN:nu/2+nu/2=nu := by rw [Field.div_eq_mul_inv]; grind only
  have hgap:nu/2≤lambda-x := by grind
  have hgap0:0≤lambda-x := by grind
  have a:=OrderedRing.mul_le_mul_of_nonneg_right hgap (Preorder.le_of_lt h3)
  have b:=OrderedRing.mul_le_mul_of_nonneg_left hgap hgap0
  grind only

/-- Weighted bad-outcome probability bounded by its squared
distance-to-eigenvalue moment. The continuum POVM analogue is
Chebyshev and uses the same positive form comparison. -/
theorem povm_bad_moment {n : Nat} (w val : Fin n→K) (bad : Fin n→Bool)
    (lambda nu eps : K) (hW:∀i,0≤w i) (hn:0<nu) (hL:nu≤lambda)
    (hb:∀i,bad i=true→val i≤nu/2)
    (hm:sumF n (fun i=>w i*(val i-lambda)^2)≤eps) :
    (nu/2)^2*sumF n (fun i=>if bad i then w i else 0)≤eps := by
  rw [←sumF_mul_left]
  apply IsPreorder.le_trans _ _ _ _ hm
  apply sumF_mono
  intro i
  cases h:bad i
  · simp only [Bool.false_eq_true,ite_false,Semiring.mul_zero]
    exact OrderedRing.mul_nonneg (hW i) OrderedRing.sq_nonneg
  · simp only [ite_true]
    have e:=high_classical_separation lambda (val i) nu hn hL (hb i h)
    have a:=OrderedRing.mul_le_mul_of_nonneg_right e (hW i)
    grind only

#print axioms low_volume_rank_sixteenth
#print axioms effect_bad_count
#print axioms povm_bad_moment

#print axioms row_isometry_rightInverse
#print axioms orthonormal_rows_bessel
#print axioms matrix_on_family_floor
#print axioms projected_sewn_family_lower
#print axioms even_chain_step
#print axioms constant_bidiagonal_prefix_bound
#print axioms high_volume_rank_count
#print axioms high_volume_intersection_lower
end LQG.SpinFoam.PrincipalGramAlgebra
