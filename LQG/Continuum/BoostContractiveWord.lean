import LQG.Continuum.BoostFaceNoncommuting
/-! Every actual normalized traced word is contractive for arbitrary
fields and every spin, not only to second order or on commuting words.
Independent unitary changes of magnetic basis preserve the exact ℓ² norm. -/
noncomputable section
open Matrix Complex Finset
open scoped BigOperators
namespace LQG.Continuum.BoostJet
open LQG.Kinematics.Graph.SpinDiff LQG.SpinFoam.Magnetic
def sizeVec {n:ℕ} (v:Fin (n+1)→ℂ):ℝ:=∑i,‖v i‖^2
def Contraction {n:ℕ} (A:Small n):Prop:=∀v,sizeVec (A*ᵥv) ≤ sizeVec v
private theorem inner_size {n:ℕ} (v:Fin (n+1)→ℂ):star v ⬝ᵥ v=(sizeVec v:ℂ):=by
  unfold sizeVec dotProduct;push_cast;apply sum_congr rfl;intro i _
  change star (v i)*v i=_
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast;rfl
theorem unitary_contract {n:ℕ} (Q:Small n)(h:Qᴴ*Q=1):Contraction Q:=by
  intro v;have e:star (Q*ᵥv) ⬝ᵥ (Q*ᵥv) = star v ⬝ᵥ v:=by
    rw [Matrix.star_mulVec,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  rw [inner_size,inner_size] at e;exact (Complex.ofReal_inj.mp e).le
theorem product_contract {n:ℕ} {P Q:Small n} (p:Contraction P)(q:Contraction Q):Contraction (P*Q):=by
  intro v;rw [←Matrix.mulVec_mulVec];exact (p _).trans (q _)
theorem diagonal_contract {n:ℕ} (d:Fin (n+1)→ℂ) (h:∀i,‖d i‖≤1):Contraction (diagonal d):=by
  intro v;unfold sizeVec;apply sum_le_sum;intro i _;rw [Matrix.mulVec_diagonal,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (by simpa using mul_le_mul_of_nonneg_right (h i) (norm_nonneg (v i))) _
theorem inserted_contract (S:Insertion){n:ℕ}(hn:0<n)(r g:ℝ):Contraction ((S.matrixPath hn g).val r):=by
  obtain ⟨qh,hq⟩:=S.spin_unit n
  have di:Contraction (diagonal (fun k=>(S.single hn g k).val r)):=by
    apply diagonal_contract;intro k
    cases h:S.boost
    · simp [Insertion.single,h,Path.phase,mag,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
    · simp only [Insertion.single,h,↓reduceIte,Path.scaled,corner,transfer];exact transfer_contracts _ _ (Nat.lt_succ_iff.mp k.isLt)
  exact product_contract (product_contract (unitary_contract _ hq) di) (unitary_contract _ (by simpa using qh))
theorem word_contract {n:ℕ}(hn:0<n)(r g:ℝ)(xs:List Insertion):Contraction ((matrixWord hn g xs).val r):=by
  induction xs with
  | nil=>change Contraction (diagonal _);apply diagonal_contract;intro i;simp [Path.phase]
  | cons S xs h=>exact product_contract (inserted_contract S hn r g) h
theorem normalized_trace_le {n:ℕ} (A:Small n) (h:Contraction A):‖A.trace/((n:ℂ)+1)‖≤1:=by
  have ent(i:Fin (n+1)):‖A i i‖≤1:=by
    let v:Fin (n+1)→ℂ:=Pi.single i 1
    have E:sizeVec v=1:=by simp [sizeVec,v,Pi.single_apply,apply_ite]
    have F:(A*ᵥv) i=A i i:=by simp [v,Matrix.mulVec_single_one,Matrix.col]
    have b:=Finset.single_le_sum (s:=univ) (fun j _=>sq_nonneg ‖(A*ᵥv) j‖) (mem_univ i)
    have t:‖(A*ᵥv) i‖^2≤1:=b.trans ((h v).trans_eq E)
    rw [F] at t;nlinarith [norm_nonneg (A i i)]
  have nz:0<(n:ℝ)+1:=by positivity
  have den:‖(n:ℂ)+1‖=(n:ℝ)+1:=by rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos nz]
  rw [norm_div,den];apply (div_le_one nz).mpr
  apply (norm_sum_le _ _).trans;simpa using sum_le_sum (s:=univ) (fun i _=>ent i)
theorem word_bound {n:ℕ}(hn:0<n)(r g:ℝ)(xs:List Insertion):‖(wordTrace hn g xs).val r‖≤1:=
  normalized_trace_le _ (word_contract hn r g xs)
#print axioms word_bound
end LQG.Continuum.BoostJet
