import LQG.Continuum.BoostStackHessian
import LQG.Continuum.BoostContractiveWord
/-! Exact deterministic estimate comparing an arbitrary allowed spin occupation
to the pure spin-half condensate, without truncating or changing its amplitude. -/
noncomputable section
open Finset
open scoped BigOperators
namespace LQG.Continuum.BoostJet
open HanFace Transfer
theorem mult_error {a b c d:ℂ} (h:‖a‖ ≤ 1)(k:‖d‖ ≤ 1):‖a*b-c*d‖ ≤ ‖a-c‖+‖b-d‖:=by
  rw [show a*b-c*d=(a-c)*d+a*(b-d) by ring]
  apply (norm_add_le ..).trans;rw [norm_mul,norm_mul]
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_left k (norm_nonneg (a-c)))
    (by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg (b-d)))
theorem powers_error {z w:ℂ} (h:‖z‖ ≤ 1)(k:‖w‖ ≤ 1)(j:ℕ):‖z^j-w^j‖ ≤ (j:ℝ)*‖z-w‖:=by
  induction j with
  | zero=>simp
  | succ j ih=>
    simp only [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (mult_error (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) h) k).trans (add_le_add_left ih _)
theorem prod_error {ι:Type*}[DecidableEq ι] (s:Finset ι)(f w:ι→ℂ)
    (h:∀i∈s,‖f i‖ ≤ 1)(k:∀i∈s,‖w i‖ ≤ 1):
    ‖(∏i∈s,f i)-(∏i∈s,w i)‖ ≤ ∑i∈s,‖f i-w i‖:=by
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih=>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have K:‖∏j∈s,w j‖ ≤ 1:=by rw [norm_prod];apply prod_le_one₀ (fun j _=>norm_nonneg _);intro j hj;exact k _ (by simp [hj])
    exact (mult_error (h i (by simp)) K).trans (add_le_add_right (ih (fun j hj=>h _ (by simp [hj])) (fun j hj=>k _ (by simp [hj]))) _)
theorem half_le_cap {m:ℕ} {N:Occupation (3*m+1)} (h:N∈states (3*m+1)):
    (N ⟨0,by omega⟩).val  ≤  m:=by
  have T:=Finset.single_le_sum (s:=(univ:Finset (Fin (3*m+1)))) (fun (i:Fin (3*m+1)) _=>Nat.zero_le ((N i).val*cas (i.val+1))) (mem_univ (⟨0,by omega⟩:Fin (3*m+1)))
  have F:energy N ≤ 3*m+1:=(Finset.mem_filter.mp h).2.2
  change (N ⟨0,_⟩).val*cas 1 ≤ energy N at T;change (N ⟨0,by omega⟩).val*3 ≤ energy N at T;omega
def errors {m:ℕ} (N:Occupation (3*m+1)):ℝ:=(m:ℝ)-halfOcc (by omega) N+highBudget N
theorem packet_close {m:ℕ} {N:Occupation (3*m+1)}(hN:N∈states (3*m+1))
    (g r:ℝ)(xs:List Insertion){ε:ℝ}(he:0 ≤ ε)
    (hs:∀i:ℕ,1 ≤ i → ‖strandShape i g xs r-1‖ ≤ ε*(cas (i+1):ℝ))
    (h0:‖strandShape 0 g xs r-1‖ ≤ ε):
    ‖packet N g xs r-(strandShape 0 g xs r)^m‖ ≤ ε*errors N:=by
  let z:ℕ→ℂ:=fun j=>strandShape j g xs r
  have h(j:ℕ):‖z j‖ ≤ 1:=word_bound (n:=j+1) (by omega) r g xs
  let o:Fin (3*m+1):=⟨0,by omega⟩
  let d:ℕ:=(N o).val
  have hd:d  ≤  m:=half_le_cap hN
  let f:Fin (3*m+1)→ℂ:=fun i=>(z i.val)^(N i).val
  let w:Fin (3*m+1)→ℂ:=fun i=>if i=o then z 0^d else 1
  have hup(z:ℂ)(hz:‖z‖ ≤ 1)(n:ℕ):‖z^n‖ ≤ 1:=by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hz
  have P:=prod_error univ f w (fun i _=>hup _ (h _) _) (fun i _=>by dsimp [w];split_ifs;exact hup _ (h _) _;simp)
  have V:(∏i,w i)=z 0^d:=by classical simp [w]
  rw [V] at P
  have B:‖packet N g xs r-z 0^d‖ ≤ ε*highBudget N:=by
    apply P.trans;unfold highBudget;rw [Finset.mul_sum];apply sum_le_sum;intro i _
    by_cases hi:i=o
    · subst i
      have e:f o=w o:=by change z o.val^(N o).val=(if o=o then z 0^d else 1);rw [if_pos rfl]
      rw [e,sub_self,norm_zero];simp [o]
    · have pos:1 ≤ i.val:=by by_contra! bad;apply hi;apply Fin.ext;dsimp [o];omega
      have A:=powers_error (h i.val) (by simp:‖(1:ℂ)‖ ≤ 1) (N i).val
      simp only [one_pow] at A
      simp only [f,w,if_neg hi,if_pos pos]
      exact A.trans (by simpa [mul_left_comm,mul_comm,mul_assoc,z] using mul_le_mul_of_nonneg_left (hs i.val pos) (Nat.cast_nonneg (N i).val))
  have D:‖z 0^d-z 0^m‖ ≤ ((m:ℝ)-(d:ℝ))*ε:=by
    have md:d+(m-d)=m:=by omega
    have p:=powers_error (h 0) (by simp:‖(1:ℂ)‖ ≤ 1) (m-d);simp only [one_pow] at p
    rw [←md,pow_add,show z 0^d-z 0^d*z 0^(m-d)=z 0^d*(1-z 0^(m-d)) by ring,norm_mul,norm_sub_rev]
    calc _ ≤  ‖z 0^(m-d)-1‖:=by simpa using mul_le_mul_of_nonneg_right (hup _ (h 0) d) (norm_nonneg (z 0^(m-d)-1))
         _ ≤  ((m-d:ℕ):ℝ)*‖z 0-1‖:=p
         _ ≤  _:=by rw [md,Nat.cast_sub hd];exact mul_le_mul_of_nonneg_left h0 (by exact_mod_cast Nat.zero_le (m-d))
  have T: ‖packet N g xs r-z 0^m‖ ≤ ‖packet N g xs r-z 0^d‖+‖z 0^d-z 0^m‖:=by
    rw [show packet N g xs r-z 0^m=(packet N g xs r-z 0^d)+(z 0^d-z 0^m) by ring];exact norm_add_le ..
  apply T.trans ((add_le_add B D).trans_eq ?_)
  unfold errors halfOcc;dsimp [d,o];ring
#print axioms packet_close
end LQG.Continuum.BoostJet
