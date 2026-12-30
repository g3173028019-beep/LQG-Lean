import LQG.Continuum.LorentzGlobalKernel
import LQG.Continuum.BoostGlobalLocalization
/-! Han 2612.40411: a finite face contains a nonempty stack in (2).
Expose one variable Lorentzian corner, with completely arbitrary contractive
remaining boundary transport and compact KAK end frames. Its *full* normalized
spin/occupation sum obeys exactly the same majorant as each physical corner.
The bound would not hold if a vacuum (=1) term were inserted. -/
noncomputable section
open Matrix Complex Finset
namespace LQG.Continuum.BoostRadial
open LQG.Kinematics.Graph.SpinDiff BoostJet HanFace
def magCorner {n:ℕ}(g R:ℝ)(P Q:Small n):Small n:=
 P*diagonal (fun i:Fin (n+1)=>transfer g R n i.val)*Q
theorem norm_corner_word {n:ℕ}(hn:0<n)(g R:ℝ)(P Q F:Small n)
 (p:Contraction P)(q:Contraction Q)(f:Contraction F):
 ‖(F*magCorner g R P Q).trace/((n:ℂ)+1)‖≤polarEnvelope (Real.cosh R):=by
  let c:=polarEnvelope (Real.cosh R)
  have cp:0<c:=lt_min (by norm_num) (div_pos (by norm_num) (by positivity))
  obtain ⟨T,t,E⟩:=(scaled_left f (scaled_right (scaled_left p (scaled_diag _ cp
    (fun i=>han_uniform_global g R hn (Nat.lt_succ_iff.mp i.isLt)))) q))
  change F*magCorner g R P Q=(c:ℂ) • T at E
  rw [E,trace_smul,smul_eq_mul,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_of_nonneg cp.le]
  exact (mul_le_mul_of_nonneg_left (normalized_trace_le T t) cp.le).trans_eq (mul_one _)
def observe (A:ℕ)(l:ℝ)(z:Fin A→ℂ):ℂ:=
    (∑N∈states A,(weight l N:ℂ)*∏i:Fin A,(z i)^(N i).val)/(((HanFace.face l A).eval (1:ℝ):ℝ):ℂ)
theorem occupied {A:ℕ}{N:Occupation A}(h:N∈states A):(∑i:Fin A,(N i).val)≠0:=by
  intro z
  have S(i:Fin A):(N i).val=0:=by
    have m:=Finset.single_le_sum (f:=fun i:Fin A=>(N i).val) (fun _ _=>Nat.zero_le _) (mem_univ i)
    omega
  have hN:0<energy N:=(mem_filter.mp h).2.1
  simp [energy,S] at hN
theorem observe_bound {A:ℕ}(hA:3≤A){l:ℝ}(hl:0<l){z:Fin A→ℂ}{c:ℝ}
 (hc:0≤c)(h1:c≤1)(h:∀i,‖z i‖≤c): ‖observe A l z‖≤c:=by
  let Z:ℝ:=(HanFace.face l A).eval 1
  have zp:0<Z:=positive_partition hl hA
  have bz:(∑N∈states A,weight l N)=Z:=(cutoff_partition l A).symm
  have step(N:Occupation A)(hs:N∈states A): ‖∏i:Fin A,(z i)^(N i).val‖≤c:=by
    simp only [norm_prod,norm_pow]
    calc _ ≤∏i:Fin A,c^(N i).val:=prod_le_prod₀ (fun i _=>pow_nonneg (norm_nonneg _) _) (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (h i) _)
         _ ≤c:= by rw [prod_pow_eq_pow_sum];exact pow_le_of_le_one hc h1 (occupied hs)
  unfold observe;rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos zp]
  apply (div_le_iff₀ zp).mpr
  apply (norm_sum_le _ _).trans
  calc _≤∑N∈states A,weight l N*c:=by
        apply sum_le_sum;intro N hs;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (positive_weight hl N)]
        exact mul_le_mul_of_nonneg_left (step N hs) (positive_weight hl N).le
       _=c*Z:=by rw [←sum_mul,bz,mul_comm]
#print axioms norm_corner_word
#print axioms observe_bound
end LQG.Continuum.BoostRadial
