import LQG.Continuum.BoostPhysicalJets
/-! Actual trace of the Cartan boost: summing the magnetic derivatives
gives the longitudinal component of Han Eq. (12). Also isolate the
mean projection loss, the term used per-corner in Eq. (14). -/
noncomputable section
open Finset Complex
open scoped BigOperators
namespace LQG.Continuum.BoostJet
def avg (n:ℕ) (f:ℕ→ℂ):ℂ:=(∑k∈range (n+1),f k)/((n:ℂ)+1)
def mag (n k:ℕ):ℂ:=(n:ℂ)/2-k
private theorem sums (M:ℕ):(∑k∈range M,(k:ℂ))=(M:ℂ)*(M-1)/2 ∧
    (∑k∈range M,(k:ℂ)^2)=(M:ℂ)*(M-1)*(2*M-1)/6:=by
  induction M with
  | zero=>simp
  | succ M h=>simp only [sum_range_succ,Nat.cast_succ,h.1,h.2];constructor <;> ring
theorem avg_one (n:ℕ):avg n (fun _=>1)=1:=by
  have h:(n:ℂ)+1≠0:=by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
  simp [avg,h]
theorem avg_const (n:ℕ) (a:ℂ):avg n (fun _=>a)=a:=by
  have h:(n:ℂ)+1≠0:=by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
  unfold avg;simp [nsmul_eq_mul];field_simp [h]
theorem avg_add (n:ℕ) (f g:ℕ→ℂ):avg n (fun k=>f k+g k)=avg n f+avg n g:=by simp [avg,sum_add_distrib,add_div]
theorem avg_scale (n:ℕ)(a:ℂ)(f:ℕ→ℂ):avg n (fun k=>a*f k)=a*avg n f:=by simp [avg,←mul_sum,mul_div_assoc]
theorem avg_congr (n:ℕ) {f g:ℕ→ℂ} (h:∀k,k≤n→f k=g k):avg n f=avg n g:=by
  unfold avg;congr 1;apply sum_congr rfl;intro k hk;exact h k (Nat.lt_succ_iff.mp (mem_range.mp hk))
theorem avg_mag (n:ℕ):avg n (mag n)=0:=by
  have h:=(sums (n+1)).1
  unfold avg mag;apply div_eq_zero_iff.mpr;left;rw [sum_sub_distrib,h];simp [nsmul_eq_mul];ring
theorem avg_square (n:ℕ):avg n (fun k=>(mag n k)^2)=(n:ℂ)*(n+2)/12:=by
  have he(k:ℕ):(mag n k)^2=(n:ℂ)^2/4+ -(n:ℂ)*k+(k:ℂ)^2:=by unfold mag;ring
  have h:(n:ℂ)+1≠0:=by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
  obtain ⟨h1,h2⟩:=sums (n+1)
  unfold avg;simp_rw [he,sum_add_distrib,←mul_sum,h1,h2];simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp [h];ring
theorem avg_loss (n:ℕ) (g:ℝ):avg n (fun k=>(leakage n k g:ℂ))=((n:ℂ)+2)*(1+(g:ℂ)^2)/6:=by
  let d:ℂ:=(1+(g:ℂ)^2)/((n:ℂ)+3)
  have he(k:ℕ):(leakage n k g:ℂ)= d*(((n:ℂ)+2)^2/4)+ (-d)*(mag n k)^2:=by
    dsimp [d,mag,leakage];push_cast;ring
  calc _=avg n (fun k=>d*(((n:ℂ)+2)^2/4)+(-d)*(mag n k)^2):=avg_congr _ (fun k _=>he k)
       _=d*(((n:ℂ)+2)^2/4)+(-d)*((n:ℂ)*(n+2)/12):=by rw [avg_add,avg_const,avg_scale,avg_square]
       _=_:=by dsimp [d];field_simp [show (n:ℂ)+3≠0 by exact_mod_cast (show (n:ℝ)+3≠0 by positivity)];ring

def traceTransfer (g R:ℝ) (n:ℕ):ℂ:=avg n (fun k=>transfer g R n k)
def traceVelocity (g R:ℝ) (n:ℕ):ℂ:=avg n (fun k=>velocity g R n k)
theorem trace_jets {n:ℕ}(hn:0<n)(g R:ℝ):
    HasDerivAt (fun r=>traceTransfer g r n) (traceVelocity g R n) R ∧
    HasDerivAt (fun r=>traceVelocity g r n) (avg n (fun k=>accel g R n k)) R:=by
  have d(k:ℕ)(hk:k∈range (n+1)):=true_jets hn (Nat.lt_succ_iff.mp (mem_range.mp hk)) g R
  exact ⟨(HasDerivAt.fun_sum (fun k hk=>(d k hk).1)).div_const _,(HasDerivAt.fun_sum (fun k hk=>(d k hk).2)).div_const _⟩
theorem trace_second (n:ℕ) (g:ℝ):avg n (fun k=>accel g 0 n k)=
    -(((n:ℂ)+2)/2+(rhoHan g n:ℂ)^2/4)/3:=by
  let d:ℂ:=(g:ℂ)^2
  have e:avg n (fun k=>accel g 0 n k)=avg n (fun k=>(-d)*(mag n k)^2+(-1)*(leakage n k g:ℂ)):=by
    apply avg_congr;intro k hk;have hh:=quadratic_loss hk g;rw [slope hk] at hh
    unfold mag;dsimp [d];linear_combination (norm:= (ring_nf;simp [Complex.I_sq] <;> ring)) hh
  rw [e,avg_add,avg_scale,avg_scale,avg_square,avg_loss];dsimp [d,rhoHan];push_cast;ring
#print axioms trace_jets
#print axioms trace_second
end LQG.Continuum.BoostJet
