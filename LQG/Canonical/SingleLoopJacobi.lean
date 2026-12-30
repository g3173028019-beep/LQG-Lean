import LQG.Kinematics.SpinLoopCharacters
import Mathlib.Analysis.PSeries
/-! Zhang--Lewandowski--Li--Ma arXiv:1904.07046v2, (22),(28)--(37), one
closed edge with an orientation-reversing symmetry. The single-loop
regularization is **not** the special-loop graph-changing prescription
arXiv:1504.02068. Vacuum j=0 is separated; site n=0 is j=1/2. We
start with (29), obtain its transpose action and the two symmetric
parts (36),(37), including the exceptional lower endpoint. -/
namespace LQG.Canonical.SingleLoop
noncomputable section
open Finset Filter Topology
def spin(n:ℕ):ℝ:=((n:ℝ)+1)/2
def hop(n:ℕ):ℝ:=spin n+3/4
def up(n:ℕ):ℝ:=spin n+3/2
def dn(n:ℕ):ℝ:= -spin n
def applyFirst (u d:ℕ→ℝ) (x:ℕ→ℂ):ℕ→ℂ
  | 0 =>(d 0:ℂ)*x 1
  | n + 1 =>(u n:ℂ)*x n+(d (n+1):ℂ)*x (n+2)
def raw(x:ℕ→ℂ):ℕ→ℂ:=applyFirst up dn x
def transpose(x:ℕ→ℂ):ℕ→ℂ:=applyFirst dn up x
def realPart(x:ℕ→ℂ)(n:ℕ):ℂ:=(raw x n+transpose x n)/2
def imagPart(x:ℕ→ℂ)(n:ℕ):ℂ:= -Complex.I*(raw x n-transpose x n)/2
def jac (a:ℕ→ℝ)(x:ℕ→ℂ):ℕ→ℂ:=applyFirst a a x
def twist(x:ℕ→ℂ)(n:ℕ):ℂ:=(-Complex.I)^n*x n
theorem real_part (x:ℕ→ℂ):realPart x=jac (fun _=>3/4) x:=by
  funext n;cases n with
  | zero=>norm_num [realPart,raw,transpose,jac,applyFirst,up,dn,spin] <;>ring
  | succ n=>simp only [realPart,raw,transpose,jac,applyFirst,up,dn];push_cast;ring
theorem gauge_real (x:ℕ→ℂ):imagPart (twist x)=twist (jac hop x):=by
  funext n;cases n with
  | zero=>norm_num [imagPart,raw,transpose,jac,applyFirst,twist,hop,up,dn,spin,Complex.I_sq] <;>
      ring_nf <;>simp [Complex.I_sq] <;>ring
  | succ n=>
    simp only [imagPart,raw,transpose,jac,applyFirst,twist,hop,up,dn,pow_succ]
    simp only [Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring_nf;simp [Complex.I_sq] <;>ring
theorem twist_norm(x:ℕ→ℂ)(n:ℕ):‖twist x n‖=‖x n‖:=by simp [twist,norm_mul]
theorem hop_pos(n:ℕ):0<hop n:=by unfold hop spin;positivity
theorem no_summable_inverse:¬ Summable (fun n=>1/hop n):=by
  intro hs
  have bigger:Summable (fun n:ℕ=>1/((n:ℝ)+3)):=by
    apply Summable.of_nonneg_of_le (fun n=>by positivity) _ hs
    intro n;apply one_div_le_one_div_of_le (hop_pos n)
    unfold hop spin;linarith [Nat.cast_nonneg (α:=ℝ) n]
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f:=fun n:ℕ=>1/(n:ℝ)) 3).mp
  simpa using bigger
def flux(a:ℕ→ℝ)(x y:ℕ→ℂ)(n:ℕ):ℂ:=
  (a n:ℂ)*(star (x n)*y (n+1)-star (x (n+1))*y n)
theorem green(a:ℕ→ℝ)(x y:ℕ→ℂ)(N:ℕ):
    (∑n∈range (N+1),(star (x n)*jac a y n-star (jac a x n)*y n))=flux a x y N:=by
  induction N with
  | zero=>simp [jac,applyFirst,flux,Complex.star_def];ring
  | succ N ih=>
    rw [sum_range_succ,ih]
    simp only [jac,applyFirst,flux,star_add,star_mul,Complex.star_def,Complex.conj_ofReal]
    ring
#print axioms gauge_real
#print axioms no_summable_inverse
#print axioms green
end
end LQG.Canonical.SingleLoop
