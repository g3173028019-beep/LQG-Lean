import LQG.SpinFoam.ParityOrbits
import LQG.SpinFoam.BenchmarkBoundary

/-! Barrett et al. 0907.2440v4 §6.4, HTML (58),(62) / PDF (53),(57).
One SL₂-center sign at each of four free group elements, NOT another
choice of stationary orientation. A single antisymmetric half-integer
face can change sign: only the node-admissible product is invariant. -/
namespace LQG.SpinFoam.SpinLift
open Complex Matrix Finset Function
open scoped ComplexConjugate BigOperators
noncomputable section
def sign(b:Bool):ℂ:=if b then -1 else 1
theorem transport_sign(b:Bool)(z:Spinor):transport (centralFrame b) z=scale (sign b) z:=by
  cases b <;>apply Prod.ext <;>simp [centralFrame,transport,sign,scale]
theorem sign_nSq(b:Bool):normSq (sign b)=1:=by cases b <;>simp [sign]
theorem sign_conj(b:Bool):conj (sign b)=sign b:=by cases b <;>simp [sign]
theorem both_signs(a b:Bool)(n:ℕ)(p:ℝ)(A B ξ η:Spinor):
    coherentKernel n p (transport (centralFrame a) A) (transport (centralFrame b) B) ξ η =
     (sign a*sign b)^n*coherentKernel n p A B ξ η:=by
  have ang:angular (scale (sign a) A) (scale (sign b) B) ξ η=(sign a*sign b)*angular A B ξ η:=by
    simp only [angular,herm_scale_left,herm_scale_right,sign_conj,sizeSq_scale,sign_nSq,one_mul,div_eq_mul_inv];ring
  simp only [transport_sign,coherentKernel,ang,sizeSq_scale,sign_nSq,one_mul,mul_pow];ring
def degree(n:Face→ℕ)(i:Tet):ℕ:=∑e:Face,((if e.1.1=i then n e else 0)+(if e.1.2=i then n e else 0))
def liftCharacter(n:Face→ℕ)(b:Tet→Bool):ℂ:=∏e:Face,(sign (b e.1.1)*sign (b e.1.2))^(n e)
theorem node_factorization(n:Face→ℕ)(b:Tet→Bool):liftCharacter n b=∏i:Tet,sign (b i)^(degree n i):=by
  classical
  let hit(e:Face)(i:Tet):ℕ:=(if e.1.1=i then n e else 0)+(if e.1.2=i then n e else 0)
  have face(e:Face):(∏i:Tet,sign (b i)^(hit e i))=(sign (b e.1.1)*sign (b e.1.2))^(n e):=by
    simp only [hit,pow_add,prod_mul_distrib,mul_pow]
    have one(t:Tet):(∏i:Tet,sign (b i)^(if t=i then n e else 0))=sign (b t)^(n e):=by
      calc _=sign (b t)^(if t=t then n e else 0):=Finset.prod_eq_single (f:=fun i:Tet=>sign (b i)^(if t=i then n e else 0)) t (fun i _ ne=>by simp [Ne.symm ne]) (by simp)
           _=_:=by simp
    rw [one,one]
  change (∏e:Face,(sign (b e.1.1)*sign (b e.1.2))^(n e))=∏i:Tet,sign (b i)^(∑e:Face,hit e i)
  simp_rw [←face,←Finset.prod_pow_eq_pow_sum];exact Finset.prod_comm
theorem invariant(n:Face→ℕ)(ad:∀i,Even (degree n i))(b:Tet→Bool):liftCharacter n b=1:=by
  rw [node_factorization];apply prod_eq_one;intro i _
  cases b i
  · simp [sign]
  · exact (ad i).neg_one_pow
theorem benchmark_admissible(i:Tet):Even (degree Benchmark.spins i):=by
  have n(e:Face):Even (Benchmark.spins e):=by unfold Benchmark.spins;split <;> decide
  unfold degree;apply Finset.even_sum;intro e _;apply Even.add <;> split <;> first | exact n e | decide
theorem central_injective:Injective centralFrame:=by
  intro a b h;have x:=congrArg (fun g:Frame=>g.val 0 0) h
  cases a <;>cases b <;>simp [centralFrame] at * <;> norm_num at x
def lifts(Y:Fin 4→Frame)(b:Fin 4→Bool):Fin 4→Frame:=fun i=>Y i*centralFrame (b i)
theorem lifts_injective(Y:Fin 4→Frame):Injective (lifts Y):=by
  intro a b h;funext i;exact central_injective (mul_left_cancel (congrFun h i))
theorem multiplicity(Y:Fin 4→Frame):Fintype.card (Set.range (lifts Y))=16:=by
  rw [← Fintype.card_congr (Equiv.ofInjective (lifts Y) (lifts_injective Y))];decide
#print axioms invariant
#print axioms benchmark_admissible
#print axioms multiplicity
end
end LQG.SpinFoam.SpinLift
