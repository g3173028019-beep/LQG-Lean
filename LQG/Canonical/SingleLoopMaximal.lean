import LQG.Canonical.SingleLoopLimitPoint
import LQG.Kinematics.DiagonalFluxDomain
/-! Actual maximal square-summability domain for the one-loop Jacobi
part. The Hilbert basis may be instantiated by the positive-spin
characters of SU(2); the independent degenerate vacuum is not one
of these basis vectors. -/
namespace LQG.Canonical.SingleLoop.Maximal
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace LinearPMap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b:HilbertBasis ℕ ℂ H)
def co (x:H)(n:ℕ):ℂ:=inner ℂ (b n) x
def Matches(x y:H):Prop:=∀n,co b y n=jac hop (co b x) n
theorem unique {x y z:H}(h:Matches b x y)(k:Matches b x z):y=z:=by
  apply b.repr.injective;ext n
  simpa only [b.repr_apply_apply,co] using (h n).trans (k n).symm
theorem add_match {x y u v:H} (h:Matches b x y)(k:Matches b u v):Matches b (x+u) (y+v):=by
  intro n;change inner ℂ (b n) (y+v)=_
  rw [inner_add_right];change co b y n+co b v n=_
  rw [h n,k n];cases n <;>simp [co,jac,applyFirst,inner_add_right,mul_add] <;>ring
theorem smul_match {x y:H} (h:Matches b x y)(c:ℂ):Matches b (c •x) (c •y):=by
  intro n;change inner ℂ (b n) (c •y)=_
  rw [inner_smul_right];change c*co b y n=_
  rw [h n];cases n <;>simp only [co,jac,applyFirst,inner_smul_right] <;>ring
def domain:Submodule ℂ H where
  carrier:={x|∃y,Matches b x y}
  zero_mem':=⟨0,fun n=>by cases n <;>simp [co,jac,applyFirst]⟩
  add_mem':=fun ⟨y,h⟩ ⟨v,k⟩=>⟨_,add_match b h k⟩
  smul_mem':=fun c _ ⟨y,h⟩=>⟨_,smul_match b h c⟩
def value(x:domain b):H:=Classical.choose x.property
theorem spec(x:domain b):Matches b x (value b x):=Classical.choose_spec x.property
def op:H→ₗ.[ℂ] H where
  domain:=domain b
  toFun:={ toFun:=value b
           map_add':=fun x y=>unique b (spec b (x+y)) (add_match b (spec b x) (spec b y))
           map_smul':=fun c x=>unique b (spec b (c •x)) (smul_match b (spec b x) c) }
theorem coefficients(x:(op b).domain):Matches b x (op b x):=spec b x
def onMode:ℕ→H
  | 0 => (hop 0:ℂ) •b 1
  | n + 1 => (hop n:ℂ) •b n+(hop (n+1):ℂ) •b (n+2)
theorem inner_onMode(n:ℕ)(x:H):inner ℂ (onMode b n) x=jac hop (co b x) n:=by
  cases n <;>simp only [onMode,co,jac,applyFirst,inner_smul_left,inner_add_left,Complex.conj_ofReal]
theorem mode_matches(n:ℕ):Matches b (b n) (onMode b n):=by
  classical
  intro k
  have orth:=orthonormal_iff_ite.mp b.orthonormal
  cases n <;>cases k <;>simp only [co,onMode,jac,applyFirst,inner_add_right,inner_smul_right,orth]
  all_goals split_ifs <;>first | rfl | simp_all [hop,spin] <;>omega
theorem mode_mem(n:ℕ):b n∈(op b).domain:=⟨_,mode_matches b n⟩
theorem mode_eval(n:ℕ):op b ⟨b n,mode_mem b n⟩=onMode b n:=unique b (coefficients b _) (mode_matches b n)
theorem span_le:Submodule.span ℂ (Set.range b)≤(op b).domain:=
  Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩;exact mode_mem b k)
theorem dense_domain:Dense ((op b).domain:Set H):=
  (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span).mono (span_le b)
#print axioms mode_eval
#print axioms dense_domain
end
end LQG.Canonical.SingleLoop.Maximal
