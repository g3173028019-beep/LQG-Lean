import LQG.SpinFoam.ResolvedWeightedVelocity
import Mathlib.Analysis.Matrix.Normed

/-! A polynomial vector field and divergence on the resolved variables
of a bounded affine projective chart. The derivatives multiplied by the
two endpoint lengths admit smooth extension even when a normalized
matrix has rank one and kills the represented ray. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix Set Filter
open scoped ComplexConjugate ContDiff Matrix.Norms.Elementwise
noncomputable section
def step(w:Spinor)(x:V):V:=
  let s:=len x 0;let t:=len x 1;let a:=ray x 1;let b:=ray x 2
  let α:=pull (mat x 0) w;let β:=pull (mat x 1) w
  (0,![scale (s*t) w,scale t (tang a α),scale s (tang b β)],![s*t*(herm a α).re,s*t*(herm b β).re])
def divW(w:Spinor)(x:V):ℝ:= -(len x 1*(herm (ray x 1) (pull (mat x 0) w)).re+len x 0*(herm (ray x 2) (pull (mat x 1) w)).re)
@[fun_prop] theorem smMat(i:Fin 2):ContDiff ℝ ∞ (fun x:V=>mat x i):=by
  apply contDiff_pi.mpr;intro a;apply contDiff_pi.mpr;intro b
  exact (contDiff_apply ℝ _ b).comp ((contDiff_apply ℝ _ a).comp ((contDiff_apply ℝ _ i).comp contDiff_fst))
@[fun_prop] theorem smRay(i:Fin 3):ContDiff ℝ ∞ (fun x:V=>ray x i):=(contDiff_apply ℝ _ i).comp (contDiff_fst.comp contDiff_snd)
@[fun_prop] theorem smLen(i:Fin 2):ContDiff ℝ ∞ (fun x:V=>len x i):=(contDiff_apply ℝ _ i).comp (contDiff_snd.comp contDiff_snd)
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
@[fun_prop] theorem smConj{f:E→ℂ}(h:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (fun x=>conj (f x)):=Complex.conjCLE.contDiff.comp h
@[fun_prop] theorem smRe{f:E→ℂ}(h:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (fun x=>(f x).re):=Complex.reCLM.contDiff.comp h
@[fun_prop] theorem smLift{f:E→ℝ}(h:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (fun x=>((f x:ℝ):ℂ)):=Complex.ofRealCLM.contDiff.comp h
@[fun_prop] theorem smHerm{a b:E→Spinor}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b):ContDiff ℝ ∞ (fun x=>herm (a x) (b x)):=by unfold herm;fun_prop
@[fun_prop] theorem smPull{f:E→Mat2}{a:E→Spinor}(hf:ContDiff ℝ ∞ f)(ha:ContDiff ℝ ∞ a):ContDiff ℝ ∞ (fun x=>pull (f x) (a x)):=by unfold pull;fun_prop
@[fun_prop] theorem smScale{s:E→ℂ}{a:E→Spinor}(hs:ContDiff ℝ ∞ s)(ha:ContDiff ℝ ∞ a):ContDiff ℝ ∞ (fun x=>scale (s x) (a x)):=by unfold scale;fun_prop
@[fun_prop] theorem smTang{a b:E→Spinor}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b):ContDiff ℝ ∞ (fun x=>tang (a x) (b x)):=by unfold tang;fun_prop
theorem smoothDiv(w:Spinor):ContDiff ℝ ∞ (divW w):=by unfold divW;fun_prop
theorem smoothStep(w:Spinor):ContDiff ℝ ∞ (step w):=by
  unfold step;dsimp only
  apply ContDiff.prodMk contDiff_const;apply ContDiff.prodMk
  · apply contDiff_pi.mpr;intro i;fin_cases i <;>change ContDiff ℝ ∞ (fun x=>scale _ _) <;>fun_prop
  · apply contDiff_pi.mpr;intro i;fin_cases i <;>change ContDiff ℝ ∞ (fun x=>_*(herm _ _).re) <;>fun_prop
def adjoint(w:Spinor)(U F:V→ℂ)(x:V):ℂ:=fderiv ℝ (fun v=>U v*F v) x (step w x)+(divW w x:ℂ)*(U x*F x)
theorem smoothAdj(w:Spinor){U F:V→ℂ}(su:ContDiff ℝ ∞ U)(sf:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (adjoint w U F):=
  (((su.mul sf).fderiv_right (m:=∞) (by simp)).clm_apply (smoothStep w)).add ((Complex.ofRealCLM.contDiff.comp (smoothDiv w)).mul (su.mul sf))
theorem bounded_all_orders(w:Spinor){U F:V→ℂ}(su:ContDiff ℝ ∞ U)(sf:ContDiff ℝ ∞ F)(N:ℕ){K:Set V}(comp:IsCompact K):
    ∃C:ℝ,∀x∈K,‖((adjoint w U)^[N] F) x‖≤C:=by
  have H(n:ℕ):ContDiff ℝ ∞ ((adjoint w U)^[n] F):=by
    induction n with
    | zero=>exact sf
    | succ n ih=>rw [Function.iterate_succ_apply'];exact smoothAdj w su ih
  exact comp.exists_bound_of_continuousOn (H N).continuous.continuousOn
#print axioms smoothStep
#print axioms bounded_all_orders
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
