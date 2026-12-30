import LQG.Canonical.ChangingSpinFormRealization
import LQG.Canonical.ChangingSpinCoreWordSum
import LQG.Canonical.ChangingSpinCurrent
import LQG.Canonical.ChangingSpinMoments
/-! Exact analytic bridge from the finite complex cone forms to every
Finsupp in the ORIGINAL ℓ² graph domain. The finite sum includes each
word once and both real/imaginary components, and the padded ball is
zero-extended; the amplitudes of Hf outside the ball do not affect
⟨f,Hf⟩. This Mathlib bridge is source-only until pinned imports check. -/
namespace LQG.Canonical.ChangingSpinTree.FormRealization
noncomputable section
open Finset CoreWordSum SpinForm ConePencil HilbertCavity
open scoped InnerProductSpace
def ballWords (n:ℕ):Finset Word:=(words n).toFinset
theorem ball_mem(w:Word)(n:ℕ):w∈ballWords n ↔ w.length≤n:=by
  simpa only [ballWords,List.mem_toFinset] using CoreWordSum.word_mem n w
def packet(n:ℕ)(f:Word→₀ℂ):V n→ℝ×ℝ:=fun p=>((f (word p)).re,(f (word p)).im)
theorem synth_eval (f:Word→₀ℂ)(w:Word):synth f w=f w:=by
  classical
  rw [←ket_eval,synth,Finsupp.linearCombination_apply,Finsupp.sum,inner_sum]
  simp only [inner_smul_right,ket_inner,mul_ite,mul_one,mul_zero]
  by_cases h:w∈f.support
  · simp [h]
  · simp [h,Finsupp.notMem_support_iff.mp h]
private theorem list_fin_eq (l:List Word)(nd:l.Nodup)(a:Word→ℝ):
    (∑w∈l.toFinset,a w)=accum a l:=by
  classical
  induction l with
  | nil=>simp [accum]
  | cons w l ih=>
    have h:=List.nodup_cons.mp nd
    simp only [List.toFinset_cons,Finset.sum_insert (by simpa only [List.mem_toFinset] using h.1),accum,ih h.2]
theorem sum_inner_core(n:ℕ)(f:Word→₀ℂ)(s:f.support⊆ballWords n)(u:H):
    (inner ℂ (synth f) u).re=pointSum n (fun p=>(star (f (word p))*u (word p)).re):=by
  classical
  simp only [synth,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_smul_left,ket_eval,Complex.re_sum]
  rw [←sum_word n (fun w=>(star (f w)*u w).re),←list_fin_eq _ (no_repeat n)]
  apply Finset.sum_subset s;intro w _ out
  simp [Finsupp.notMem_support_iff.mp out]
theorem norm_ident(n:ℕ)(f:Word→₀ℂ)(s:f.support⊆ballWords n):‖synth f‖^2=normC n (packet n f):=by
  have e:=sum_inner_core n f s (synth f)
  rw [show (inner ℂ (synth f) (synth f)).re=‖synth f‖^2 from inner_self_eq_norm_sq _] at e
  rw [e];unfold normC;apply congrArg (pointSum n);funext p
  simp only [synth_eval,packet,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im];ring
def tag(w:Word):ℕ:=twice w-1
theorem tag_ok(w:Word):tag w+1=twice w:=by
  cases w with
  | nil=>rfl
  | cons b w=>cases b <;>simp only [tag,twice] <;>omega
theorem tag_step(w:Word)(b:Bool):tag (b::w)=nextT (tag w) b:=by
  simp only [nextT,tag_ok,tag,label_next]
theorem edge_word(w:Word)(b:Bool):signed roots (tag w) b=hop w b:=by rw [signed_eq,tag_ok,label_edge]
theorem site_word(g:ℝ)(w:Word):g*onSite roots (tag w)=diag g w:=by rw [onsite_eq,tag_ok];rfl
def part(b:Bool)(z:ℂ):ℝ:=if b then z.re else z.im
theorem row_ident(g:ℝ)(n:ℕ)(f:Word→₀ℂ)(s:f.support⊆ballWords n)(p:V n)(b:Bool):
    -pencil nextT (fun t=> -(g*onSite roots t)) (signed roots) n 0
      (fun q=>part b (f (word q))) p=part b (vertex g f (word p)):=by
  let w:=word p;let v:=fun q:Word=>part b (f q)
  have out:∀q:Word,n<q.length→v q=0:=by
    intro q h
    have z:f q=0:=Finsupp.notMem_support_iff.mp (fun hq=>Nat.not_lt_of_ge ((ball_mem q n).mp (s hq)) h)
    cases b <;>simp [v,part,z]
  have rows:=full_word_row nextT (fun t=> -(g*onSite roots t)) (signed roots) tag tag_step n v out p
  simp only [coordinate,List.append_nil] at rows
  have localP:localParent (fun q=>signed roots (tag q)) v [] w=part b (parentValue (synth f) w):=by
    cases w with
    | nil=>cases b <;>simp [localParent,parentValue,part]
    | cons a q=>cases b <;>simp [localParent,parentValue,part,v,edge_word,synth_eval,Complex.mul_re,Complex.mul_im]
  have graph':(synth f,vertex g f)∈G g:=(G_spec g _).mpr (subset_closure ⟨f,rfl⟩)
  change -pencil nextT _ _ n (tag []) (fun q=>v (word q)) p=part b (vertex g f w)
  rw [rows,closed_row g graph',tree_row];change -localRow _ _ v [] w=_
  simp only [localRow,List.append_nil,localP,site_word,edge_word]
  cases b <;>simp only [part,v,ite_true,Bool.false_eq_true,ite_false,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,synth_eval] <;>ring

theorem energy_ident(g:ℝ)(n:ℕ)(f:Word→₀ℂ)(s:f.support⊆ballWords n):
    (expectationC nextT (onSite roots) (signed roots) g n 0 (packet n f)).1=(inner ℂ (synth f) (vertex g f)).re:=by
  rw [sum_inner_core n f s]
  unfold expectationC;dsimp only [Prod.fst]
  apply congrArg (pointSum n);funext p
  have r:=row_ident g n f s p true;have i:=row_ident g n f s p false
  simp only [part,ite_true,Bool.false_eq_true,ite_false] at r i
  simp only [rx,ix,packet];rw [r,i]
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im];ring
def fromCone(n:ℕ)(φ:V n→ℝ×ℝ):Word→₀ℂ:=
  let F:=zeroExtend n (fun p=>Complex.mk (φ p).1 (φ p).2)
  Finsupp.onFinset (ballWords n) F fun w h=>(ball_mem w n).mpr (by
    by_contra! l;exact h (cut n _ w l))
theorem from_support(n:ℕ)(φ:V n→ℝ×ℝ):(fromCone n φ).support⊆ballWords n:=by
  intro w h;apply (ball_mem w n).mpr;by_contra! l
  exact (Finsupp.mem_support_iff.mp h) (cut n _ w l)
theorem recover(n:ℕ)(φ:V n→ℝ×ℝ):packet n (fromCone n φ)=φ:=by
  funext p;dsimp only [packet,fromCone,Finsupp.onFinset_apply];rw [kept]
def Fits(n:ℕ)(f:Word→₀ℂ):Prop:=f.support⊆ballWords n
theorem has_cut(f:Word→₀ℂ):∃n,Fits n f:=by
  classical;refine ⟨f.support.sup List.length,?_⟩
  intro w h;exact (ball_mem ..).mpr (Finset.le_sup h)
theorem bounds_original(g c:ℝ)(b:Bool):
    boundC roots g c b ↔ (∀x y:H,(x,y)∈G g→if b then c*‖x‖^2≤(inner ℂ x y).re else (inner ℂ x y).re≤c*‖x‖^2):=by
  cases b with
  | true=>
    simp only [ite_true];rw [lower_closed_iff_core]
    constructor
    · intro h f;obtain ⟨n,s⟩:=has_cut f
      rw [norm_ident n f s,←energy_ident g n f s];exact h n (packet n f)
    · intro h n φ;let f:=fromCone n φ;have s:=from_support n φ
      have e:=h f;rw [norm_ident n f s,←energy_ident g n f s,recover] at e;exact e
  | false=>
    simp only [Bool.false_eq_true,ite_false];rw [upper_closed_iff_core]
    constructor
    · intro h f;obtain ⟨n,s⟩:=has_cut f
      rw [norm_ident n f s,←energy_ident g n f s];exact h n (packet n f)
    · intro h n φ;let f:=fromCone n φ;have s:=from_support n φ
      have e:=h f;rw [norm_ident n f s,←energy_ident g n f s,recover] at e;exact e

theorem original_phase(g:ℝ):
    ((∃c:ℝ,∀x y:H,(x,y)∈G g→c*‖x‖^2≤(inner ℂ x y).re)↔2≤g) ∧
    ((∃c:ℝ,∀x y:H,(x,y)∈G g→(inner ℂ x y).re≤c*‖x‖^2)↔g≤ -2):=by
  constructor
  · simpa only [bounds_original,ite_true] using (finite_thresholds g).1
  · simpa only [bounds_original,Bool.false_eq_true,ite_false] using (finite_thresholds g).2
#print axioms energy_ident
#print axioms original_phase
end
end LQG.Canonical.ChangingSpinTree.FormRealization
