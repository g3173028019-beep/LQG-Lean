import LQG.SpinFoam.ResolvedSymbolContinuity

/-! Uniform stability of the resolved angular equations on each face.
Small attenuation and small cleared CP¹ derivatives force both
normalized transported directions to match, uniformly in boost. This
compactness argument includes singular limiting matrices, not merely
finite frames in a bounded coordinate chart. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix Set Metric
noncomputable section
abbrev V:=(Fin 2→Raw)×(Fin 3→Spinor)×(Fin 2→ℝ)
def mat(x:V)(i:Fin 2):Mat2:=Matrix.of (x.1 i)
def ray(x:V)(i:Fin 3):Spinor:=x.2.1 i
def len(x:V)(i:Fin 2):ℝ:=x.2.2 i
@[fun_prop] theorem cmat(i:Fin 2):Continuous (fun x:V=>mat x i):=by apply continuous_pi;intro a;apply continuous_pi;intro b;exact (continuous_apply b).comp ((continuous_apply a).comp ((continuous_apply i).comp continuous_fst))
@[fun_prop] theorem cray(i:Fin 3):Continuous (fun x:V=>ray x i):=(continuous_apply i).comp (continuous_fst.comp continuous_snd)
@[fun_prop] theorem clen(i:Fin 2):Continuous (fun x:V=>len x i):=(continuous_apply i).comp (continuous_snd.comp continuous_snd)
def box:Set V:=(Set.univ.pi (fun _:Fin 2=>closedBall (0:Raw) 1)) ×ˢ
 ((Set.univ.pi (fun _:Fin 3=>closedBall (0:Spinor) 1)) ×ˢ (Set.univ.pi (fun _:Fin 2=>Icc (0:ℝ) 2)))
theorem box_compact:IsCompact box:=(isCompact_univ_pi (fun _=>isCompact_closedBall _ _)).prod
  ((isCompact_univ_pi (fun _=>isCompact_closedBall _ _)).prod (isCompact_univ_pi (fun _=>isCompact_Icc)))
def good:Set V:={x | (sizeSq (ray x 0)=1 ∧ sizeSq (ray x 1)=1 ∧ sizeSq (ray x 2)=1) ∧
  (pull (mat x 0) (ray x 0)=scale (len x 0) (ray x 1) ∧ pull (mat x 1) (ray x 0)=scale (len x 1) (ray x 2))}
theorem good_closed:IsClosed good:=by
  have h(i:Fin 3):IsClosed {x:V|sizeSq (ray x i)=1}:=isClosed_eq (by fun_prop) continuous_const
  have f(i:Fin 2)(j:Fin 3):IsClosed {x:V|pull (mat x i) (ray x 0)=scale (len x i) (ray x j)}:=isClosed_eq (by fun_prop) (by fun_prop)
  exact ((h 0).inter ((h 1).inter (h 2))).inter ((f 0 1).inter (f 1 2))
def rawLoss(n:ℕ)(p:ℝ)(ξ χ:Spinor)(x:V):ℝ:=
  let z:=ray x 0;let a:=ray x 1;let b:=ray x 2
  let F:=symbol n p (len x 0) (len x 1) (mat x 0) (mat x 1) a b ξ χ
  ‖areaDet a ξ‖+‖areaDet b χ‖+‖F (antipode z)‖+‖F (scale I (antipode z))‖
def discrepancy(ξ χ:Spinor)(x:V):ℝ:=
  ‖areaDet (act (mat x 0) ξ) (act (mat x 1) χ)‖+‖areaDet (act (mat x 0) (antipode ξ)) (act (mat x 1) (antipode χ))‖
theorem cont_loss(n:ℕ)(p:ℝ)(ξ χ:Spinor):Continuous (rawLoss n p ξ χ):=by
  unfold rawLoss;dsimp only;fun_prop
theorem cont_discrepancy(ξ χ:Spinor):Continuous (discrepancy ξ χ):=by unfold discrepancy;fun_prop
theorem loss_to_match(n:ℕ)(p:ℝ){ξ χ:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq χ=1)(x:V)(ok:x∈good)(zero:rawLoss (n+1) p ξ χ x=0):discrepancy ξ χ x=0:=by
  obtain ⟨⟨uz,ua,ub⟩,ma,nb⟩:=ok
  have nzero(u:Spinor)(l:sizeSq u=1):u≠(0,0):=by rintro rfl;simp [sizeSq] at l
  have z4(A B C D:ℂ)(zero:‖A‖+‖B‖+‖C‖+‖D‖=0):A=0 ∧ B=0 ∧ C=0 ∧ D=0:=by
    have a:=norm_nonneg A;have b:=norm_nonneg B;have c:=norm_nonneg C;have d:=norm_nonneg D
    exact ⟨norm_eq_zero.mp (by linarith),norm_eq_zero.mp (by linarith),norm_eq_zero.mp (by linarith),norm_eq_zero.mp (by linarith)⟩
  obtain ⟨x0,y0,r,i⟩:=z4 _ _ _ _ zero
  have alg{a v:Spinor}(ua:sizeSq a=1)(uv:sizeSq v=1)(h:areaDet a v=0):∃c:ℂ,c≠0 ∧ v=scale c a:=by
    obtain ⟨c,hc⟩:=(det_zero_iff a v (nzero _ ua)).1 h
    exact ⟨c,fun e=>nzero _ uv (by rw [hc,e];simp [scale]),hc⟩
  have h:=exceptional_match uz ua ub ma nb (alg ua ux x0) (alg ub uy y0) r i
  simp only [discrepancy,h.1,h.2,norm_zero,zero_add]
theorem uniform_face(n:ℕ)(p:ℝ){ξ χ:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq χ=1)(ε:ℝ)(ep:0<ε):
    ∃c:ℝ,0<c ∧ ∀x∈box, x∈good→ε≤discrepancy ξ χ x→c≤rawLoss (n+1) p ξ χ x:=by
  let S:=box∩(good∩{x| ε≤discrepancy ξ χ x})
  have compactS:IsCompact S:=box_compact.inter_right (good_closed.inter (isClosed_le continuous_const (cont_discrepancy ξ χ)))
  by_cases yes:S.Nonempty
  · obtain ⟨x,hx,mn⟩:=compactS.exists_isMinOn yes (cont_loss (n+1) p ξ χ).continuousOn
    refine ⟨_,?_,fun _ h1 h2 h3=>mn ⟨h1,h2,h3⟩⟩
    by_contra! z
    have pos:0≤rawLoss (n+1) p ξ χ x:=by unfold rawLoss;positivity
    have H:=loss_to_match n p ux uy x hx.2.1 (le_antisymm z pos)
    exact ep.not_ge (H ▸ hx.2.2)
  · exact ⟨1,zero_lt_one,fun x h1 h2 h3=>False.elim (yes ⟨x,h1,h2,h3⟩)⟩
#print axioms uniform_face
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
