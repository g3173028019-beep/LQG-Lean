import LQG.SpinFoam.ResolvedAngularCompactness

/-! Use the bounded *physical* loss, not an unweighted symbolic residual.
The overlap power multiplying the first jet is exactly what appears
when differentiating an unlogged EPRL coherent face. No inverse overlap
or lower bound at an angular zero enters the final compactness estimate. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix Set
noncomputable section
def kernelLoss(n:ℕ)(p:ℝ)(ξ χ:Spinor)(x:V):ℝ:=
  let z:=ray x 0;let a:=ray x 1;let b:=ray x 2
  let q:=‖crossQ a b ξ χ‖
  let F:=symbol (n+1) p (len x 0) (len x 1) (mat x 0) (mat x 1) a b ξ χ
  |1-q|+q^n*(‖F (antipode z)‖+‖F (scale I (antipode z))‖)
theorem overlap_bound{a ξ:Spinor}(ua:sizeSq a=1)(ux:sizeSq ξ=1):‖herm a ξ‖≤1:=by
  have L:=lagrange a ξ;rw [ua,ux,one_mul,normSq_eq_norm_sq] at L
  nlinarith [normSq_nonneg (areaDet a ξ),norm_nonneg (herm a ξ)]
theorem full_overlap{a ξ:Spinor}(ua:sizeSq a=1)(ux:sizeSq ξ=1)(h:‖herm a ξ‖=1):areaDet a ξ=0:=by
  have L:=lagrange a ξ;rw [ua,ux,one_mul,normSq_eq_norm_sq,h,one_pow] at L
  exact normSq_eq_zero.mp (by linarith)
theorem joint_one{a b ξ χ:Spinor}(ua:sizeSq a=1)(ub:sizeSq b=1)(ux:sizeSq ξ=1)(uy:sizeSq χ=1)(q:‖crossQ a b ξ χ‖=1):areaDet a ξ=0 ∧ areaDet b χ=0:=by
  rw [crossQ,norm_mul,herm_swap χ b,Complex.norm_conj] at q
  have ax:=overlap_bound ua ux;have by':=overlap_bound ub uy
  have h1:1≤‖herm a ξ‖:=by rw [←q];exact mul_le_of_le_one_right (norm_nonneg _) by'
  have h2:1≤‖herm b χ‖:=by rw [←q];exact mul_le_of_le_one_left (norm_nonneg _) ax
  exact ⟨full_overlap ua ux (le_antisymm ax h1),full_overlap ub uy (le_antisymm by' h2)⟩
theorem cKernelLoss(n:ℕ)(p:ℝ)(ξ χ:Spinor):Continuous (kernelLoss n p ξ χ):=by unfold kernelLoss crossQ;dsimp only;fun_prop
theorem loss_zero(n:ℕ)(p:ℝ){ξ χ:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq χ=1){x:V}(ok:x∈good)(z:kernelLoss n p ξ χ x=0):discrepancy ξ χ x=0:=by
  let q:=‖crossQ (ray x 1) (ray x 2) ξ χ‖
  let F:=symbol (n+1) p (len x 0) (len x 1) (mat x 0) (mat x 1) (ray x 1) (ray x 2) ξ χ
  let w:=antipode (ray x 0)
  change |1-q|+q^n*(‖F w‖+‖F (scale I w)‖)=0 at z
  have qn:0≤q:=norm_nonneg _
  have h:=add_eq_zero_iff_of_nonneg (abs_nonneg (1-q)) (mul_nonneg (pow_nonneg qn n) (add_nonneg (norm_nonneg (F w)) (norm_nonneg (F (scale I w)))))
  obtain ⟨qe,test⟩:=h.mp z
  have one:q=1:=by have e:=abs_eq_zero.mp qe;linarith
  rw [one,one_pow,one_mul] at test
  obtain ⟨l,r⟩:=(add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp test
  have pair:=joint_one ok.1.2.1 ok.1.2.2 ux uy one
  apply loss_to_match n p ux uy x ok
  change ‖areaDet _ _‖+‖areaDet _ _‖+‖F w‖+‖F (scale I w)‖=0
  rw [pair.1,pair.2,norm_zero,l,r];norm_num
theorem uniform_actual(n:ℕ)(p:ℝ){ξ χ:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq χ=1)(ε:ℝ)(ep:0<ε):
    ∃c:ℝ,0<c ∧ ∀x∈box,x∈good→ε≤discrepancy ξ χ x→c≤kernelLoss n p ξ χ x:=by
  let S:=box∩(good∩{x| ε≤discrepancy ξ χ x})
  have hc:IsCompact S:=box_compact.inter_right (good_closed.inter (isClosed_le continuous_const (cont_discrepancy ξ χ)))
  by_cases yes:S.Nonempty
  · obtain ⟨x,hx,least⟩:=hc.exists_isMinOn yes (cKernelLoss n p ξ χ).continuousOn
    refine ⟨_,?_,fun y a b c=>least ⟨a,b,c⟩⟩
    by_contra! z
    have nn:0≤kernelLoss n p ξ χ x:=by unfold kernelLoss;positivity
    have e:=loss_zero n p ux uy hx.2.1 (le_antisymm z nn)
    exact ep.not_ge (e ▸ hx.2.2)
  · exact ⟨1,zero_lt_one,fun x a b c=>False.elim (yes ⟨x,a,b,c⟩)⟩
#print axioms uniform_actual
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
