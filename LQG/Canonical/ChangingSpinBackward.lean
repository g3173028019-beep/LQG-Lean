import LQG.Canonical.ChangingSpinVirial
/-! The adjoint of the exact history shift acts by removing the oldest
minus loop. The finite core is invariant, so the backward rank-one
identity extends to the actual graph closure by continuity. -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open scoped InnerProductSpace
def back:H→L[ℂ]H:=S.toContinuousLinearMap.adjoint
@[simp] theorem back_eval(x:H)(p:Word):back x p=x (step p):=by
  rw [←ket_eval p,back,ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (S (ket p)) x=_;rw [S_ket,ket_eval]
open scoped Classical in
def trim(p:Word):Word→₀ℂ:=if h:p∈Set.range step then Finsupp.single (Classical.choose h) 1 else 0
theorem trim_step(p:Word):trim (step p)=Finsupp.single p 1:=by
  have h:step p∈Set.range step:=⟨p,rfl⟩
  rw [trim,dif_pos h,step_injective (Classical.choose_spec h)]
theorem back_ket(p:Word):back (ket p)=synth (trim p):=by
  apply lp.ext;funext q;change back (ket p) q=synth (trim p) q
  rw [back_eval];by_cases h:p∈Set.range step
  · obtain ⟨p,rfl⟩:=h;rw [trim_step,finite_ket,ket_coeff,ket_coeff];simp [step_injective.eq_iff]
  · rw [trim,dif_neg h,map_zero,ket_coeff,if_neg (by intro e;exact h ⟨q,e.symm⟩)];rfl
def backCore:(Word→₀ℂ)→ₗ[ℂ](Word→₀ℂ):=Finsupp.linearCombination ℂ trim
theorem synth_back(f:Word→₀ℂ):synth (backCore f)=back (synth f):=by
  have h:synth.comp backCore=back.toLinearMap.comp synth:=by
    apply Finsupp.lhom_ext;intro p c
    simp [synth,backCore,back_ket]
  exact LinearMap.congr_fun h f
theorem root_symmetric(x y:H):inner ℂ (Z x) y=inner ℂ x (Z y):=by
  rw [Z_apply,Z_apply,inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,ket_eval,←inner_conj_symm (𝕜:=ℂ) x (ket []),ket_eval,Complex.conj_ofReal]
  ring
theorem ket_vertex(g:ℝ)(p:Word)(f:Word→₀ℂ):
    inner ℂ (ket p) (vertex g f)=inner ℂ (column g p) (synth f):=by
  simpa only [finite_ket,finite_vertex] using (core_sym g (Finsupp.single p 1) f).symm
theorem back_column(g:ℝ)(p:Word):S (column g p)=column g (step p)-Z (ket p):=by
  rw [Z_ket,commutator_column];abel
theorem backward_eq(g:ℝ)(f:Word→₀ℂ):vertex g (backCore f)=back (vertex g f)-Z (synth f):=by
  apply lp.ext;funext p;change vertex g (backCore f) p=_
  rw [←ket_eval p,ket_vertex,synth_back,back,ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (S (column g p)) (synth f)=_
  rw [back_column,inner_sub_left,←ket_vertex,root_symmetric,ket_eval,ket_eval]
  change vertex g f (step p)-Z (synth f) p=back (vertex g f) p-Z (synth f) p
  rw [back_eval]
theorem closure_transport {K:Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (s:Set (K×K))(D Z:K→L[ℂ]K)(maps:∀p∈s,(D p.1,D p.2-Z p.1)∈s):
    ∀p∈closure s,(D p.1,D p.2-Z p.1)∈closure s:=by
  let T(p:K×K):K×K:=(D p.1,D p.2-Z p.1)
  have ct:Continuous T:=by unfold T;fun_prop
  have h:Set.MapsTo T s s:=fun _ hp=>maps _ hp
  exact fun _ hp=>h.closure ct hp
theorem graph_back(g:ℝ){x y:H}(h:(x,y)∈closure (graph g)):
    (back x,back y-Z x)∈closure (graph g):=by
  apply closure_transport (graph g) back Z _ (x,y) h
  rintro _ ⟨f,rfl⟩;exact ⟨backCore f,Prod.ext (synth_back _) (backward_eq g f)⟩
#print axioms back_eval
#print axioms backward_eq
#print axioms graph_back
end
end LQG.Canonical.ChangingSpinTree
