import LQG.Kinematics.IntrinsicBipartiteNetworks
/-! Finite bipartite graph restrictions of a global Gauss vector
satisfy the full independent carrier-frame/spatial-vertex Gauss constraints.
This is proved for square-integrable equivalence classes by the adjoint;
no simultaneous overcountable almost-everywhere assertion is needed. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Bipartite
open PL Set MeasureTheory Spin
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq Classical.propDecidable
def graph:Graph Node Flag:=⟨source,target⟩
def α (g:Node→SU2):BankH→ₗᵢ[ℂ]BankH:=Lp.compMeasurePreservingₗᵢ ℂ _ (Infinite.gauge graph g)
theorem observer (g:Node→SU2) (w:Bank):observe (graph.gauge g w)=gauge (g ∘ Sum.inr) (observe w):=by
  funext e
  change (g (.inl e.c)*w e.src*(g (.inr e.start))⁻¹)⁻¹*(g (.inl e.c)*w e.dst*(g (.inr e.finish))⁻¹)=g (.inr e.start)*((w e.src)⁻¹*w e.dst)*(g (.inr e.finish))⁻¹
  group
theorem induced (g:Node→SU2) (v:Hilbert):α g (view v)=view (G (g ∘ Sum.inr) v):=by
  apply Lp.ext
  let m:=Infinite.gauge graph g;let b:=gauge_law (g ∘ Sum.inr)
  filter_upwards [Lp.coeFn_compMeasurePreserving (view v) m,m.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v observed),
    Lp.coeFn_compMeasurePreserving (G (g ∘ Sum.inr) v) observed,observed.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v b)] with w p q r s
  exact p.trans (q.trans ((congrArg v (observer g w)).trans (s.symm.trans r.symm)))
theorem bank_fixed (v:gauss) (g:Node→SU2):α g (view v.val)=view v.val:=by rw [induced,v.property]
def extend (J:Finset Flag) (h:sites J→SU2) (v:Node):SU2:=if hv:v∈sites J then h ⟨v,hv⟩ else 1
theorem exact_extend (J:Finset Flag) (h:sites J→SU2):(extend J h) ∘ Subtype.val=h:=by funext i;simp [extend,Function.comp_def]
theorem cut (J:Finset Flag) (g:Node→SU2) (w:Bank):limit J (graph.gauge g w)=(Γ J).gauge (g ∘ Subtype.val) (limit J w):=rfl
theorem finite_gauge (J:Finset Flag) (g:Node→SU2) (u:Space J):α g (finite J u)=finite J ((Γ J).gaugeL2 (g ∘ Subtype.val) u):=by
  apply Lp.ext
  let m:=Infinite.gauge graph g;let b:=_root_.LQG.Kinematics.Graph.graph_gauge_haar (Γ J) (g ∘ Subtype.val)
  filter_upwards [Lp.coeFn_compMeasurePreserving (finite J u) m,m.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u (actual J)),
    Lp.coeFn_compMeasurePreserving ((Γ J).gaugeL2 (g ∘ Subtype.val) u) (actual J),(actual J).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u b)] with w p q r s
  exact p.trans (q.trans ((congrArg u (cut J g w)).trans (s.symm.trans r.symm)))
def adj (J:Finset Flag):= (finite J).toContinuousLinearMap.adjoint
theorem pair (J:Finset Flag) (v:Space J) (y:BankH):inner ℂ v (adj J y)=inner ℂ (finite J v) y:=(finite J).toContinuousLinearMap.adjoint_inner_right v y
theorem finite_constraint (J:Finset Flag) (y:gauss):adj J (view y.val)∈(Γ J).gaussSpace:=by
  intro h;let v:=adj J (view y.val);let W:=(Γ J).gaugeL2 h;let g:=extend J h
  have eq:α g (finite J v)=finite J (W v):=by rw [finite_gauge,exact_extend]
  have same:inner ℂ (W v) v=inner ℂ v v:=by
    calc _=inner ℂ (finite J (W v)) (view y.val):=pair .. 
         _=inner ℂ (α g (finite J v)) (α g (view y.val)):=congrArg₂ (inner ℂ) eq.symm (bank_fixed y g).symm
         _=inner ℂ (finite J v) (view y.val):=(α g).inner_map_map _ _
         _=_:=(pair ..).symm
  have z:‖W v-v‖^2=0:=by rw [norm_sub_sq (𝕜:=ℂ),same,W.norm_map,inner_self_eq_norm_sq];ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero z))
#print axioms observer
#print axioms finite_constraint
end LQG.Kinematics.Graph.AnalyticLines.Bipartite
