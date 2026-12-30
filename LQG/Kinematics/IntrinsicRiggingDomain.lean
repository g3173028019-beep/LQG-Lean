import LQG.Kinematics.IntrinsicDiffFlagStabilizers
/-! The finite magnetic packet rigging acts on a dense subdomain of the
real analytic-line Gauss Hilbert space. Actual projected bipartite
networks descend from normalized flag polynomials; frame redundancies
are not counted as physical degrees of freedom. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Orbits
open PL Set MeasureTheory Spin Bipartite
open scoped Pointwise InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev PacketSpace:=Mode→₀ℂ
def synth:PacketSpace→ₗ[ℂ]Bipartite.BankH:=Finsupp.linearCombination ℂ IndexFourier.basis
theorem synth_inj:Function.Injective synth:=linearIndependent_iff_injective_finsuppLinearCombination.mp (IndexFourier.orthonormal (I:=Flag)).linearIndependent
def observedState:gauss→ₗ[ℂ]Bipartite.BankH:=view.toLinearMap.comp gauss.subtype
def tests:Submodule ℂ gauss:=synth.range.comap observedState
theorem raw_mode (J:Finset Flag) (n:J→ℕ) (p:Spin.Indices n):Bipartite.finite J (embed (Spin.net n p))∈synth.range:=by
  let s:=Block.labels n p;let m:=IndexFourier.extend J s;let z:=PW.scale J s
  have h:IndexFourier.basis m∈synth.range:=⟨Finsupp.single m 1,by simp [synth]⟩
  have eq:Bipartite.finite J (z • embed (Spin.net n p))=IndexFourier.basis m:=IndexFourier.chart J s
  rw [map_smul] at eq
  have cancel:=synth.range.smul_mem z⁻¹ (eq.symm ▸ h)
  have nz:z≠0:=PW.scale_ne J s
  simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul] using cancel
theorem explicit_mean {V E:Type*} [Fintype V] [Fintype E] (graph:Graph V E) (n:E→ℕ) (p:Spin.Indices n):
    graph.gaussMean (Spin.net n p)=∑q,magneticProjector graph n p q • Spin.net n q:=by
  ext a;simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Block.vertexAmps];exact gauss_network graph n p a
theorem all_nets (b:Network):ket b∈tests:=by
  rcases b with ⟨J,n,p⟩
  change view (vector J ((Γ J).gaussMean (Spin.net n p)))∈synth.range
  rw [seen J _ ((Γ J).gaussMean_invariant _)]
  rw [explicit_mean (Γ J) n p,map_sum,map_sum];apply synth.range.sum_mem;intro q _;rw [map_smul,map_smul];exact synth.range.smul_mem _ (raw_mode J n q)
theorem dense:tests.topologicalClosure=⊤:=by
  apply top_unique;rw [←complete_domain];apply Submodule.topologicalClosure_mono
  exact Submodule.span_le.mpr (by rintro x ⟨b,rfl⟩;exact all_nets b)
theorem natural (F:Diff) (v:Hilbert):view (U F v)=bankU F (view v):=by
  apply Lp.ext
  let a:=covariant F;let b:=frames_law F
  filter_upwards [Lp.coeFn_compMeasurePreserving (U F v) observed,observed.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v a),
    Lp.coeFn_compMeasurePreserving (view v) b,b.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v observed)] with w h k l m
  exact h.trans (k.trans (m.symm.trans l.symm))
def shifted (F:Diff):PacketSpace→ₗ[ℂ]PacketSpace:=Finsupp.linearCombination ℂ (fun m=>Finsupp.single (F•m) 1)
theorem synth_move (F:Diff) (p:PacketSpace):synth (shifted F p)=bankU F (synth p):=by
  have eq:synth.comp (shifted F)=(bankU F).toLinearMap.comp synth:=by
    apply Finsupp.lhom_ext;intro i z;simp [LinearMap.comp_apply,shifted,synth,moved]
  exact LinearMap.congr_fun eq p
def carried (F:Diff) (v:tests):tests:=
  ⟨gauss_unitary F v.val,by
    obtain ⟨p,e⟩:=v.property;refine ⟨shifted F p,?_⟩;rw [synth_move,e]
    exact (natural F v.val.val).symm⟩
def coeff (v:tests):PacketSpace:=v.property.choose
theorem exact_coeff (v:tests):synth (coeff v)=observedState v.val:=v.property.choose_spec
def analyse:tests→ₗ[ℂ]PacketSpace where
  toFun:=coeff
  map_add' u v:=synth_inj (by simp only [map_add,exact_coeff,Submodule.coe_add])
  map_smul' a u:=synth_inj (by simp only [map_smul,exact_coeff,Submodule.coe_smul_of_tower,RingHom.id_apply])
theorem coeff_carried (F:Diff) (u:tests):coeff (carried F u)=shifted F (coeff u):=by
  apply synth_inj;rw [exact_coeff,synth_move,exact_coeff];exact natural F _
#print axioms all_nets
#print axioms dense
#print axioms coeff_carried
end LQG.Kinematics.Graph.AnalyticLines.Orbits
