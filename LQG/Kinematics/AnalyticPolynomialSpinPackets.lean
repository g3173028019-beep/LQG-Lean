import LQG.Kinematics.FlatDetectsRiggedStates
/-! Exact finite Fourier synthesis of every polynomial in a set of actual
carrier/point frames, simultaneously as a Hilbert vector and at every
individual bank, including the measure-zero flat connection. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Orbits
open PL MeasureTheory Spin Finset
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
theorem chart_value (J:Finset Flag) (s:J→Label) (w:Bank):
    IndexFourier.value (IndexFourier.extend J s) w=PW.scale J s*PW.graphCoefficient J s (Bipartite.limit J w):=by
  let m:=IndexFourier.extend J s
  have sub:m.support⊆J:=Finsupp.support_onFinset_subset
  have loc (i:J):m i.val=s i:=by change (if h:i.val∈J then s ⟨i.val,h⟩ else 0)=s i;simp only [dite_eq_left i.property]
  have weight:(∏i∈m.support,((m i).twiceJ+1:ℝ))=∏i∈J,((m i).twiceJ+1:ℝ):=by
    apply Finset.prod_subset sub;intro i _ h;rw [Finsupp.notMem_support_iff.mp h];change (0:ℝ)+1=1;norm_num
  have vals:(∏i∈m.support,coefficient (m i) (w i))=∏i∈J,coefficient (m i) (w i):=by
    apply Finset.prod_subset sub;intro i _ h;rw [Finsupp.notMem_support_iff.mp h];exact Surface.scalar_spin_zero _ rfl _
  change (↑(Real.sqrt (∏i∈m.support,((m i).twiceJ+1:ℝ))):ℂ)*(∏i∈m.support,coefficient (m i) (w i))=(↑(Real.sqrt (∏i:J,((s i).twiceJ+1:ℝ))):ℂ)*(∏i:J,coefficient (s i) (w i.val))
  rw [weight,vals,←Finset.prod_coe_sort J (fun i:Flag=>((m i).twiceJ+1:ℝ)),←Finset.prod_coe_sort J (fun i:Flag=>coefficient (m i) (w i))]
  simp_rw [loc]
theorem polynomial_packet (J:Finset Flag) {f:C(J→SU2,ℂ)} (hf:f∈PW.graphSpan J):
    ∃p:Packet,synth p=Bipartite.finite J (embed f) ∧ ∀w,polynomial w p=f (Bipartite.limit J w):=by
  induction hf using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨s,rfl⟩:=hx
    let m:=IndexFourier.extend J s;let c:=PW.scale J s
    refine ⟨Finsupp.single m c⁻¹,?_,?_⟩
    · have h:Bipartite.finite J (c • embed (PW.graphCoefficient J s))=IndexFourier.basis m:=IndexFourier.chart J s
      simp only [synth,Finsupp.linearCombination_single];rw [map_smul] at h;rw [←h,smul_smul,inv_mul_cancel₀ (PW.scale_ne J s),one_smul]
    · intro w;change polynomial w (Finsupp.single (IndexFourier.extend J s) (PW.scale J s)⁻¹)=_
      simp only [polynomial,Finsupp.linearCombination_single,smul_eq_mul,chart_value,←mul_assoc,inv_mul_cancel₀ (PW.scale_ne J s),one_mul]
  | zero=>exact ⟨0,by simp,fun _=>by simp⟩
  | add x y _ _ hx hy=>
    obtain ⟨p,hp,px⟩:=hx;obtain ⟨q,hq,qy⟩:=hy
    exact ⟨p+q,by simp [hp,hq],fun w=>by rw [map_add,px,qy];rfl⟩
  | smul a x _ hx=>
    obtain ⟨p,hp,px⟩:=hx;exact ⟨a • p,by simp [hp],fun w=>by rw [map_smul,px];rfl⟩
theorem genuine_test (J:Finset Flag) {f:C(J→SU2,ℂ)} (hf:f∈PW.graphSpan J) (inv:(Bipartite.Γ J).GaugeInvariant f):
    ∃u:tests,(u.val:Hilbert)=Bipartite.vector J f ∧ ∀w,polynomial w (coeff u)=f (Bipartite.limit J w):=by
  obtain ⟨p,eq,v⟩:=polynomial_packet J hf
  let state:gauss:=⟨Bipartite.vector J f,Bipartite.invariant J f inv⟩
  have ok:state∈tests:=⟨p,eq.trans (Bipartite.seen J f inv).symm⟩
  let u:tests:=⟨state,ok⟩
  have h:coeff u=p:=synth_inj ((exact_coeff u).trans ((Bipartite.seen J f inv).trans eq.symm))
  exact ⟨u,rfl,by rw [h];exact v⟩
#print axioms polynomial_packet
#print axioms genuine_test
end LQG.Kinematics.Graph.AnalyticLines.Orbits
