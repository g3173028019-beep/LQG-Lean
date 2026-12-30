import LQG.Kinematics.AnalyticSurfaceUnitary
import LQG.Kinematics.CurvedSpinCharts
/-! Strong continuity for the entire (generally nonmetrizable) product
of all spatial SU(2) smearing values, on arbitrary analytic levels.
The orbit of each state is compact; a dynamics with non-precompact
orbits cannot be one of these purely kinematical profile rotations. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.GeneralSurface.Profile
open PL MeasureTheory SpinChart Filter
open scoped Topology
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
abbrev Fields:=Point→SU2
abbrev Config:=Edge→SU2
theorem pulse_cont (S:Level) (p:ℝ):Continuous (fun z:Fields×Config=>Flux.pulse S p z.1 z.2):=by
  apply continuous_pi;rintro (e|⟨c,s,t⟩)
  · exact (continuous_apply (.inl e:Edge)).comp continuous_snd
  · have ev (x:Edge):Continuous (fun z:Fields×Config=>z.2 x):=(continuous_apply x).comp continuous_snd
    have g:Continuous (fun z:Fields×Config=>z.1 (aSite c p)):=(continuous_apply _).comp continuous_fst
    by_cases l:Flux.active S p (c,s) <;> by_cases r:Flux.active S p (c,t) <;> simp only [Flux.pulse,l,r,ite_true,ite_false,Flux.insertAt]
    · exact ev (arc c s t)
    · exact ((ev (arc c s p)).mul g.inv).mul (ev (arc c p t))
    · exact ((ev (arc c s p)).mul g).mul (ev (arc c p t))
    · exact ev (arc c s t)
theorem batch_cont (S:Level) (P:List ℝ):Continuous (fun z:Fields×Config=>Flux.batch S z.1 P z.2):=by
  induction P with | nil=>exact continuous_snd | cons p ps ih=>exact (pulse_cont S p).comp (continuous_fst.prodMk ih)
theorem arc_cont (S:Level):Continuous (fun z:Fields×Config=>Flux.all S z.1 z.2):=by
  apply continuous_pi;rintro (e|q)
  · exact (continuous_apply (.inl e:Edge)).comp continuous_snd
  · exact (continuous_apply (.inr q:Edge)).comp (batch_cont S ((contacts S q).sort (·≤·)))
theorem old_cont (S:Level):Continuous (fun z:Fields×Config=>onlyOld S z.1 z.2):=by
  apply continuous_pi;rintro (e|q)
  · by_cases eq:e.1=e.2
    · simp only [onlyOld,rotate,dif_pos eq,straightPart];exact (continuous_apply (.inl e:Edge)).comp continuous_snd
    · let D:=lineChart e eq
      have v:Continuous (fun z:Fields×Config=>virtual D (straightPart z.2)):=by
        apply continuous_pi;rintro (b|⟨c,s,t⟩)
        · exact continuous_const
        · exact (continuous_apply (.inl (D.embed s,D.embed t):Edge)).comp continuous_snd
      have prof:Continuous (fun z:Fields×Config=>profile D z.1):=continuous_pi (fun p=>(continuous_apply _).comp continuous_fst)
      have evaluate:Continuous (fun b:Config=>b (.inr (request D e))):=continuous_apply _
      have composed:=evaluate.comp ((arc_cont (virtualLevel D S)).comp (prof.prodMk v))
      simp only [onlyOld,rotate,dif_neg eq];exact composed
  · exact (continuous_apply (.inr q:Edge)).comp continuous_snd
theorem field_cont (S:Level):Continuous (fun z:Fields×Config=>surface S z.1 z.2):=
  (old_cont S).comp (continuous_fst.prodMk (arc_cont S))
def packetC (S:Level) (B:Finset Edge) (f:C(Idx B→SU2,ℂ)):C(Fields,C(Config,ℂ)):=
  (f.comp ⟨(fun z:Fields×Config=>flat B (surface S z.1 z.2)),(continuous_pi fun i=>continuous_apply (edge B i)).comp (field_cont S)⟩).curry
theorem packet_eq (S:Level) (B:Finset Edge) (f:C(Idx B→SU2,ℂ)) (h:Fields):
    ⇑(U S h (pull B (embed f)))=ᵐ[Curved.law] packetC S B f h:=by
  let m:=(flat_law B).comp (surface_law S h)
  change ⇑(Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (embed f)))=ᵐ[Curved.law] _
  rw [←Lp.compMeasurePreserving_comp_apply]
  exact (Lp.coeFn_compMeasurePreserving _ m).trans (m.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar (Idx B)) f))
theorem packet_cont (S:Level) (B:Finset Edge) (f:C(Idx B→SU2,ℂ)):Continuous (fun h:Fields=>U S h (pull B (embed f))):=by
  let v (h:Fields):=U S h (pull B (embed f))
  let F:=packetC S B f
  have bound (a b:Fields):dist (v a) (v b)≤dist (F a) (F b):=by
    have m:∀ᵐ x ∂Curved.law,‖(v a-v b) x‖≤‖F a-F b‖:=by
      filter_upwards [Lp.coeFn_sub (v a) (v b),packet_eq S B f a,packet_eq S B f b] with x eq e g
      change v a x=F a x at e;change v b x=F b x at g
      rw [eq];change ‖v a x-v b x‖≤_;rw [e,g];exact (F a-F b).norm_coe_le_norm x
    simpa [dist_eq_norm,measureUnivNNReal] using Lp.norm_le_of_ae_bound (norm_nonneg (F a-F b)) m
  apply continuous_iff_continuousAt.mpr;intro a;apply Metric.tendsto_nhds.mpr;intro ε pos
  filter_upwards [Metric.tendsto_nhds.mp (F.continuousAt (x:=a)) ε pos] with b close;exact (bound b a).trans_lt close
def reg (S:Level):Submodule ℂ Curved.Hilbert where
  carrier:={v|Continuous (fun h:Fields=>U S h v)}
  zero_mem':=by change Continuous (fun h:Fields=>U S h 0);simpa only [map_zero] using (continuous_const:Continuous (fun _:Fields=>(0:Curved.Hilbert)))
  add_mem' {u v} a b:=by simpa only [Set.mem_ofPred_eq,map_add,Pi.add_def] using a.add b
  smul_mem' z v a:=by simpa only [Set.mem_ofPred_eq,map_smul,Pi.smul_def] using a.const_smul z
theorem strong (S:Level) (v:Curved.Hilbert):Continuous (fun h:Fields=>U S h v):=by
  have inc:SpinChart.waves≤reg S:=by
    apply Submodule.span_le.mpr;rintro _ ⟨⟨B,q⟩,rfl⟩
    change Continuous (fun h:Fields=>U S h (pull B (Spin.PW.scale _ q • embed (Spin.PW.graphCoefficient _ q))))
    simpa only [map_smul,Pi.smul_def] using (packet_cont S B (Spin.PW.graphCoefficient _ q)).const_smul (Spin.PW.scale _ q)
  have dense:v∈SpinChart.waves.topologicalClosure:=by rw [SpinChart.total];trivial
  apply continuous_iff_continuousAt.mpr;intro h;apply Metric.tendsto_nhds.mpr;intro ε he
  obtain ⟨w,hw,close⟩:=Metric.mem_closure_iff.mp dense (ε/3) (by positivity)
  have c:Continuous (fun s:Fields=>U S s w):=inc hw
  filter_upwards [Metric.tendsto_nhds.mp (c.continuousAt (x:=h)) (ε/3) (by positivity)] with k near
  calc dist (U S k v) (U S h v) ≤ dist (U S k v) (U S k w)+dist (U S k w) (U S h w)+dist (U S h w) (U S h v):=dist_triangle4 _ _ _ _
       _<ε:=by rw [(U S k).isometry.dist_eq,(U S h).isometry.dist_eq,dist_comm w v];linarith
theorem compact_orbit (S:Level) (v:Curved.Hilbert):IsCompact (Set.range (fun h:Fields=>U S h v)):=isCompact_range (strong S v)
theorem relatively_compact (S:Level) {T:Type*} (h:T→Fields) (v:Curved.Hilbert):
    IsCompact (closure (Set.range (fun t=>U S (h t) v))):=
  (compact_orbit S v).of_isClosed_subset isClosed_closure (closure_minimal (fun _ e=>by obtain ⟨t,rfl⟩:=e;exact ⟨h t,rfl⟩) (compact_orbit S v).isClosed)
#print axioms strong
#print axioms compact_orbit
#print axioms relatively_compact
end LQG.Kinematics.Graph.Curved.GeneralSurface.Profile
