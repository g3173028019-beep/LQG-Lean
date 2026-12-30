import LQG.Kinematics.IntrinsicHolonomyCylinderDensity
import LQG.Kinematics.AllProfileTopology
/-! Strong regularity of nonabelian flux on the full intrinsic AL Hilbert
space. The profile is only required to be continuous in time separately
at each puncture. Spatial translations, in contrast, are not regular. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Slices
open PL MeasureTheory Set Cylinders
set_option backward.isDefEq.respectTransparency false
variable {X:Type*} [TopologicalSpace X] (S:Curved.Level) (h:X→Point→SU2) (hc:∀p,Continuous fun t=>h t p)
include hc
theorem jointly:Continuous (fun z:X×Connection=>pulse S (h z.1) z.2):=by
  apply continuous_pi;intro e
  have mv:Continuous (simulated e.c):=by
    apply continuous_pi;rintro (_|⟨_,s,t⟩)
    · exact continuous_const
    · exact continuous_apply _
  have prof:Continuous (fun z:X×Connection=>profile (h z.1) e.c):=continuous_pi (fun _=>(hc _).comp continuous_fst)
  have old:=Curved.GeneralSurface.Profile.arc_cont (level S e.c)
  exact (continuous_apply (query e)).comp (old.comp (prof.prodMk (mv.comp continuous_snd)))
def track (J:Finset Arc) (f:C(J→SU2,ℂ)):C(X,C(Connection,ℂ)):=
  (f.comp ⟨fun z:X×Connection=>project J (pulse S (h z.1) z.2),(show Continuous (project J) from continuous_pi (fun j:J=>continuous_apply j.val)).comp (jointly S h hc)⟩).curry
theorem tracks (J:Finset Arc) (f:C(J→SU2,ℂ)) (t:X):
    ⇑(fluxU S (h t) (packet J f))=ᵐ[law] (track S h hc J f t):=
  (Lp.coeFn_compMeasurePreserving _ (invariant S (h t))).trans ((invariant S (h t)).quasiMeasurePreserving.ae_eq_comp (represents J f))
theorem packet_regular (J:Finset Arc) (f:C(J→SU2,ℂ)):Continuous (fun t=>fluxU S (h t) (packet J f)):=by
  let v (t:X):=fluxU S (h t) (packet J f);let F:=track S h hc J f
  have bound (s t:X):dist (v s) (v t)≤dist (F s) (F t):=by
    have m:∀ᵐ a ∂law,‖(v s-v t) a‖≤‖F s-F t‖:=by
      filter_upwards [Lp.coeFn_sub (v s) (v t),tracks S h hc J f s,tracks S h hc J f t] with a eq es et
      change (v s) a=F s a at es;change (v t) a=F t a at et
      rw [eq];change ‖v s a-v t a‖≤_;rw [es,et];exact (F s-F t).norm_coe_le_norm a
    simpa [dist_eq_norm,measureUnivNNReal] using Lp.norm_le_of_ae_bound (norm_nonneg (F s-F t)) m
  apply continuous_iff_continuousAt.mpr;intro t;apply Metric.tendsto_nhds.mpr;intro ε pos
  filter_upwards [Metric.tendsto_nhds.mp (F.continuousAt (x:=t)) ε pos] with s close;exact (bound s t).trans_lt close
omit hc in
def regular:Submodule ℂ Hilbert where
  carrier:={v|Continuous (fun t=>fluxU S (h t) v)}
  zero_mem':=by change Continuous (fun t=>fluxU S (h t) 0);simpa only [map_zero] using (continuous_const:Continuous (fun _:X=>(0:Hilbert)))
  add_mem' {u v} hu hv:=by simpa only [Set.mem_ofPred_eq,map_add,Pi.add_def] using hu.add hv
  smul_mem' z v hv:=by simpa only [Set.mem_ofPred_eq,map_smul,Pi.smul_def] using hv.const_smul z
theorem all_vectors (u:Hilbert):Continuous (fun t=>fluxU S (h t) u):=by
  have inc:Cylinders.waves≤regular S h:=by
    apply Submodule.span_le.mpr;rintro _ ⟨J,f,rfl⟩;exact packet_regular S h hc J f
  have dense:u∈Cylinders.waves.topologicalClosure:=by rw [Cylinders.total];trivial
  apply continuous_iff_continuousAt.mpr;intro t;apply Metric.tendsto_nhds.mpr;intro ε he
  obtain ⟨w,hw,close⟩:=Metric.mem_closure_iff.mp dense (ε/3) (by positivity)
  have cont:Continuous (fun s=>fluxU S (h s) w):=inc hw
  filter_upwards [Metric.tendsto_nhds.mp (cont.continuousAt (x:=t)) (ε/3) (by positivity)] with s hs
  calc dist (fluxU S (h s) u) (fluxU S (h t) u) ≤ dist (fluxU S (h s) u) (fluxU S (h s) w)+dist (fluxU S (h s) w) (fluxU S (h t) w)+dist (fluxU S (h t) w) (fluxU S (h t) u):=dist_triangle4 _ _ _ _
       _<ε:=by rw [(fluxU S (h s)).isometry.dist_eq,(fluxU S (h t)).isometry.dist_eq,dist_comm w u];linarith
omit h hc in
theorem compact_profile_orbit (u:Hilbert):IsCompact (Set.range (fun k:Point→SU2=>fluxU S k u)):=isCompact_range (all_vectors S (fun k:Point→SU2=>k) (fun p=>continuous_apply p) u)
#print axioms compact_profile_orbit
#print axioms jointly
#print axioms all_vectors
end LQG.Kinematics.Graph.AnalyticLines.Slices
