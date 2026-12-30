import LQG.Kinematics.LocalFluxOrbit
/-! Product-topology continuity of the entire surface rotation group:
pointwise convergence of the group-valued smearing implies strong
convergence on every AL vector. The surface group may be nonmetrizable;
the assertion therefore applies to genuine nets too. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Spatial
open MeasureTheory SpinAxis Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
abbrev Fields := Point→SU2
def sample (n:Plane) (J:Finset Segment) (z:Fields×Triple J) (i:Atoms J) : SU2 :=
  let s:=loc J i
  let c:=z.1 (hit n s.1 s.2)
  if 0<n s.1 then (if 0<n s.2 then z.2.1 i else z.2.2.1 i*c⁻¹*z.2.2.2 i)
    else (if 0<n s.2 then z.2.2.1 i*c*z.2.2.2 i else z.2.1 i)
theorem sample_cont (n:Plane) (J:Finset Segment) : Continuous (sample n J) := by
  apply continuous_pi; intro i
  by_cases l:0<n (loc J i).1 <;> by_cases r:0<n (loc J i).2 <;> simp only [sample,l,r,ite_true,ite_false] <;> fun_prop
def sectionAt (n:Plane) (J:Finset Segment) (f:C(Atoms J→SU2,ℂ)) : C(Fields,C(Triple J,ℂ)) :=
  (f.comp ⟨sample n J,sample_cont n J⟩).curry
theorem chart (n:Plane) (J:Finset Segment) (f:C(Atoms J→SU2,ℂ)) (h:Fields) :
    U n h (finitePull J (embed f))=fromJoint n J (sectionAt n J f h) := by
  let joint:=jointMP n J; let flat:=finiteMP J; let move:=flux_haar n h
  have X:=(flat.comp move).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar _) f)
  have Y:=joint.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (jointLaw n J) (sectionAt n J f h))
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (embed f))=Lp.compMeasurePreserving _ _ _
  rw [←Lp.compMeasurePreserving_comp_apply]; apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (embed f) (flat.comp move),
    Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 (jointLaw n J) ℂ (sectionAt n J f h)) joint,X,Y] with a l r hx hy
  exact l.trans (hx.trans (hy.symm.trans r.symm))
def regular (n:Plane) : Submodule ℂ GlobalH where
  carrier:={v|Continuous (fun h:Fields=>U n h v)}
  zero_mem':=by change Continuous (fun h:Fields=>U n h 0);simpa only [map_zero] using (continuous_const:Continuous (fun _:Fields=>(0:GlobalH)))
  add_mem' {x y} hx hy:=by simpa only [Set.mem_ofPred_eq,map_add,Pi.add_def] using hx.add hy
  smul_mem' c x hx:=by simpa only [Set.mem_ofPred_eq,map_smul,Pi.smul_def] using hx.const_smul c
theorem waves_regular (n:Plane) : waves≤regular n := by
  apply Submodule.span_le.mpr; rintro _ ⟨⟨J,s⟩,rfl⟩
  change Continuous (fun h:Fields=>U n h (finitePull J (Spin.PW.scale _ s • embed (Spin.PW.graphCoefficient _ s))))
  simp only [map_smul,chart]
  exact ((fromJoint n J).continuous.comp (sectionAt n J (Spin.PW.graphCoefficient _ s)).continuous).const_smul (Spin.PW.scale _ s)
theorem pointwise_strong (n:Plane) (v:GlobalH) : Continuous (fun h:Fields=>U n h v) := by
  apply continuous_iff_continuousAt.mpr; intro h; apply Metric.tendsto_nhds.mpr; intro ε he
  have dense:v∈waves.topologicalClosure:=by rw [packets_total];trivial
  obtain ⟨w,hw,close⟩:=Metric.mem_closure_iff.mp dense (ε/3) (by positivity)
  have cont:Continuous (fun k:Fields=>U n k w):=waves_regular n hw
  filter_upwards [Metric.tendsto_nhds.mp (cont.continuousAt (x:=h)) (ε/3) (by positivity)] with k hk
  calc dist (U n k v) (U n h v) ≤ dist (U n k v) (U n k w)+dist (U n k w) (U n h w)+dist (U n h w) (U n h v) := dist_triangle4 _ _ _ _
       _ < ε := by rw [(U n k).isometry.dist_eq,(U n h).isometry.dist_eq,dist_comm w v];linarith
def weighted (n:Plane) (d:Point→Direction) (a:Point→ℝ) (t:ℝ) := U n (fun p=>curve (d p) (a p*t))
theorem weighted_cont (n:Plane) (d:Point→Direction) (a:Point→ℝ) (v:GlobalH) :
    Continuous (fun t=>weighted n d a t v) :=
  (pointwise_strong n v).comp (continuous_pi (fun p=>(curve_cont (d p)).comp (continuous_const.mul continuous_id)))
theorem weighted_add (n:Plane) (d:Point→Direction) (a:Point→ℝ) (s t:ℝ) (v:GlobalH) :
    weighted n d a (s+t) v=weighted n d a s (weighted n d a t v) := by
  simp only [weighted,pull_mul,mul_add,add_comm (a _*s),curve_add]

#print axioms pointwise_strong
#print axioms weighted_cont
end LQG.Kinematics.Graph.PL.Surface.Spatial
