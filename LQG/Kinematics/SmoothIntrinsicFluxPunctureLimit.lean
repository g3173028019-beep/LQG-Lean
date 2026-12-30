import LQG.Kinematics.IntrinsicSurfaceFluxStrongRegularity
import LQG.Kinematics.SmoothFluxSampling
/-! A point-contact pulse is a strong limit of ordinary smooth compactly
supported SU(2) smearings, even on the nonseparable intrinsic AL space.
One net works simultaneously on all Hilbert states. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Slices
open PL MeasureTheory Filter Set
open PL.Surface (spike SmoothSmear interpolate)
open scoped Topology
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def approximate (p:Point) (g:SU2) (J:Finset Point):SmoothSmear:=(interpolate J p g).choose
theorem pointnet (p:Point) (g:SU2):Tendsto (fun J=>(approximate p g J).field) atTop (𝓝 (spike p g)):=by
  apply tendsto_pi_nhds.mpr;intro q
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop ({q}:Finset Point)] with J below
  exact (interpolate J p g).choose_spec q (below (Finset.mem_singleton_self _))
theorem smooth_strong (S:Curved.Level) (p:Point) (g:SU2) (v:Hilbert):
    Tendsto (fun J=>fluxU S (approximate p g J).field v) atTop (𝓝 (fluxU S (spike p g) v)):=
  (all_vectors S (fun k:Point→SU2=>k) (fun i=>continuous_apply i) v).continuousAt.tendsto.comp (pointnet p g)
theorem smooth_invariant_spike (S:Curved.Level) (p:Point) (g:SU2) (v:Hilbert)
    (fix:∀u:SmoothSmear,fluxU S u.field v=v):fluxU S (spike p g) v=v:=by
  apply tendsto_nhds_unique (smooth_strong S p g v)
  simpa only [fix] using (tendsto_const_nhds : Tendsto (fun _:Finset Point=>v) atTop (𝓝 v))
#print axioms pointnet
#print axioms smooth_strong
#print axioms smooth_invariant_spike
end LQG.Kinematics.Graph.AnalyticLines.Slices
