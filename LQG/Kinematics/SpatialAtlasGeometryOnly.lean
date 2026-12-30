import LQG.Kinematics.GeometricSpatialAutomorphisms
/-! Geometry-only membership test. A spatial homeomorphism is locally strictly
monotone along any interval mapped into a carrier. Orientation is therefore
deduced on every half-germ, not supplied along with an AL action. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
open PL Set Filter GermDiff
open scoped Topology
set_option backward.isDefEq.respectTransparency false
theorem parameter_order (F:Point≃ₜPoint) (c d:Track) {a b:ℝ} (dir:a ≤ b) (im:∀t∈Icc a b,On F c d t):
    StrictMonoOn (par F c d) (Icc a b) ∨ StrictAntiOn (par F c d) (Icc a b):=by
  apply (par_cont F c d).continuousOn.strictMonoOn_of_injOn_Icc' dir
  intro x hx y hy eq;apply point_inj c;apply F.injective
  exact (im x hx).symm.trans ((congrArg (point d) eq).trans (im y hy))
theorem orient (F:Point≃ₜPoint) (h:HasGerms F):Oriented F:=by
  intro c r s;obtain ⟨d,im⟩:=h c r s;obtain ⟨e,ep,inc⟩:=Metric.mem_nhdsWithin_iff.mp im
  have limits:Tendsto (par F c d) (germ s r) (𝓝 (par F c d r)):=(par_cont F c d).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  cases s with
  | left=>
    let l:=r-e/2
    have lt:l<r:=by dsimp [l];linarith
    have onWindow:∀t∈Icc l r,On F c d t:=by
      intro t ht;apply inc;refine ⟨?_,ht.2⟩
      change |t-r|<e;rw [abs_lt];dsimp [l] at ht;constructor <;> linarith [ht.1,ht.2]
    have root:r∈Icc l r:=⟨lt.le,le_rfl⟩
    have window:Icc l r∈germ .left r:=inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds lt)) (show Iic r∈germ .left r from self_mem_nhdsWithin)
    rcases parameter_order F c d lt.le onWindow with up|down
    · exact ⟨d,.left,onWindow r root,im,tendsto_nhdsWithin_iff.mpr ⟨limits,Filter.mem_of_superset window (fun t ht=>up.monotoneOn ht root ht.2)⟩⟩
    · exact ⟨d,.right,onWindow r root,im,tendsto_nhdsWithin_iff.mpr ⟨limits,Filter.mem_of_superset window (fun t ht=>down.antitoneOn ht root ht.2)⟩⟩
  | right=>
    let u:=r+e/2
    have lt:r<u:=by dsimp [u];linarith
    have onWindow:∀t∈Icc r u,On F c d t:=by
      intro t ht;apply inc;refine ⟨?_,ht.1⟩
      change |t-r|<e;rw [abs_lt];dsimp [u] at ht;constructor <;> linarith [ht.1,ht.2]
    have root:r∈Icc r u:=⟨le_rfl,lt.le⟩
    have window:Icc r u∈germ .right r:=inter_mem (show Ici r∈germ .right r from self_mem_nhdsWithin) (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds lt))
    rcases parameter_order F c d lt.le onWindow with up|down
    · exact ⟨d,.right,onWindow r root,im,tendsto_nhdsWithin_iff.mpr ⟨limits,Filter.mem_of_superset window (fun t ht=>up.monotoneOn root ht ht.1)⟩⟩
    · exact ⟨d,.left,onWindow r root,im,tendsto_nhdsWithin_iff.mpr ⟨limits,Filter.mem_of_superset window (fun t ht=>down.antitoneOn root ht ht.1)⟩⟩
theorem geometry_only (F:Point≃ₜPoint):F∈GermDiff.spatial ↔
    ContDiff ℝ 1 F ∧ ContDiff ℝ 1 F.symm ∧ HasGerms F ∧ HasGerms F.symm:=by
  rw [member_iff];exact ⟨fun ⟨a,i,b,k⟩=>⟨a,i,forget b,forget k⟩,fun ⟨a,i,b,k⟩=>⟨a,i,orient _ b,orient _ k⟩⟩
#print axioms orient
#print axioms geometry_only
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
