import LQG.Kinematics.JointSpatialRepresentation
/-! A nontrivial half-germ of the spatial image cannot pick two
different target carriers. The image *itself* need not be analytic;
continuity, injectivity and the analytic target-carrier charts suffice. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def On (F:Point→Point) (c d:Track) (r:ℝ):Prop:=point d (par F c d r)=F (point c r)
theorem par_cont (F:Point≃ₜPoint) (c d:Track):Continuous (par F c d):=(Symmetry.coord_cont d).comp (F.continuous.comp (Symmetry.point_cont c))
theorem shared_germ (F:Point≃ₜPoint) {c d k:Track} {t:ℝ} {s:Side}
    (hd:∀ᶠq in germ s t,On F c d q) (hk:∀ᶠq in germ s t,On F c k q):k=d:=by
  obtain ⟨u,h⟩:=open_piece s t (hd.and hk)
  obtain ⟨ε,pos,inc⟩:=Metric.mem_nhds_iff.mp h
  let v:=u+ε/2
  have uv:u<v:=by dsimp [v];linarith
  have both {r:ℝ} (hr:r∈uIcc u v):On F c d r ∧ On F c k r:=by
    apply inc;change |r-u|<ε;rw [uIcc_of_le uv.le] at hr;rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
    dsimp [v] at hr;linarith [hr.2]
  let p:=par F c d
  have unequal:p u≠p v:=by
    intro eq;apply uv.ne;apply point_inj c;apply F.injective
    exact (both left_mem_uIcc).1.symm.trans ((congrArg (point d) eq).trans (both right_mem_uIcc).1)
  have window {x:ℝ} (hx:x∈uIcc (p u) (p v)):point k (coord k (point d x))=point d x:=by
    obtain ⟨r,hr,e⟩:=intermediate_value_uIcc (par_cont F c d).continuousOn hx
    have dEq:point d x=F (point c r):=e ▸ (both hr).1
    rw [dEq];exact (both hr).2
  rcases lt_or_gt_of_ne unequal with less|more
  · apply carrier_unique .right (p u)
    filter_upwards [show Ici (p u)∈germ .right (p u) from self_mem_nhdsWithin,
      show Iio (p v)∈germ .right (p u) from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds less)] with q lo hi
    exact window (mem_uIcc_of_le lo hi.le)
  · apply carrier_unique .left (p u)
    filter_upwards [show Iic (p u)∈germ .left (p u) from self_mem_nhdsWithin,
      show Ioi (p v)∈germ .left (p u) from mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds more)] with q hi lo
    exact window (mem_uIcc_of_ge lo.le hi)
#print axioms shared_germ
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
