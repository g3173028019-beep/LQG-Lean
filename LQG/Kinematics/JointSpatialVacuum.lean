import LQG.Kinematics.JointSpatialRepresentation
import LQG.Kinematics.AnalyticDiffVacuum
/-! Both proper spatial subclasses occur in the same representation:
an explicit seam followed by a nonzero translation belongs to neither.
Ordinary joint Gauss/spatial invariant vectors are exactly the AL vacua. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
theorem shift_smooth (b:ℝ):ContDiff ℝ 1 (DiffVacuum.shift b).val:=(spatial_analytic (Symmetry.vertical b)).contDiff
theorem shift_inverse_smooth (b:ℝ):ContDiff ℝ 1 (DiffVacuum.shift b).val.symm:=(spatial_analytic (neg (Symmetry.vertical b))).contDiff
def slide (b:ℝ):spatial:=⟨_,whole_in (DiffVacuum.shift b) (shift_smooth b) (shift_inverse_smooth b)⟩
theorem nonbased (b:ℝ) (nz:b≠0):(DiffVacuum.shift b).val∉ArcDiff.group:=by
  intro h
  let i:Pin.Flag:=(Track.Z 0 0,⟨1,one_ne_zero⟩)
  obtain ⟨⟨c,t⟩,e⟩:=h.1.2 i
  have hs:=e.src;have hd:=e.dst
  rw [Symmetry.translate_z] at hs hd
  cases c with
  | X f=>exact t.property (congrFun hd 0)
  | Y x m v=>exact t.property (congrFun hd 1)
  | Z x y=>exact nz (by simpa [i,Pin.src,point] using (congrFun hs 2).symm)
def mixed (a b:ℝ):spatial:=⟨_,spatial.mul_mem (arc_in (ArcDiff.seam a)) (slide b).property⟩
theorem genuinely_mixed (a b:ℝ) (pa:a≠0) (pb:b≠0):
    (mixed a b).val∉Symmetry.group ∧ (mixed a b).val∉ArcDiff.group:=by
  constructor
  · intro H
    have h:=Symmetry.group.mul_mem H (Symmetry.group.inv_mem (DiffVacuum.shift b).property)
    change (ArcDiff.seam a).val*(DiffVacuum.shift b).val*((DiffVacuum.shift b).val)⁻¹∈Symmetry.group at h
    rw [mul_inv_cancel_right] at h;exact ArcDiff.not_whole a pa h.1
  · intro H
    have h:=ArcDiff.group.mul_mem (ArcDiff.group.inv_mem (ArcDiff.seam a).property) H
    change ((ArcDiff.seam a).val)⁻¹*((ArcDiff.seam a).val*(DiffVacuum.shift b).val)∈ArcDiff.group at h
    rw [inv_mul_cancel_left] at h;exact nonbased b pb h
theorem vacuum_fixed (F:spatial) (c:ℂ):U F (DiffVacuum.vac c)=DiffVacuum.vac c:=by
  apply Lp.ext;let p:=law F
  have x:=Lp.coeFn_compMeasurePreserving (DiffVacuum.vac c) p
  have y:=p.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 Curved.law c)
  filter_upwards [x,y,Lp.coeFn_const 2 Curved.law c] with a hx hy hz;exact hx.trans (hy.trans hz.symm)
theorem invariant_iff (u:Hilbert):(∀F:spatial,U F u=u) ↔ u=DiffVacuum.vac (DiffVacuum.mean u):=by
  constructor
  · intro h;apply (DiffVacuum.continuous_iff u).mp
    have e (t:ℝ):Symmetry.U (DiffVacuum.shift t) u=u:=(whole_agrees _ (shift_smooth t) (shift_inverse_smooth t) u).symm.trans (h (slide t))
    rw [show (fun t=>Symmetry.U (DiffVacuum.shift t) u)=(fun _:ℝ=>u) from funext e];exact continuousAt_const
  · intro h F;exact (congrArg (U F) h).trans ((vacuum_fixed F _).trans h.symm)
theorem invariant_gauss_iff (u:SpinChart.fixed):(∀F:spatial,gauss F u=u) ↔ u.val=DiffVacuum.vac (DiffVacuum.mean u.val):=by
  rw [←invariant_iff];constructor
  · intro h F;exact congrArg Subtype.val (h F)
  · intro h F;exact Subtype.ext (h F)
#print axioms genuinely_mixed
#print axioms invariant_iff
#print axioms invariant_gauss_iff
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
