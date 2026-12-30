import LQG.Kinematics.AnchoredCellsToGerms
import LQG.Kinematics.WholeCarrierGermLift
/-! The entire anchored-arc C¹ group embeds in the same faithful
moving-seam spatial symmetry group as every C¹ whole-carrier symmetry.
The actual arc parametrization is proved one-sided monotone from
continuous injectivity on a compact interval; it is not postulated. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
private theorem window (r:ℝ) (s:Side):∃w:Pin.Nonzero,r∈uIcc 0 w.val ∧ uIcc 0 w.val∈germ s r:=by
  rcases lt_trichotomy r 0 with neg|eq|pos
  · refine ⟨⟨r-1,by linarith⟩,?_⟩;change r∈uIcc 0 (r-1) ∧ uIcc 0 (r-1)∈germ s r
    rw [uIcc_of_ge (by linarith : r-1≤0)]
    exact ⟨⟨by linarith,neg.le⟩,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) neg)⟩
  · subst r;cases s with
    | left=>
      refine ⟨⟨-1,by norm_num⟩,left_mem_uIcc,?_⟩;change uIcc (0:ℝ) (-1)∈𝓝[Iic 0] 0;rw [uIcc_of_ge (by norm_num : (-1:ℝ)≤0)]
      filter_upwards [show Ioi (-1:ℝ)∈𝓝[Iic (0:ℝ)] 0 from mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num)),self_mem_nhdsWithin] with q lo hi;exact ⟨lo.le,hi⟩
    | right=>
      refine ⟨⟨1,one_ne_zero⟩,left_mem_uIcc,?_⟩;change uIcc (0:ℝ) 1∈𝓝[Ici 0] 0;rw [uIcc_of_le zero_le_one]
      filter_upwards [show Iio (1:ℝ)∈𝓝[Ici (0:ℝ)] 0 from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)),self_mem_nhdsWithin] with q hi lo;exact ⟨lo,hi.le⟩
  · refine ⟨⟨r+1,by linarith⟩,?_⟩;change r∈uIcc 0 (r+1) ∧ uIcc 0 (r+1)∈germ s r
    rw [uIcc_of_le (by linarith : 0≤r+1)]
    exact ⟨⟨pos.le,by linarith⟩,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds pos (by linarith))⟩
private theorem directed {f:ℝ→ℝ} {J:Set ℝ} {r:ℝ} (s:Side) (hc:Continuous f) (atJ:r∈J) (near:J∈germ s r)
    (order:StrictMonoOn f J ∨ StrictAntiOn f J):∃t,Tendsto f (germ s r) (germ t (f r)):=by
  have limit:Tendsto f (germ s r) (𝓝 (f r)):=hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rcases order with inc|dec
  · refine ⟨s,tendsto_nhdsWithin_iff.mpr ⟨limit,?_⟩⟩;cases s with
    | left=>filter_upwards [near,show Iic r∈germ .left r from self_mem_nhdsWithin] with q h z;exact inc.monotoneOn h atJ z
    | right=>filter_upwards [near,show Ici r∈germ .right r from self_mem_nhdsWithin] with q h z;exact inc.monotoneOn atJ h z
  · refine ⟨flip s,tendsto_nhdsWithin_iff.mpr ⟨limit,?_⟩⟩;cases s with
    | left=>filter_upwards [near,show Iic r∈germ .left r from self_mem_nhdsWithin] with q h z;exact dec.antitoneOn h atJ z
    | right=>filter_upwards [near,show Ici r∈germ .right r from self_mem_nhdsWithin] with q h z;exact dec.antitoneOn atJ h z
def arcPerm (F:ArcDiff.G):Equiv.Perm Pin.Seed where
  toFun:=ArcDiff.reindex F
  invFun:=ArcDiff.reindex F⁻¹
  left_inv z:=by funext i;change z (ArcDiff.dest F (ArcDiff.dest F⁻¹ i))=z i;rw [ArcDiff.dest_mul,mul_inv_cancel,ArcDiff.dest_one]
  right_inv z:=by funext i;change z (ArcDiff.dest F⁻¹ (ArcDiff.dest F i))=z i;rw [ArcDiff.dest_mul,inv_mul_cancel,ArcDiff.dest_one]
def arcPair (F:ArcDiff.G):Pair:=(F.val,MulOpposite.op (arcPerm F))
theorem arc_good (F:ArcDiff.G):Good (arcPair F):=by
  refine ⟨F.property.1.1,ArcDiff.seed_law F,ArcDiff.reindex_gauge F,?_⟩;intro c r s
  obtain ⟨w,atJ,hw⟩:=window r s;let d:=imageCarrier F c w
  let p:=par F.val c d
  have cont:Continuous p:=(Symmetry.coord_cont d).comp (F.val.continuous.comp (Symmetry.point_cont c))
  have inj:Set.InjOn p (uIcc 0 w.val):=by
    intro x hx y hy e;apply point_inj c;apply F.val.injective;exact (cell_point F c w hx).symm.trans ((congrArg (point d) e).trans (cell_point F c w hy))
  have order:StrictMonoOn p (uIcc 0 w.val) ∨ StrictAntiOn p (uIcc 0 w.val):=cont.continuousOn.strictMonoOn_of_injOn_Icc' (inf_le_sup) inj
  obtain ⟨t,u⟩:=directed s cont atJ hw order
  refine ⟨d,t,cell_point F c w atJ,?_,u,?_⟩
  · filter_upwards [hw] with q h;exact cell_point F c w h
  · intro z;filter_upwards [hw] with q h
    change rel (ArcDiff.reindex F z) c r q=rel z d (p r) (p q)
    unfold rel;rw [cell_frame F z c w atJ,cell_frame F z c w h]
theorem arc_in (F:ArcDiff.G):F.val∈spatial:=⟨⟨arcPair F,arc_good F,arc_good F⁻¹⟩,rfl⟩
theorem join_in (F:Symmetry.G) (a:ContDiff ℝ 1 F.val) (b:ContDiff ℝ 1 F.val.symm) (K:ArcDiff.G):
    F.val*K.val*F.val.symm∈spatial:=by
  exact spatial.mul_mem (spatial.mul_mem (whole_in F a b) (arc_in K)) (spatial.inv_mem (whole_in F a b))
#print axioms arc_good
#print axioms join_in
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
