import LQG.Kinematics.SpatialGermGroup
import LQG.Kinematics.AtlasSymmetryRepresentation
/-! Every genuine C¹ whole-carrier symmetry, even when it moves the
chosen arc anchors, has the unique normalized germ lift. A translated
base converts coordinates by an actual relative holonomy, not by a
bare permutation of the anchored labels. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def whole (F:Symmetry.G) (z:Pin.Seed) (i:Pin.Flag):SU2:=rel z (Symmetry.dest F i.1) (Symmetry.param F i.1 0) (Symmetry.param F i.1 i.2.val)
theorem whole_at (F:Symmetry.G) (z:Pin.Seed) (c:Track) (t:ℝ):Pin.atParam (whole F z) c t=rel z (Symmetry.dest F c) (Symmetry.param F c 0) (Symmetry.param F c t):=by
  by_cases h:t=0
  · subst t;rw [Pin.at_zero];simp [rel]
  · change Pin.atParam (whole F z) c (⟨t,h⟩:Pin.Nonzero).val=_;rw [Pin.at_ne];rfl
theorem whole_rel (F:Symmetry.G) (z:Pin.Seed) (c:Track) (s t:ℝ):
    rel (whole F z) c s t=rel z (Symmetry.dest F c) (Symmetry.param F c s) (Symmetry.param F c t):=by
  unfold rel;rw [whole_at,whole_at];unfold rel;group
theorem whole_conn (F:Symmetry.G) (z:Pin.Seed):Pin.conn (whole F z)=Symmetry.pull F (Pin.conn z):=by
  funext e;change rel (whole F z) (track e) (initial e) (terminal e)=Pin.conn z (realize _ _ _)
  rw [whole_rel,Pin.segment];rfl
theorem whole_coord (F:Symmetry.G) (z:Pin.Seed):Pin.record (Symmetry.pull F (Pin.conn z))=whole F z:=by rw [←whole_conn,Pin.retrieve]
theorem whole_law (F:Symmetry.G):MeasurePreserving (whole F) Pin.NZLaw Pin.NZLaw:=by
  have P:=Pin.record_law.comp ((Symmetry.law F).comp Pin.conn_law)
  exact (show (Pin.record ∘ (Symmetry.pull F ∘ Pin.conn))=whole F from funext (whole_coord F)) ▸ P
theorem whole_one (z:Pin.Seed):whole 1 z=z:=by
  funext i;have a:=congrArg Prod.snd (Symmetry.incident_one (i.1,0));have b:=congrArg Prod.snd (Symmetry.incident_one (i.1,i.2.val))
  change Symmetry.param 1 i.1 0=0 at a;change Symmetry.param 1 i.1 i.2.val=i.2.val at b
  change rel z _ _ _=_;rw [a,b,Symmetry.dest_one,rel,Pin.at_zero,Pin.at_ne,inv_one,one_mul]
theorem whole_mul (F K:Symmetry.G) (z:Pin.Seed):whole K (whole F z)=whole (F*K) z:=by
  funext i;change rel (whole F z) _ _ _=rel z _ _ _;rw [whole_rel]
  have a:=congrArg Prod.snd (Symmetry.incident_mul F K (i.1,0));have b:=congrArg Prod.snd (Symmetry.incident_mul F K (i.1,i.2.val))
  rw [Symmetry.dest_mul];exact congrArg₂ (rel z (Symmetry.dest (F*K) i.1)) a b
def wholePerm (F:Symmetry.G):Equiv.Perm Pin.Seed where
  toFun:=whole F
  invFun:=whole F⁻¹
  left_inv z:=by rw [whole_mul,mul_inv_cancel,whole_one]
  right_inv z:=by rw [whole_mul,inv_mul_cancel,whole_one]
def wholePair (F:Symmetry.G):Pair:=(F.val,MulOpposite.op (wholePerm F))
theorem whole_gauge (F:Symmetry.G) (g:Point→SU2) (z:Pin.Seed):whole F (ArcDiff.localGauge g z)=ArcDiff.localGauge (g ∘ F.val) (whole F z):=by
  rw [←whole_coord,ArcDiff.gauge_conn,Symmetry.gauge_cov,ArcDiff.gauge_record,whole_coord]
def flip:Side→Side | .left=>.right | .right=>.left
theorem direction_mono {f:ℝ→ℝ} (hc:Continuous f) (mon:Monotone f) (r:ℝ) (s:Side):Tendsto f (germ s r) (germ s (f r)):=by
  apply tendsto_nhdsWithin_iff.mpr;refine ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  cases s with
  | left=>exact Filter.mem_of_superset self_mem_nhdsWithin (fun _ h=>mon h)
  | right=>exact Filter.mem_of_superset self_mem_nhdsWithin (fun _ h=>mon h)
theorem direction_anti {f:ℝ→ℝ} (hc:Continuous f) (mon:Antitone f) (r:ℝ) (s:Side):Tendsto f (germ s r) (germ (flip s) (f r)):=by
  apply tendsto_nhdsWithin_iff.mpr;refine ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  cases s with
  | left=>exact Filter.mem_of_superset self_mem_nhdsWithin (fun _ h=>mon h)
  | right=>exact Filter.mem_of_superset self_mem_nhdsWithin (fun _ h=>mon h)
theorem whole_good (F:Symmetry.G) (smooth:ContDiff ℝ 1 F.val):Good (wholePair F):=by
  refine ⟨smooth,whole_law F,whole_gauge F,?_⟩;intro c r s
  let d:=Symmetry.dest F c
  obtain ⟨t,h⟩:∃t,Tendsto (Symmetry.param F c) (germ s r) (germ t (Symmetry.param F c r)):=by
    rcases Symmetry.oriented F c with p|p
    · exact ⟨s,direction_mono (Symmetry.parameter_cont F c) p.monotone r s⟩
    · exact ⟨flip s,direction_anti (Symmetry.parameter_cont F c) p.antitone r s⟩
  exact ⟨d,t,Symmetry.actual F c r,Eventually.of_forall (Symmetry.actual F c),h,fun z=>Eventually.of_forall (whole_rel F z c r)⟩
theorem whole_in (F:Symmetry.G) (a:ContDiff ℝ 1 F.val) (b:ContDiff ℝ 1 F.val.symm):F.val∈spatial:=
  ⟨⟨wholePair F,whole_good F a,whole_good F⁻¹ b⟩,rfl⟩
#print axioms whole_rel
#print axioms whole_in
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
