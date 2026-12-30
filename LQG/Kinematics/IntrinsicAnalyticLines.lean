import LQG.Kinematics.AnalyticAtlasRigidity
/-! Orientation-free global analytic carriers in spatial ℝ³. A carrier is
a set, not a preferred parameter: it admits an analytic embedding of the
line with an ambient analytic left inverse. This includes every old track
and is closed under *all* global real-analytic diffeomorphisms, including
those excluded by the old x-oriented mixed chart. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines
open PL Set Curved.Atlas
set_option backward.isDefEq.respectTransparency false
structure Chart where
  path:ℝ→Point
  clock:Point→ℝ
  analytic_path:AnalyticOnNhd ℝ path univ
  analytic_clock:AnalyticOnNhd ℝ clock univ
  read:∀t,clock (path t)=t
abbrev Carrier:={S:Set Point // ∃j:Chart,S=range j.path}
def chart (c:Carrier):Chart:=c.property.choose
theorem carrier_range (c:Carrier):c.val=range (chart c).path:=c.property.choose_spec
def Chart.line (j:Chart):Carrier:=⟨range j.path,j,rfl⟩
theorem path_in (c:Carrier) (t:ℝ):(chart c).path t∈c.val:=by rw [carrier_range];exact mem_range_self _
theorem eval (c:Carrier) {x:Point} (hx:x∈c.val):(chart c).path ((chart c).clock x)=x:=by
  rw [carrier_range] at hx;obtain ⟨t,rfl⟩:=hx;rw [(chart c).read]
theorem closed (c:Carrier):IsClosed c.val:=by
  have eq:c.val={x|(chart c).path ((chart c).clock x)=x}:=by
    ext x;exact ⟨eval c,fun e=>e ▸ path_in c _⟩
  rw [eq]
  exact isClosed_eq ((continuousOn_univ.mp (chart c).analytic_path.continuousOn).comp (continuousOn_univ.mp (chart c).analytic_clock.continuousOn)) continuous_id
def diffeos:Subgroup (Point≃ₜPoint) where
  carrier:={F|AnalyticOnNhd ℝ F univ ∧ AnalyticOnNhd ℝ F.symm univ}
  one_mem':=⟨analyticOnNhd_id,analyticOnNhd_id⟩
  mul_mem' {F H} a b:=⟨a.1.comp b.1 (mapsTo_univ _ _),b.2.comp a.2 (mapsTo_univ _ _)⟩
  inv_mem' {F} a:=⟨a.2,a.1⟩
abbrev Diff:=↥diffeos
def Chart.image (F:Diff) (j:Chart):Chart where
  path:=F.val ∘ j.path
  clock:=j.clock ∘ F.val.symm
  analytic_path:=F.property.1.comp j.analytic_path (mapsTo_univ _ _)
  analytic_clock:=j.analytic_clock.comp F.property.2 (mapsTo_univ _ _)
  read t:=by change j.clock (F.val.symm (F.val (j.path t)))=t;rw [F.val.symm_apply_apply,j.read]
def image (F:Diff) (c:Carrier):Carrier:=⟨F.val '' c.val,(chart c).image F,by rw [carrier_range];change F.val '' range _=range (F.val ∘ (chart c).path);exact (range_comp ..).symm⟩
theorem image_one (c:Carrier):image 1 c=c:=by apply Subtype.ext;exact Set.image_id _
theorem image_mul (F K:Diff) (c:Carrier):image F (image K c)=image (F*K) c:=by apply Subtype.ext;exact image_image ..
theorem point_image (F:Diff) {c:Carrier} {x:Point} (hx:x∈c.val):F.val x∈(image F c).val:=mem_image_of_mem _ hx
def oldChart (c:Track):Chart where
  path:=point c
  clock:=coord c
  analytic_path:=Cut.Image.track_analytic c
  analytic_clock:=by
    intro p _;have ev (j:Fin 3):AnalyticAt ℝ (fun q:Point=>q j) p:=((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) j).toContinuousLinearMap).analyticAt p
    cases c with | X k=>exact ev 0 | Y x a b=>exact ev 1 | Z x y=>exact ev 2
  read:=coord_point c
def old (c:Track):Carrier:=(oldChart c).line
theorem old_inj:Function.Injective old:=fun _ _ h=>support_injective (congrArg Subtype.val h)
#print axioms closed
#print axioms image_mul
#print axioms old_inj
end LQG.Kinematics.Graph.AnalyticLines
