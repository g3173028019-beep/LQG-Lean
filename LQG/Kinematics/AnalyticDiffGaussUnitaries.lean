import LQG.Kinematics.DiffeomorphismCovariantAL
/-! Genuine unitary implementation of every global real-analytic spatial
diffeomorphism, intertwining arbitrary local endpoint gauge rotations,
on the enlarged holonomy (not frame) L² space and its Gauss sector. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines
open PL MeasureTheory MeasureTheory.Measure
set_option backward.isDefEq.respectTransparency false
def rotate (g:Point→SU2) (w:Bank) (i:Flag):SU2:=w i*(g i.x)⁻¹
def gauge (g:Point→SU2) (A:Connection) (e:Arc):SU2:=g e.start*A e*(g e.finish)⁻¹
theorem gauges (g:Point→SU2) (w:Bank):gauge g (observe w)=observe (rotate g w):=by funext e;unfold gauge observe rotate;simp only [mul_inv_rev,inv_inv,Arc.src,Arc.dst];group
theorem rotate_law (g:Point→SU2):MeasurePreserving (rotate g) framesLaw framesLaw:=by
  let p (i:Flag):MeasurePreserving (fun x:SU2=>x*(g i.x)⁻¹) H H:=measurePreserving_mul_right H _
  refine ⟨measurable_pi_iff.mpr (fun i=>(p i).measurable.comp (measurable_pi_apply i)),?_⟩
  unfold rotate framesLaw Infinite.edgeLaw;rw [infinitePi_map_pi (fun _:Flag=>H) (fun i=>(p i).measurable)];simp_rw [(p _).map_eq]
theorem gauge_law (g:Point→SU2):MeasurePreserving (gauge g) law law:=by
  have m:Measurable (gauge g):=measurable_pi_iff.mpr (fun e=>(measurable_const.mul (measurable_pi_apply e)).mul measurable_const)
  refine ⟨m,?_⟩;change (framesLaw.map observe).map (gauge g)=law
  rw [Measure.map_map m observe_meas,show gauge g ∘ observe=observe ∘ rotate g from funext (gauges g)]
  exact (observed.comp (rotate_law g)).map_eq
theorem gauge_natural (F:Diff) (g:Point→SU2) (A:Connection):pull F (gauge g A)=gauge (g ∘ F.val) (pull F A):=rfl
abbrev Hilbert:=Lp ℂ 2 law
def U (F:Diff):Hilbert→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (covariant F)
def G (g:Point→SU2):Hilbert→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (gauge_law g)
private theorem pointed {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ:Measure X} {ν:Measure Y} {a b:X→Y} (p:MeasurePreserving a μ ν) (q:MeasurePreserving b μ ν)
    (v:Lp ℂ 2 ν) (e:a=b):Lp.compMeasurePreserving a p v=Lp.compMeasurePreserving b q v:=by subst b;rfl
theorem U_mul (F K:Diff) (u:Hilbert):U F (U K u)=U (F*K) u:=by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)=_
  rw [←Lp.compMeasurePreserving_comp_apply];exact pointed _ _ _ (funext (comp_pull F K))
theorem U_one (u:Hilbert):U 1 u=u:=by
  change Lp.compMeasurePreserving _ _ u=_
  exact (pointed (covariant 1) (MeasurePreserving.id law) u (funext unit_pull)).trans (by simp)
def unitary (F:Diff):Hilbert≃ₗᵢ[ℂ]Hilbert:=
  LinearIsometryEquiv.ofSurjective (U F) (fun v=>⟨U F⁻¹ v,by rw [U_mul,mul_inv_cancel,U_one]⟩)
theorem U_gauge (F:Diff) (g:Point→SU2) (v:Hilbert):G g (U F v)=U F (G (g ∘ F.val) v):=by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
  rw [←Lp.compMeasurePreserving_comp_apply,←Lp.compMeasurePreserving_comp_apply];exact pointed _ _ _ rfl
def gauss:Submodule ℂ Hilbert where
  carrier:={v|∀g,G g v=v}
  zero_mem' _:=map_zero _
  add_mem' {a b} ha hb g:=by rw [map_add,ha g,hb g]
  smul_mem' z a ha g:=by rw [map_smul,ha g]
theorem preserves_gauss (F:Diff) {u:Hilbert} (h:u∈gauss):U F u∈gauss:=by
  intro g;rw [U_gauge,h _]
def Ufixed (F:Diff):gauss→ₗᵢ[ℂ]gauss where
  toFun u:=⟨U F u.val,preserves_gauss F u.property⟩
  map_add' u v:=Subtype.ext (map_add _ _ _)
  map_smul' a u:=Subtype.ext (map_smul _ _ _)
  norm_map' u:=(U F).norm_map _
def gauss_unitary (F:Diff):gauss≃ₗᵢ[ℂ]gauss:=
  LinearIsometryEquiv.ofSurjective (Ufixed F)
    (fun v=>⟨⟨U F⁻¹ v.val,preserves_gauss F⁻¹ v.property⟩,Subtype.ext (by change U F (U F⁻¹ v.val)=v.val;rw [U_mul,mul_inv_cancel,U_one])⟩)
#print axioms U_mul
#print axioms gauss_unitary
end LQG.Kinematics.Graph.AnalyticLines
