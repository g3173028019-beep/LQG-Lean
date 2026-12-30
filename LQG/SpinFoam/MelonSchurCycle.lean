import LQG.SpinFoam.MelonDualPair
import LQG.SpinFoam.SecondEdgeMagnetic
import LQG.SpinFoam.CompactPolarMoment
/-! Integrate the two shared SU₂ coherent ray resolutions of a full
internal face exactly. The closed return is a product of overlaps between
the spinors transported at its two noncompact vertices, times a relative
boost phase; thus the two extra d factors were merely resolutions of
identity and disappear, even at finite spin. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Finset Edge LQG.Kinematics LQG.Kinematics.Graph
open scoped ComplexConjugate
noncomputable section
def endpoint (x:Point)(e:Face)(s:Bool):Spinor:=transport (fixLast x.1 (if s then e.1.2 else e.1.1)) (chart (x.2 e))
def nodeRay (x:Point)(e:Face)(s:Bool):Spinor:=if s then reverseRay (unitRay (endpoint x e true)) else unitRay (endpoint x e false)
lemma node_unit(x:Point)(e:Face)(s:Bool):sizeSq (nodeRay x e s)=1:=by
  cases s;exact unitRay_norm (transport_ne_zero _ (chart_ne _));exact reverse_is_unit (unitRay_norm (transport_ne_zero _ (chart_ne _)))
def boost(γ:ℝ)(x:Point)(e:Face):ℂ:=exp (↑(γ*(1/2)*Real.log (sizeSq (endpoint x e true)/sizeSq (endpoint x e false)))*I)
lemma boost_unit(γ:ℝ)(x:Point)(e:Face):‖boost γ x e‖=1:=norm_exp_ofReal_mul_I _
lemma unit_split(a b ξ η:Spinor):
    angular a b ξ η=herm (unitRay a) ξ*herm (reverseRay (unitRay b)) η:=by
  rw [←Edge.twist_sink,angular,unitRay,unitRay,herm_scale_left,herm_scale_right,conj_ofReal,Real.sqrt_mul (sizeSq_nonneg _)]
  push_cast;rw [div_eq_mul_inv,mul_inv];ring
lemma spinor_wedge(γ:ℝ)(D:Boundary)(u:Rays)(x:Point)(e:Face):
    phase γ D u x e=boost γ x e*(herm (nodeRay x e false) (front u e)*herm (nodeRay x e true) (back D u e)):=by
  change exp _*_ ^1=exp _*_;rw [pow_one,unit_split];rfl
abbrev XY:=Point×Point
def relativeBoost(γ:ℝ)(x:XY)(e:Face):ℂ:=conj (boost γ x.1 e)*boost γ x.2 e
def coherentFlag(x:XY)(e:Face)(s:Bool)(g:SU2):ℂ:=herm (nodeRay x.2 e s) (ray g)*herm (ray g) (nodeRay x.1 e s)
def physicalOverlap(x:XY)(e:Face)(s:Bool):ℂ:=herm (nodeRay x.2 e s) (nodeRay x.1 e s)
def returnPhase(γ:ℝ)(x:XY)(e:Internal):ℂ:=relativeBoost γ x e*(physicalOverlap x e false*physicalOverlap x e true)
lemma dim_resolution(x:XY)(e:Face)(s:Bool)(n:ℕ):
    (dim n:ℂ)*(∫g:SU2,coherentFlag x e s g^n ∂H)=physicalOverlap x e s^n:=by
  simp only [coherentFlag,mul_pow,dim,ofReal_add,ofReal_one,ofReal_natCast]
  exact reproduces_spinors n (node_unit x.2 e s) (node_unit x.1 e s)
lemma cycle_shared(γ:ℝ)(A B:Boundary)(u:Rays)(x:XY)(e:Internal):
    cycle γ A B (u,x) e=relativeBoost γ x e*(coherentFlag x e false (u (.inl (e,false)))*coherentFlag x e true (u (.inl (e,true)))):=by
  simp only [cycle,spinor_wedge,front,back,dif_pos e.2,map_mul,relativeBoost,coherentFlag]
  simp only [←herm_swap (ray _) (nodeRay _ _ _)]
  ring
lemma closed_loop(γ:ℝ)(x:XY)(e:Internal)(n:ℕ):
    (dim n:ℂ)^2*(∫uv:SU2×SU2,(relativeBoost γ x e*(coherentFlag x e false uv.1*coherentFlag x e true uv.2))^n ∂H.prod H)=returnPhase γ x e^n:=by
  simp only [mul_pow,integral_const_mul,returnPhase]
  rw [integral_prod_mul (fun g:SU2=>coherentFlag x e false g ^n) (fun g:SU2=>coherentFlag x e true g ^n)]
  rw [←dim_resolution x e false n,←dim_resolution x e true n];ring
lemma return_contraction(γ:ℝ)(x:XY)(e:Internal):‖returnPhase γ x e‖≤1:=by
  simp only [returnPhase,relativeBoost,norm_mul,norm_conj,boost_unit,one_mul]
  exact mul_le_one₀ (Magnetic.overlap_le_one (node_unit ..) (node_unit ..)) (norm_nonneg _) (Magnetic.overlap_le_one (node_unit ..) (node_unit ..))
#print axioms closed_loop
end
end LQG.SpinFoam.Melon
