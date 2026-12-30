import LQG.SpinFoam.MelonReducedAmplitude
/-! Original reduced spin transport is contractive at *every* one of
the remaining eight Lorentz group and twenty projective coordinates.
Its integrable majorant is independent of boosts, directions, and all
six unbounded labels and equals the product of the two scalar K5 masses. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
lemma endpoint_meas(e:Face)(s:Bool):Measurable (fun x:Point=>endpoint x e s):=by
  let i:Tet:=if s then e.1.2 else e.1.1
  have g(a b:Fin 2):Measurable (fun x:Point=>(fixLast x.1 i).val a b):=(fix_entry i a b).comp measurable_fst
  have u:Measurable (fun x:Point=>x.2 e):=(measurable_pi_apply e).comp measurable_snd
  change Measurable (fun x:Point=>transport (fixLast x.1 i) (chart (x.2 e)));unfold transport chart;dsimp only;fun_prop (disch:=assumption)
lemma ray_meas(e:Face)(s:Bool):Measurable (fun x:Point=>nodeRay x e s):=by
  have unit:Measurable unitRay:=by unfold unitRay sizeSq scale;fun_prop
  have rev:Measurable reverseRay:=by unfold reverseRay;fun_prop
  cases s;exact unit.comp (endpoint_meas e false);exact rev.comp (unit.comp (endpoint_meas e true))
lemma boost_meas(γ:ℝ)(e:Face):Measurable (fun x:Point=>boost γ x e):=by
  have S:Measurable sizeSq:=by unfold sizeSq;fun_prop
  have a:=S.comp (endpoint_meas e true);have b:=S.comp (endpoint_meas e false)
  unfold boost;fun_prop (disch:=assumption)
attribute [local irreducible] nodeRay boost mass
lemma herm_meas:Measurable (fun p:Spinor×Spinor=>herm p.1 p.2):=by unfold herm;fun_prop
set_option maxHeartbeats 450000 in
lemma overlap_meas(e:Face)(s:Bool):Measurable (fun x:XY=>physicalOverlap x e s):=by
  have h1:Measurable (fun x:XY=>nodeRay x.1 e s):=(ray_meas e s).comp measurable_fst
  have h2:Measurable (fun x:XY=>nodeRay x.2 e s):=(ray_meas e s).comp measurable_snd
  unfold physicalOverlap
  exact herm_meas.comp (h2.prodMk h1)
lemma relative_meas(γ:ℝ)(e:Face):Measurable (fun x:XY=>relativeBoost γ x e):=
  (continuous_conj.measurable.comp ((boost_meas γ e).comp measurable_fst)).mul ((boost_meas γ e).comp measurable_snd)
lemma returned_meas(γ:ℝ)(e:Internal):Measurable (fun x:XY=>returnPhase γ x e):=
  (relative_meas γ e).mul ((overlap_meas e false).mul (overlap_meas e true))
lemma external_meas(γ:ℝ)(A B:Boundary)(e:External):Measurable (fun x:XY=>openReturn γ A B x e):=by
  have h1:Measurable (fun x:XY=>nodeRay x.1 e true):=(ray_meas e true).comp measurable_fst
  have h2:Measurable (fun x:XY=>nodeRay x.2 e true):=(ray_meas e true).comp measurable_snd
  exact ((relative_meas γ e).mul ((continuous_conj.measurable.comp (herm_meas.comp (h1.prodMk measurable_const))).mul (herm_meas.comp (h2.prodMk measurable_const)))).mul (overlap_meas e false)
lemma external_bound(γ:ℝ)(A B:Boundary)(x:XY)(e:External):‖openReturn γ A B x e‖≤1:=by
  simp only [openReturn,relativeBoost,openSink,norm_mul,norm_conj,boost_unit,one_mul]
  have a:=Magnetic.overlap_le_one (node_unit x.1 e true) (A.sink_norm e)
  have b:=Magnetic.overlap_le_one (node_unit x.2 e true) (B.sink_norm e)
  exact mul_le_one₀ (mul_le_one₀ a (norm_nonneg _) b) (norm_nonneg _) (Magnetic.overlap_le_one (node_unit x.2 e false) (node_unit x.1 e false))
attribute [local irreducible] openReturn relativeBoost physicalOverlap
def pairVolume(x:XY):ℝ:=mass x.1*mass x.2
lemma volume_pos(x:XY):0 < pairVolume x:=by unfold pairVolume;exact mul_pos (mass_positive x.1) (mass_positive x.2)
lemma volume_L1:Integrable pairVolume V:=mass_L1.mul_prod mass_L1
lemma reduced_bound(γ:ℝ)(b:External→ℕ)(A B:Boundary)(x:XY):‖reducedBase γ b A B x‖≤ pairVolume x:=contracted_product (openReturn γ A B x) b (pairVolume x) (volume_pos x).le (external_bound γ A B x)
lemma reduced_meas(γ:ℝ)(b:External→ℕ)(A B:Boundary):Measurable (reducedBase γ b A B):=by
  unfold reducedBase;exact (Complex.measurable_ofReal.comp ((mass_meas.comp measurable_fst).mul (mass_meas.comp measurable_snd))).mul (Finset.measurable_prod _ (fun i _=>(external_meas γ A B i).pow_const _))
#print axioms reduced_bound
end
end LQG.SpinFoam.Melon
