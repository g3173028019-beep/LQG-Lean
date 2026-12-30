import LQG.Continuum.HanEffectiveCompactWeight
/-! Exact residual local SU(2) symmetry of Han Eqs.(19)–(21), after
integrating every noncompact boost. A pinned zero stays pinned; every
physical link uses the rotations at its true endpoints. No weak-field
assumption, truncation of the principal series, or freedom to absorb a
curvature into an individual link is used. -/
noncomputable section
open Matrix Finset MeasureTheory
namespace LQG.Continuum.HanPolar
open CubeStar PolarHaar LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Edge
variable {V:Type*}[Fintype V][AddCommGroup V]
def constantHalf (w:V→SU2):HRot V:=fun v _=>w v
def leftFrames (w:V→SU2)(X:Fld V):Fld V:=fun v h=>embed (w v)*X v h
def turned (w:V→SU2)(Y:BField V):BField V:=fun v h=>((Y v h).1,w v*(Y v h).2)
def gaugeU (δ:Axis→V)(w:V→SU2)(U:Links V):Links V:=rotateLinks δ (constantHalf w) U
theorem left_relation (δ:Axis→V)(w:V→SU2)(v:V)(d:Plane)(k:Fin 4)(X:Fld V):
 rel δ v d k (leftFrames w X)=rel δ v d k X:=by simp [rel,leftFrames,_root_.mul_inv_rev,mul_assoc]
theorem left_model (δ:Axis→V)(w:V→SU2)(A:ℕ)(l g:ℝ)(X:Fld V)(U:Links V):
 microModel δ A l g (leftFrames w X) U=microModel δ A l g X U:=by
 unfold microModel microFace spinFactor;simp_rw [left_relation]
theorem gauge_cancel (δ:Axis→V)(w:V→SU2)(U:Links V):rotateLinks δ (constantHalf w⁻¹) (gaugeU δ w U)=U:=by
  funext e;simp [gaugeU,rotateLinks,constantHalf,mul_assoc]
theorem turned_frames (w:V→SU2)(Y:BField V):fieldOf (turned w Y)=retag (leftFrames w (fieldOf Y)) (constantHalf w⁻¹):=by
  funext v h;induction h using Fin.cases with
  | zero=>simp [fieldOf,pin,retag,leftFrames,constantHalf]
  | succ i=>simp [fieldOf,pin,retag,leftFrames,constantHalf,turned,frames,pos,boost,_root_.mul_inv_rev,map_mul,mul_assoc]
theorem integrand_gauge (δ:Axis→V)(w:V→SU2)(A:ℕ)(l g:ℝ)(Y:BField V)(U:Links V):
 model δ A l g (turned w Y,gaugeU δ w U)=model δ A l g (Y,U):=by
  simp only [←original_global,turned_frames,model_retag,gauge_cancel,left_model]
theorem turn_law (w:V→SU2):MeasurePreserving (turned w) (siteBoosts V) (siteBoosts V):=by
  have one (v:V):MeasurePreserving (fun p:AxisData=>(p.1,w v*p.2)) halfLaw halfLaw:=
    (MeasurePreserving.id LQG.SpinFoam.Magnetic.radialHaar).prod (measurePreserving_mul_left H (w v))
  have seven(v:V):MeasurePreserving (fun Y:BConfig=>fun i:Fin 7=>((Y i).1,w v*(Y i).2)) positiveLaw positiveLaw:=
    measurePreserving_pi (fun _:Fin 7=>halfLaw) (fun _:Fin 7=>halfLaw) (fun _=>one v)
  exact measurePreserving_pi (fun _:V=>positiveLaw) (fun _:V=>positiveLaw) seven
theorem effective_gauge (δ:Axis→V)(w:V→SU2)(A:ℕ)(l g:ℝ)(U:Links V):
 effectiveWeight δ A l g (gaugeU δ w U)=effectiveWeight δ A l g U:=by
  let F(Y:BField V):=model δ A l g (Y,gaugeU δ w U)
  have M:Measurable F:=(model_meas δ A l g).comp (measurable_id.prodMk measurable_const)
  have P:=turn_law w
  have K:(∫Y,F Y ∂siteBoosts V)=∫Y,F (turned w Y) ∂siteBoosts V:=by
    have J:=integral_map P.measurable.aemeasurable (M.aestronglyMeasurable (μ:=Measure.map (turned w) (siteBoosts V)))
    rw [P.map_eq] at J;exact J
  exact K.trans (integral_congr_ae (Filter.Eventually.of_forall (fun Y=>integrand_gauge δ w A l g Y U)))
#print axioms integrand_gauge
#print axioms turn_law
#print axioms effective_gauge
end LQG.Continuum.HanPolar
