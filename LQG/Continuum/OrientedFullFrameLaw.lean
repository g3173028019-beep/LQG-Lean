import LQG.Continuum.IntegratedFrameRephasing
/-! Gauge-fixed noncompact half-frames, with the orientation required for
Phi rather than the contragredient coherent readout. The density is
measurable on every unbounded SL(2,C) factor. -/
noncomputable section
open MeasureTheory Finset Matrix
open scoped ENNReal
namespace LQG.Continuum.HanPolar
open CubeStar BoostRadial PolarHaar LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Magnetic
variable {V:Type*}[Fintype V][AddCommGroup V]
def pinned (x:CubeStar.Field V):Fld V:=fun v=>pin (x v)
def fullModel (δ:Axis→V)(A:ℕ)(l g:ℝ)(x:CubeStar.Field V):ℂ:=microModel δ A l g (pinned x) 1
def unrotated (δ:Axis→V)(v:V)(d:Plane)(k:Fin 4)(x:CubeStar.Field V):Frame:=(cornerFn δ v d k x)⁻¹
def rawList (δ:Axis→V)(v:V)(d:Plane)(x:CubeStar.Field V):List Frame:=(List.ofFn (unrotated δ v d)).map (fun f=>f x)
theorem brot_unit (δ:Axis→V)(v:V)(d:Plane)(k:Fin 4):brot δ v d k (1:Links V)=1:=by
  fin_cases k <;> simp [brot]
theorem half_word (δ:Axis→V)(v:V)(d:Plane)(x:CubeStar.Field V)(n:ℕ)(g:ℝ):
 word (-g) n (rawList δ v d x)=ringWord (spinFactor δ g n v d (pinned x) 1):=by
  have E(k:Fin 4):operator (-g) n (unrotated δ v d k x)=spinFactor δ g n v d (pinned x) 1 k:=by
    rw [spinFactor,brot_unit,D_one,Matrix.mul_one];rfl
  have F:rawList δ v d x=[unrotated δ v d 0 x,unrotated δ v d 1 x,unrotated δ v d 2 x,unrotated δ v d 3 x]:=by
    simp [rawList,List.ofFn_succ]
  rw [F];simp only [word,Matrix.mul_one,E,ringWord]
theorem full_local (δ:Axis→V)(A:ℕ)(l g:ℝ)(v:V)(d:Plane)(x:CubeStar.Field V):
 microFace δ A l g v d (pinned x) 1=faceIntegral A l (-g) (rawList δ v d x):=by
  unfold microFace faceIntegral;apply congrArg (observe A l);funext i;rw [half_word]
theorem full_measurable (δ:Axis→V)(A:ℕ)(l g:ℝ):Measurable (fullModel δ A l g):=by
  unfold fullModel microModel;simp_rw [full_local]
  apply Finset.measurable_prod;intro v _;apply Finset.measurable_prod;intro d _
  apply face_meas A l (-g);intro f hf;obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hf
  exact ((G_meas _).comp (measurable_pi_apply _)).inv
#print axioms half_word
#print axioms full_measurable
end LQG.Continuum.HanPolar
