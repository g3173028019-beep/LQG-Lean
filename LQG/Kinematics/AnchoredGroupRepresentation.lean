import LQG.Kinematics.AnchoredGroupTransport
import LQG.Kinematics.AnchoredSeamEmbedding
import LQG.Kinematics.SeamGaussRepresentation
/-! Honest unitary representation on the full nonseparable AL and
Gauss spaces of the ambient anchored-arc C¹ group; identity is on AL
classes, not assumed on every arbitrary off-projective assignment. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
open PL MeasureTheory
set_option backward.isDefEq.respectTransparency false
def U (F:G):Hilbert→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (law F)
def onPins (F:G):Pin.Wave→ₗᵢ[ℂ]Pin.Wave:=Lp.compMeasurePreservingₗᵢ ℂ _ (seed_law F)
theorem natural (F:G) (u:Hilbert):Pin.view (U F u)=onPins F (Pin.view u):=by
  apply Lp.ext;let p:=Pin.conn_law;let q:=seed_law F;let r:=law F
  have a:=Lp.coeFn_compMeasurePreserving (U F u) p
  have b:=p.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u r)
  have c:=Lp.coeFn_compMeasurePreserving (Pin.view u) q
  have d:=q.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u p)
  filter_upwards [a,b,c,d] with w h i j k
  exact h.trans (i.trans ((congrArg u (on_connection F w)).trans (k.symm.trans j.symm)))
theorem eq_pull {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ:Measure X} {ν:Measure Y} {f g:X→Y}
    (p:MeasurePreserving f μ ν) (q:MeasurePreserving g μ ν) (v:Lp ℂ 2 ν) (h:f=g):Lp.compMeasurePreserving _ p v=Lp.compMeasurePreserving _ q v:=by subst g;rfl
theorem U_one (u:Hilbert):U 1 u=u:=by
  apply Pin.view.injective;rw [natural];apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (Pin.view u) (seed_law 1)] with w h
  exact h.trans (congrArg (Pin.view u) (funext (fun i=>congrArg w (dest_one i))))
theorem U_mul (F K:G) (u:Hilbert):U F (U K u)=U (F*K) u:=by
  apply Pin.view.injective;rw [natural,natural,natural]
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ _)=Lp.compMeasurePreserving _ _ _
  rw [←Lp.compMeasurePreserving_comp_apply];apply eq_pull;funext z i;exact congrArg z (dest_mul F K i)
def unit (F:G):Hilbert≃ₗᵢ[ℂ]Hilbert:=LinearIsometryEquiv.ofSurjective (U F) (fun u=>⟨U F⁻¹ u,by rw [U_mul,mul_inv_cancel,U_one]⟩)
theorem covariant (F:G) (g:Point→SU2) (u:Hilbert):gaugeOp g (U F u)=U F (gaugeOp (g ∘ F.val) u):=by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ _)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ _)
  simp only [←Lp.compMeasurePreserving_comp_apply];apply eq_pull;exact funext (covariance F g)
theorem keeps (F:G) {u:Hilbert} (h:u∈SpinChart.fixed):U F u∈SpinChart.fixed:=fun g=>by rw [covariant,h _]
def gaussOp (F:G):SpinChart.fixed→ₗᵢ[ℂ]SpinChart.fixed where
  toFun u:=⟨U F u.val,keeps F u.property⟩
  map_add' u v:=Subtype.ext (map_add (U F) ..)
  map_smul' z u:=Subtype.ext (map_smul (U F) ..)
  norm_map' u:=(U F).norm_map _
def gauss (F:G):SpinChart.fixed≃ₗᵢ[ℂ]SpinChart.fixed:=LinearIsometryEquiv.ofSurjective (gaussOp F)
  (fun u=>⟨gaussOp F⁻¹ u,Subtype.ext (by change U F (U F⁻¹ u.val)=u.val;rw [U_mul,mul_inv_cancel,U_one])⟩)
theorem seam_agrees (a:ℝ) (u:Hilbert):U (seam a) u=Seam.U a u:=by
  apply Pin.view.injective;rw [natural,Seam.pin_action];apply eq_pull;funext z i;exact congrArg z (seam_perm a i)
#print axioms U_mul
#print axioms gauss
#print axioms seam_agrees
end LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
