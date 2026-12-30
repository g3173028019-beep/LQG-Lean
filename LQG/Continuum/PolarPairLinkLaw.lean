import LQG.Continuum.IntegratedFrameRephasing
/-! All physical link rotations have exactly the independent product Haar
law, even on a periodic lattice, when formed from seven independent compact
half-frame rotations at each pinned site. Proof: every independent right
translation of the links is realized at the incoming half-frames; compact
double averaging then identifies the joint distribution. -/
noncomputable section
open MeasureTheory Matrix Finset
open scoped ENNReal
namespace LQG.Continuum.HanPolar
open CubeStar PolarHaar LQG.Kinematics.Graph
variable {V:Type*}[AddCommGroup V]
abbrev RSite:=Fin 7→SU2
abbrev RField (V:Type*):=V→RSite
def pad (W:RField V):HRot V:=fun v=>Fin.cases 1 (W v)
def effective (δ:Axis→V)(W:RField V):Links V:=rotateLinks δ (pad W) 1
def incomingShift (δ:Axis→V)(L:Links V):RField V:=fun v=>
 ![(L (v-δ 0,0))⁻¹,1,(L (v-δ 1,1))⁻¹,1,(L (v-δ 2,2))⁻¹,1,(L (v-δ 3,3))⁻¹]
theorem effective_shift (δ:Axis→V)(W:RField V)(L:Links V):
 effective δ (incomingShift δ L*W)=effective δ W*L:=by
  have incoming (v:V)(i:Axis):pad (incomingShift δ L*W) v (half i true)=(L (v-δ i,i))⁻¹*pad W v (half i true):=by fin_cases i <;> rfl
  have outgoing (v:V)(i:Axis):pad (incomingShift δ L*W) v (half i false)=pad W v (half i false):=by
    fin_cases i <;> first|rfl|exact one_mul _
  funext e;obtain ⟨v,i⟩:=e
  simp only [effective,rotateLinks,Pi.one_apply,Pi.mul_apply,mul_one,incoming,outgoing,add_sub_cancel_right,_root_.mul_inv_rev,inv_inv,mul_assoc]
theorem pad_meas (v:V)(h:Half):Measurable (fun W:RField V=>pad W v h):=by
  refine Fin.cases ?_ (fun j=>?_) h
  · exact measurable_const
  · exact (measurable_pi_apply j).comp (measurable_pi_apply v)
theorem effective_meas (δ:Axis→V):Measurable (effective δ):=by
  apply Measurable.of_eval;intro e
  change Measurable (fun W:RField V=>pad W e.1 (half e.2 false)*1*(pad W (e.1+δ e.2) (half e.2 true))⁻¹)
  simp only [mul_one]
  exact (pad_meas e.1 (half e.2 false)).mul (pad_meas (e.1+δ e.2) (half e.2 true)).inv
variable [Fintype V]
abbrev rotations (V:Type*)[Fintype V]:Measure (RField V):=Measure.pi (fun _:V=>graphHaar (Fin 7))
instance rotations_prob (V:Type*)[Fintype V]: IsProbabilityMeasure (rotations V):=by unfold rotations graphHaar;infer_instance
theorem shift_preserves (S:RField V): MeasurePreserving (fun W:RField V=>S*W) (rotations V) (rotations V):=
 measurePreserving_pi _ _ (fun v=>measurePreserving_pi (fun _:Fin 7=>H) (fun _:Fin 7=>H)
    (fun h=>measurePreserving_mul_left H (S v h)))
theorem link_left (S:Links V):MeasurePreserving (fun U:Links V=>S*U) (linkRotations V) (linkRotations V):=
 measurePreserving_pi (fun _:V×Axis=>H) (fun _:V×Axis=>H) (fun e=>measurePreserving_mul_left H (S e))
theorem effective_law (δ:Axis→V){f:Links V→ℝ≥0∞}(hf:Measurable f):
 (∫⁻W,f (effective δ W) ∂rotations V)=∫⁻L,f L ∂linkRotations V:=by
  let J(p:RField V×Links V):=f (effective δ p.1*p.2)
  have hj:Measurable J:=hf.comp (((effective_meas δ).comp measurable_fst).mul measurable_snd)
  have right (L:Links V):(∫⁻W,J (W,L) ∂rotations V)=∫⁻W,f (effective δ W) ∂rotations V:=by
    have EL(W:RField V):J (W,L)=f (effective δ (incomingShift δ L*W)):=by rw [effective_shift]
    simp_rw [EL];exact (shift_preserves (incomingShift δ L)).lintegral_comp (hf.comp (effective_meas δ))
  have left (W:RField V):(∫⁻L,J (W,L) ∂linkRotations V)=∫⁻L,f L ∂linkRotations V:=
    (link_left (effective δ W)).lintegral_comp hf
  have h:= (lintegral_prod_symm (μ:=rotations V) (ν:=linkRotations V) J hj.aemeasurable).symm.trans
    (lintegral_prod J hj.aemeasurable)
  simpa only [right,left,lintegral_const,measure_univ,mul_one] using h
#print axioms effective_shift
#print axioms effective_law
end LQG.Continuum.HanPolar
