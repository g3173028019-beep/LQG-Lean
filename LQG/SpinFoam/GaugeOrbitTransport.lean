import LQG.SpinFoam.UnboundedSpinFamilies
import LQG.SpinFoam.CompactPolarMoment

/-! Independent right rotations at **all five** nodes of the actual
gauge-fixed noncompact simplex. Rotating the fixed node is not a fifth Haar
variable: the compensating common left rotation restores the gauge. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph Laplace Edge LightlikePort
open Complex MeasureTheory Filter Finset
noncomputable section

def recenter (R:Tet→SU2)(G:Fin 4→Frame)(i:Fin 4):Frame:=
  (embed (R (Fin.last 4)))⁻¹*(G i*embed (R i.castSucc))

theorem recenter_evaluation (R:Tet→SU2)(G:Fin 4→Frame)(a:Tet):
    fixLast (recenter R G) a=(embed (R (Fin.last 4)))⁻¹*(fixLast G a*embed (R a)):=by
  induction a using Fin.lastCases with
  | last => simp only [gaugeFixed,one_mul,inv_mul_cancel]
  | cast i => simp only [fixLast,Fin.lastCases_castSucc,recenter]

theorem recenter_haar (R:Tet→SU2)(f:(Fin 4→Frame)→ℝ):
    (∫G,f (recenter R G) ∂gaugeHaar)=∫G,f G ∂gaugeHaar:=by
  letI : Measure.IsMulRightInvariant (Measure.haar:Measure Frame):=SL2C.haar_isMulRightInvariant
  letI : Measure.IsMulRightInvariant gaugeHaar:=by unfold gaugeHaar;infer_instance
  letI : Measure.IsMulLeftInvariant gaugeHaar:=by unfold gaugeHaar;infer_instance
  let L:Fin 4→Frame:=fun _=>(embed (R (Fin.last 4)))⁻¹
  let V:Fin 4→Frame:=fun i=>embed (R i.castSucc)
  let k: (Fin 4→Frame)→ℝ:=fun G=>f (L*G)
  change (∫G,k (G*V) ∂gaugeHaar)=_
  rw [integral_mul_right_eq_self k V]
  exact integral_mul_left_eq_self f L

def edgeRadial (G:Fin 4→Frame)(f:Face):ℝ:=sphericalBound (coshDist ((fixLast G f.1.1)⁻¹*fixLast G f.1.2))
theorem edgeRadial_positive (G:Fin 4→Frame)(f:Face):0<edgeRadial G f:=sphericalBound_pos _

theorem recenter_face (γ:ℝ)(D:Boundary)(R:Tet→SU2)(G:Fin 4→Frame)(f:Face):
  propagator γ D (recenter R G) f=physicalFace γ (D.twoSpin f)
    (fixLast G f.1.1*embed (R f.1.1)) (fixLast G f.1.2*embed (R f.1.2)) (D.source f) (D.sink f):=by
  simp only [propagator,weightedFace,physicalFace,integral_const_mul,recenter_evaluation,
    coherent_face_left_gauge _ _ _ _ _ _ _ (D.source_norm f) (D.sink_norm f)]

theorem recenter_radial (X Y:Frame)(u v:SU2):coshDist ((X*embed u)⁻¹*(Y*embed v))=coshDist (X⁻¹*Y):=by
  rw [mul_inv_rev,←mul_assoc,mul_assoc (embed u)⁻¹ X⁻¹ Y]
  rw [←map_inv SL2C.ofSU2 u]
  exact coshDist_SU2_mul_mul u⁻¹ v _

theorem recenter_envelope (γ:ℝ)(D:Boundary)(R:Tet→SU2)(G:Fin 4→Frame)(f:Face):
    ‖propagator γ D (recenter R G) f‖ ≤ 16*edgeRadial G f:=by
  rw [recenter_face]
  simpa only [recenter_radial,edgeRadial] using face_dimension_free γ (D.twoSpin f)
    (fixLast G f.1.1*embed (R f.1.1)) (fixLast G f.1.2*embed (R f.1.2)) (D.source_norm f) (D.sink_norm f)

theorem compact_embed_cont : Continuous (fun g:SU2=>embed g) :=by
  change Continuous (fun g:SU2=>SL2C.ofSU2 g)
  apply Continuous.subtype_mk
  exact continuous_subtypeVal

theorem recenter_cont {P:Type*}[TopologicalSpace P]{R:P→Tet→SU2}(H:∀a,Continuous (fun u=>R u a)):
    Continuous (fun p:P×(Fin 4→Frame)=>recenter (R p.1) p.2):=by
  apply continuous_pi;intro i
  change Continuous (fun p:P×(Fin 4→Frame)=>(embed (R p.1 (Fin.last 4)))⁻¹*(p.2 i*embed (R p.1 i.castSucc)))
  exact ((compact_embed_cont.comp ((H _).comp continuous_fst)).inv).mul
    (((continuous_apply i).comp continuous_snd).mul (compact_embed_cont.comp ((H _).comp continuous_fst)))

#print axioms recenter_haar
#print axioms recenter_face
#print axioms recenter_envelope
end
end LQG.SpinFoam.Magnetic
