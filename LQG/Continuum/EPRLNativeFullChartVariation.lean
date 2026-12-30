import LQG.Continuum.EPRLNativeFullChartBase
import LQG.Continuum.EPRLNativeFiveGramRegularity
import LQG.SpinFoam.GenuineStationaryAction

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeNodeClosure
open Complex Filter Matrix
open scoped Topology Matrix ComplexConjugate
set_option maxHeartbeats 400000

/-- The literal common frame of the full native group/ray chart.
This is exactly the original SL2 coordinate from ReggeProjectiveMeasure;
its adjoint is the original M, not a freely matched frame. -/
def fullMovingFrame (S:CriticalConfiguration) (i:Tet) (q:LieDomain):Frame :=
  (frame 1 one_ne_zero (readTriple (node q i)) 1)*S.D.frame i

theorem fullMovingFrame_adjoint (S:CriticalConfiguration) (i:Tet) (q:LieDomain):
    (fullMovingFrame S i q).valᴴ=S.M i q := by
  change (((raw 1 (readTriple (node q i)) 1)ᴴ*(S.D.frame i).val):Mat2)ᴴ=_
  rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rfl

theorem fullMovingFrame_zero (S:CriticalConfiguration) (i:Tet):
    fullMovingFrame S i 0=S.D.frame i := by
  have hm:S.M i 0=(S.D.frame i).valᴴ:=by simpa [common_origin] using S.M_line i (0:LieDomain) 0
  have h:=congrArg Matrix.conjTranspose ((fullMovingFrame_adjoint S i 0).trans hm)
  apply Subtype.ext
  simpa only [conjTranspose_conjTranspose] using h

theorem fullMovingFrame_line_smooth (S:CriticalConfiguration) (i:Tet) (v:LieDomain) (a b:Fin 2):
    ContDiffAt ℝ 2 (fun t:ℝ=>(fullMovingFrame S i (t•v)).val a b) 0 := by
  have hE:(fun t:ℝ=>(fullMovingFrame S i (t•v)).val a b)=fun t=>conj (commonMatrix (S.D.frame i) (velocity v i) t b a) := by
    funext t
    have h:=congrArg Matrix.conjTranspose (fullMovingFrame_adjoint S i (t•v))
    have H:=congrArg (fun M:Mat2=>M a b) h
    rw [conjTranspose_conjTranspose,S.M_line] at H
    exact H
  rw [hE]
  exact (Complex.conjCLE.contDiff.contDiffAt.comp 0 ((common_smooth _ _ b a).contDiffAt))

theorem fullMovingEnds (S:CriticalConfiguration) (e:Face) (q:LieDomain):
    S.ends e q=(transport (fullMovingFrame S e.val.1 q) (S.ray e q),
      transport (fullMovingFrame S e.val.2 q) (S.ray e q)) := by
  simp only [CriticalConfiguration.ends,←fullMovingFrame_adjoint,adj_action]

variable {f:Flag} {hf:f∈nativeFlags} (S:CriticalConfiguration)
  (hframe:S.D.frame=nativeFrame f hf)
  (hclose:∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.front e)
      else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0)

/-- Actual reference of the literal CP1 chart. Its shared ray is the
original S.ray at 0; original geometric alignment persists under
its true projective rescaling with nonzero factor. -/
def fullChartReference : NativeReference f hf where
  z e:=S.ray e 0
  xi:=S.D.front
  eta:=S.D.back
  nonzero e:=by
    obtain ⟨c,hn,h⟩:=S.same_ray e
    intro hz
    have hp:0<sizeSq (S.ray e 0):=by
      rw [h,sizeSq_scale]
      exact mul_pos (normSq_pos.mpr hn) (sizeSq_pos (S.D.nonzero e))
    rw [hz] at hp
    simp [sizeSq] at hp
  unitFront:=S.D.unitFront
  unitBack:=S.D.unitBack
  saturates e:=by
    rw [←hframe]
    obtain ⟨c,cn,he⟩:=S.same_ray e
    obtain ⟨hA,hB⟩:=(faceRatio_saturated S.D e).mp (S.saturates e)
    have hn:S.ray e 0≠(0,0):=by
      intro hz
      have hp:0<sizeSq (S.ray e 0):=by rw [he,sizeSq_scale];exact mul_pos (normSq_pos.mpr cn) (sizeSq_pos (S.D.nonzero e))
      rw [hz] at hp
      simp [sizeSq] at hp
    apply (saturated_iff_aligned _ _ hn (S.D.unitFront e) (S.D.unitBack e)).2
    constructor
    · rw [he,transport_scale]
      exact CriticalConfiguration.scale_alignment cn hA
    · rw [he,transport_scale]
      exact CriticalConfiguration.scale_alignment cn hB
  angular e w:=by
    rw [←hframe]
    obtain ⟨c,cn,he⟩:=S.same_ray e
    rw [he,projective_gap_rescale _ _ _ _ cn,S.angular e w,mul_zero]
  closure:=hclose

def chartLineTetra (v:FullLocalDomain) (a:Tet) (t:ℝ):TetraDomain :=
  tetraCoordinates (t•v).1 a

theorem chartLineTetra_zero (v:FullLocalDomain) (a:Tet):chartLineTetra v a 0=0:=by
  simp [chartLineTetra]

theorem chartLineTetra_smooth (v:FullLocalDomain) (a:Tet):ContDiff ℝ 2 (chartLineTetra v a) := by
  have h:ContDiff ℝ 2 (fun t:ℝ=>(t•v).1):=contDiff_fst.comp (contDiff_id.smul_const v)
  exact (tetra_coordinates_smooth a).comp h

/-- Actual full local action's line is a genuine native variation:
single common SL2 node frame, single exact ray per wedge, physical
spin and the four normals of the same five-shape chart. -/
def fullChartVariation (B:NativeBoundaryChart S) (v:FullLocalDomain):
    VertexVariation (fullChartReference S hframe hclose) where
  frames i t:=fullMovingFrame S i ((t•v).2)
  rays e t:=S.ray e ((t•v).2)
  front e t:=B.front e (chartLineTetra v e.val.1 t)
  back e t:=B.back e (chartLineTetra v e.val.2 t)
  spin e t:=localSpin f e (t•v).1
  frames0 i:=by
    change fullMovingFrame S i ((0:ℝ)•v).2=nativeFrame f hf i
    rw [zero_smul,show (0:FullLocalDomain).2=0 by rfl,fullMovingFrame_zero,hframe]
  rays0 e:=by simp [fullChartReference]
  front0 e:=by rw [chartLineTetra_zero,B.front0];rfl
  back0 e:=by rw [chartLineTetra_zero,B.back0];rfl
  spin0 e:=by simp [localSpin]
  frameSmooth i a b:=fullMovingFrame_line_smooth S i v.2 a b
  raySmooth e:=by
    have he:(fun t:ℝ=>S.ray e ((t•v).2))=cutRay (S.atlas e).P (v.2.2 e) := by
      funext t
      exact S.ray_line e v.2 t
    rw [he]
    exact (cut_smooth _ _).contDiffAt
  frontSmooth e:=by
    have hB:ContDiffAt ℝ 2 (B.front e) (chartLineTetra v e.val.1 0):=by
      rw [chartLineTetra_zero];exact B.frontSmooth e
    exact hB.comp 0 (chartLineTetra_smooth v e.val.1).contDiffAt
  backSmooth e:=by
    have hB:ContDiffAt ℝ 2 (B.back e) (chartLineTetra v e.val.2 0):=by
      rw [chartLineTetra_zero];exact B.backSmooth e
    exact hB.comp 0 (chartLineTetra_smooth v e.val.2).contDiffAt
  spinSmooth e:=by
    change ContDiffAt ℝ 2 (fun t:ℝ=>localSpin f e (t•v).1) 0
    simp [localSpin,Prod.smul_fst,Pi.smul_apply,smul_eq_mul]
    fun_prop
  unitFront e:=by
    have hT:Tendsto (chartLineTetra v e.val.1) (𝓝 0) (𝓝 (chartLineTetra v e.val.1 0)):=(chartLineTetra_smooth v e.val.1).continuous.continuousAt.tendsto
    rw [chartLineTetra_zero] at hT
    exact hT.eventually (B.frontUnit e)
  unitBack e:=by
    have hT:Tendsto (chartLineTetra v e.val.2) (𝓝 0) (𝓝 (chartLineTetra v e.val.2 0)):=(chartLineTetra_smooth v e.val.2).continuous.continuousAt.tendsto
    rw [chartLineTetra_zero] at hT
    exact hT.eventually (B.backUnit e)

theorem fullChartVariation_ends (B:NativeBoundaryChart S) (v:FullLocalDomain) (e:Face) (t:ℝ):
    let V:=fullChartVariation S hframe hclose B v
    localEnds S B e (t•v)=((V.endA e t,V.endB e t),(V.front e t,V.back e t)) := by
  unfold localEnds VertexVariation.endA VertexVariation.endB fullChartVariation chartLineTetra
  rw [fullMovingEnds]

theorem fullChartVariation_spin (B:NativeBoundaryChart S) (v:FullLocalDomain) (e:Face) (t:ℝ):
    (fullChartVariation S hframe hclose B v).spin e t=localSpin f e (t•v).1:=rfl


#print axioms fullChartReference
#print axioms fullChartVariation
#print axioms fullChartVariation_ends
end
end LQG.Continuum.EPRLNativeFullChart
