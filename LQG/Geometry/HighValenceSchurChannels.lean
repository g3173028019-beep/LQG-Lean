import LQG.Geometry.HighValenceChannelFrame

namespace LQG.Geometry.HighValenceSchurChannels
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.ActualAL
open LQG.Geometry.VertexGaugeFlow (net)
open LQG.Geometry.HighValenceHomSpace
open LQG.Geometry.HighValenceChannelFrame
open LQG.Geometry.CGChannelUnitary (twirl_fixed rectangular_schur_zero)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem net_inv (n:ι→ℕ) (g:SU2) : net n g⁻¹=(net n g)ᴴ := by
  ext p q
  change (∏i,D (n i) g⁻¹ (p i) (q i))=star (∏i,D (n i) g (q i) (p i))
  simp only [Dinv,Matrix.conjTranspose_apply,star_prod]

theorem adjoint_hom (n:ι→ℕ) {c:ℕ} {A:Matrix (SpinBasis n) (Fin (c+1)) ℂ}
    (hA:A∈homSpace n c) (g:SU2) : D c g*Aᴴ=Aᴴ*net n g := by
  have h:=congrArg Matrix.conjTranspose (hA g⁻¹)
  simpa only [conjTranspose_mul,Dinv,net_inv,conjTranspose_conjTranspose] using h.symm

theorem cross_hom (n:ι→ℕ) {c d:ℕ} {A:Matrix (SpinBasis n) (Fin (c+1)) ℂ} {B:Matrix (SpinBasis n) (Fin (d+1)) ℂ}
    (hA:A∈homSpace n c) (hB:B∈homSpace n d) (g:SU2) : D c g*(Aᴴ*B)=(Aᴴ*B)*D d g := by
  rw [←Matrix.mul_assoc,adjoint_hom n hA g,Matrix.mul_assoc,hB g,←Matrix.mul_assoc]

theorem raw_gram (n:ι→ℕ) (c:ℕ) (k l:mult n c) :
    (rawMat n c k)ᴴ*rawMat n c l=((if k=l then 1 else 0)/(c+1:ℂ)) •1 := by
  let A:=rawMat n c k
  let B:=rawMat n c l
  have hA : A∈homSpace n c := (rawHom n c k).property
  have hB : B∈homSpace n c := (rawHom n c l).property
  change Aᴴ*B=_
  calc
    _ = twirl (Aᴴ*B) := (twirl_fixed _ (cross_hom n hA hB)).symm
    _ = ((Aᴴ*B).trace/(c+1:ℂ)) •1 := twirl_diagonal _
    _ = _ := by rw [show (Aᴴ*B).trace=if k=l then 1 else 0 from raw_trace_orthogonal n c k l]

def channel (n:ι→ℕ) (c:ℕ) (k:mult n c) : Matrix (SpinBasis n) (Fin (c+1)) ℂ := (Real.sqrt (c+1:ℝ):ℂ) •rawMat n c k

theorem channel_intertwines (n:ι→ℕ) (c:ℕ) (k:mult n c) (g:SU2) : net n g*channel n c k=channel n c k*D c g := by
  unfold channel
  rw [Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun A=>(Real.sqrt (c+1:ℝ):ℂ) •A) ((rawHom n c k).property g)

theorem same_gram (n:ι→ℕ) (c:ℕ) (k l:mult n c) : (channel n c k)ᴴ*channel n c l=(if k=l then (1:ℂ) else 0) •1 := by
  let w:ℂ:=↑(Real.sqrt (c+1:ℝ))
  have hw:star w=w := by unfold w;simp
  have hww:w*w=(c+1:ℂ) := by unfold w;exact_mod_cast Real.mul_self_sqrt (show 0≤(c+1:ℝ) by positivity)
  have hc:(c+1:ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero c
  change (w •rawMat n c k)ᴴ*(w •rawMat n c l)=_
  rw [conjTranspose_smul,hw,Matrix.smul_mul,Matrix.mul_smul,smul_smul,raw_gram,smul_smul,hww]
  congr 1
  field_simp [hc]

theorem different_gram (n:ι→ℕ) {c d:ℕ} (hne:c≠d) (k:mult n c) (l:mult n d) : (channel n c k)ᴴ*channel n d l=0 := by
  have hA:channel n c k∈homSpace n c := channel_intertwines n c k
  have hB:channel n d l∈homSpace n d := channel_intertwines n d l
  exact rectangular_schur_zero _ (cross_hom n hA hB) hne

#print axioms raw_gram
#print axioms same_gram
#print axioms different_gram
end
end LQG.Geometry.HighValenceSchurChannels
