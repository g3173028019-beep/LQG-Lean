import LQG.Kinematics.AnalyticMeshRealPhysicalRelativePlate
import LQG.Kinematics.AnalyticMeshRealPlateNoProbabilityLimit
/-! The old graph costs at most gcd(n,m)^2 discarded faces, with exact
AL L² error gcd(n,m)/n in the central observable. This calculation is
on the physical graph, including nondivisible resolutions. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate.Observed
open Set MeasureTheory
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.AnalyticMesh.FaceElimination CommonGrid.Observer
open Noise (linear linear_cont raw X)
attribute [local instance] Classical.propDecidable Classical.decEq
def kept (k l:ℕ)(A:Arc Three→SU2):ℝ:=linear (fun _:Good (k+1) (l+1)=>pitch k) (small k l A)
def discard (k l:ℕ)(A:Arc Three→SU2):ℝ:=linear (fun _:Anchor (k+1) (l+1)=>pitch k) (fun f=>unit_mesh k A f.val)
def rms (k l:ℕ):ℝ:=((Nat.gcd (k+1) (l+1):ℕ):ℝ)*pitch k
theorem card_anchor (n m:ℕ)(hn:0<n):
 Fintype.card (Anchor n m)=n.gcd m*n.gcd m:=by
 let e:Anchor n m ≃ Count n m×Count n m:=⟨slots hn m,anchors hn m,anchors_slots hn m,slots_anchors hn m⟩
 simpa only [Fintype.card_prod,Fintype.card_fin,Count] using Fintype.card_congr e
theorem parts (k l:ℕ)(A:Arc Three→SU2):kept k l A+discard k l A=X k A:=
 Fintype.sum_subtype_add_sum_subtype (good (l+1)) (fun f:Grid.Faces (k+1)=>pitch k*raw (unit_mesh k A f))
theorem anchor_law (k l:ℕ):
 MeasurePreserving (fun A:Arc Three→SU2=>fun f:Anchor (k+1) (l+1)=>unit_mesh k A f.val) law (graphHaar (Anchor (k+1) (l+1))):=
 (FaceLaw.coordinates _ Subtype.val_injective).comp (unit_joint k)
theorem rms_pos (k l:ℕ):0<rms k l:=mul_pos (by exact_mod_cast Nat.gcd_pos_of_pos_left (l+1) (Nat.zero_lt_succ k)) (pitch_pos k)
theorem second_raw {J:Type}[Fintype J](w:J→ℝ):(∫p,(linear w p)^2 ∂graphHaar J)=∑i,(w i)^2:=by
 have h (p:J→SU2):linear w p=2*weighted w p:=by
   unfold linear weighted raw;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
 simp_rw [h,mul_pow,integral_const_mul,(finite_plate_moments w).2];ring
theorem loss (k l:ℕ):(∫A,(discard k l A)^2 ∂law)=(rms k l)^2:=by
 let w:=fun _:Anchor (k+1) (l+1)=>pitch k
 have e:(∫A,(discard k l A)^2 ∂law)=(∫p,(linear w p)^2 ∂graphHaar (Anchor (k+1) (l+1))):=
   (anchor_law k l).integral_comp ((linear_cont w).pow 2).aestronglyMeasurable
 rw [e,second_raw];simp [w,rms,card_anchor _ _ (Nat.zero_lt_succ _)];push_cast;ring
theorem control (k l:ℕ):(∫A,|discard k l A| ∂law)≤rms k l:=by
 let w:=fun _:Anchor (k+1) (l+1)=>pitch k
 let size:=rms k l
 have pos:0<size:=rms_pos k l
 have integ:Integrable (fun A=>(discard k l A)^2) law:=(anchor_law k l).integrable_comp_of_integrable
   (((linear_cont w).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
 have absI:Integrable (fun A=>|discard k l A|) law:=(anchor_law k l).integrable_comp_of_integrable
   ((linear_cont w).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
 have ineq (A):2*size*|discard k l A|≤(discard k l A)^2+size^2:=by nlinarith [sq_nonneg (|discard k l A|-size),sq_abs (discard k l A)]
 have v:=integral_mono (absI.const_mul _) (integ.add (integrable_const _)) ineq
 rw [integral_add integ (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul,loss] at v
 change _≤size;change _≤size^2+size^2 at v
 apply (mul_le_mul_iff_of_pos_left (show 0<2*size by positivity)).mp; nlinarith [v]
theorem small_rms (k l:ℕ):rms k l≤(l+1:ℝ)*pitch k:=by
 apply mul_le_mul_of_nonneg_right _ (pitch_pos k).le;exact_mod_cast Nat.gcd_le_right (k+1) (Nat.zero_lt_succ l)
#print axioms loss
#print axioms control
end LQG.Kinematics.Graph.ManifoldAL.Plate.Observed
