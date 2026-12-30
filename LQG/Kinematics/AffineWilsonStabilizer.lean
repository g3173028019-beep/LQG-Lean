import LQG.Kinematics.PositiveCarrierDilation
/-! Exact affine action on actual colored, gauge-invariant AL Wilson
triangles. Its noncompact continuous stabilizer is calculated from the
physical Hilbert states, not from an assumed representation on labels. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.AffineOrbit
open PL Set MeasureTheory
open Symmetry (G)
set_option backward.isDefEq.respectTransparency false
theorem scale_base (b:ℝ) (i:Fin 2):scaleX b (base i)=base i:=by
  apply XGraph.ext
  · rfl
  · funext t;norm_num [scaleX,base,XGraph.aff,affine,evalFn]
theorem dil_triangle (b:ℝ) (w:Inc→SU2):
    Shear.atParam 0 (Symmetry.pull (D b) (observe w))=Shear.atParam 0 (observe w):=by
  rw [Symmetry.lift,Shear.at0,Shear.at0,face_bank,face_bank]
  simp [relative,Symmetry.frame,Symmetry.incident,dest_D,param_D,trackMap,time,scale_base,closing]
private theorem eq_read {f k:(Inc→SU2)→SU2} (a:MeasurePreserving f (Infinite.edgeLaw Inc) H) (b:MeasurePreserving k (Infinite.edgeLaw Inc) H) (v:Lp ℂ 2 H) (e:f=k):
    Lp.compMeasurePreserving _ a v=Lp.compMeasurePreserving _ b v:=by subst k;rfl
theorem fixed_at_zero (b:ℝ) (j:ℕ):Symmetry.U (D b) (Shear.state j 0)=Shear.state j 0:=by
  apply test.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (groupWave j)))=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (groupWave j))
  simp only [←Lp.compMeasurePreserving_comp_apply];apply eq_read;exact funext (dil_triangle b)
theorem orbit (j:ℕ) (s:ℝ):Symmetry.U (S s) (Shear.state j 0)=Shear.state j s:=by rw [Symmetry.U_fiber,actual_orbit]
theorem shear_mul (a s:ℝ):S a*S s=S (a+s):=by
  apply Subtype.ext;apply Homeomorph.ext;intro p
  change spatial (quad a) (spatial (quad s) p)=spatial (quad (a+s)) p
  funext i;fin_cases i <;> simp [spatial,quad] <;> ring
theorem affine_action (a b:ℝ) (j:ℕ) (s:ℝ):Symmetry.U (elem a b) (Shear.state j s)=Shear.state j (a+Real.exp b*s):=by
  calc Symmetry.U (elem a b) (Shear.state j s)=Symmetry.U (S a) (Symmetry.U (D b) (Symmetry.U (S s) (Shear.state j 0))):=by rw [orbit,Symmetry.U_mul];rfl
       _=Symmetry.U (S a) (Symmetry.U (S (Real.exp b*s)) (Symmetry.U (D b) (Shear.state j 0))):=by rw [Symmetry.U_mul (D b),commute,Symmetry.U_mul (S (Real.exp b*s))]
       _=Shear.state j (a+Real.exp b*s):=by rw [fixed_at_zero,Symmetry.U_mul,shear_mul,orbit]
def ket (j:ℕ) (s:ℝ):SpinChart.fixed:=⟨Shear.state (j+1) s,by rw [←orbit];exact Symmetry.maps_fixed _ (base_gauss _)⟩
theorem actual_action (a b:ℝ) (j:ℕ) (s:ℝ):Symmetry.fixedUnitary (elem a b) (ket j s)=ket j (a+Real.exp b*s):=Subtype.ext (affine_action a b (j+1) s)
theorem ket_inj (j:ℕ):Function.Injective (ket j):=by
  intro s t eq;by_contra ne
  have h:=Shear.distance_sq (j+1) (Nat.succ_ne_zero _) ne
  have q:Shear.state (j+1) s=Shear.state (j+1) t:=congrArg Subtype.val eq
  rw [q,dist_self] at h;norm_num at h
theorem stabilizes_iff (a b:ℝ) (j:ℕ) (s:ℝ):Symmetry.fixedUnitary (elem a b) (ket j s)=ket j s ↔ a=(1-Real.exp b)*s:=by
  rw [actual_action,(ket_inj j).eq_iff];constructor <;> intro h <;> linarith
#print axioms actual_action
#print axioms stabilizes_iff
end LQG.Kinematics.Graph.Curved.Atlas.AffineOrbit

