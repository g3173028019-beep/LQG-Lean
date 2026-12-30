import LQG.Kinematics.JointChargeWeights
import LQG.Kinematics.DisjointFluxWard
/-! Local gauge reflection acts explicitly on physical atomic charge labels.
Consequently the probability of a complete charge configuration in *any*
Gauss state depends only on the absolute charges at each puncture;
there is no hypothesis that the magnitudes are statistically independent. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Joint
open SpinAxis Spatial Reflection Wilson
open scoped InnerProductSpace
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def signs (S:Set Point) (q:Labels):Labels :=
  Finsupp.indicator q.support (fun p _=>if p∈S then -(q p) else q p)
theorem signs_apply (S:Set Point) (q:Labels) (p:Point):
    signs S q p=if p∈S then -q p else q p:=by
  classical
  by_cases h:p∈q.support
  · rw [signs,Finsupp.indicator_of_mem h]
  · simp [signs,Finsupp.indicator_of_notMem h,Finsupp.notMem_support_iff.mp h]
theorem support_signs (S:Set Point) (q:Labels):(signs S q).support=q.support:=by
  ext p;rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,signs_apply];by_cases h:p∈S <;> simp [h]
def reflected {n:Plane} (S:Set Point) (q:Physical n):Physical n :=
  ⟨signs S q.val,fun p hp=>q.property p (by rwa [support_signs] at hp)⟩
theorem reflected_twice {n:Plane} (S:Set Point) (q:Physical n):reflected S (reflected S q)=q:=by
  apply Subtype.ext;ext p;change signs S (signs S q.val) p=q.val p
  rw [signs_apply,signs_apply];by_cases h:p∈S <;> simp [h]
theorem read_reflected {n:Plane} (S:Set Point) (q:Physical n) (a:Point→ℝ):
    readout (reflected S q).val a=readout q.val (signProfile S a):=by
  unfold readout Finsupp.sum
  change (∑p ∈ (signs S q.val).support,_) = _
  rw [support_signs];apply Finset.sum_congr rfl;intro p _
  change (↑(signs S q.val p):ℝ)/2*a p=_
  rw [signs_apply];by_cases h:p∈S <;> simp [signProfile,h] <;> ring
theorem map_grade (n:Plane) (d:Point→Direction) (S:Set Point) (q:Physical n) (v:jointGrade n d q):
    spatialGauge (flipGauge d S) v.val∈jointGrade n d (reflected S q):=by
  apply (mem_iff n d).mpr;intro a t
  have h:=sign_transport n d S (signProfile S a) t v.val
  rw [sign_twice] at h;rw [←h,(mem_iff n d).mp v.property,read_reflected,map_smul]

private theorem proj_le {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P Q:Submodule ℂ H) [CompleteSpace P] [CompleteSpace Q] (G:H→ₗᵢ[ℂ]H) (v:H) (fixed:G v=v)
    (inc:∀x:P,G x.val∈Q):‖P.orthogonalProjectionOnto v‖≤‖Q.orthogonalProjectionOnto v‖:=by
  let x:=P.orthogonalProjectionOnto v
  let y:Q:=⟨G x.val,inc x⟩
  have eq:inner ℂ y (Q.orthogonalProjectionOnto v)=inner ℂ x x:=by
    rw [Q.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change inner ℂ (G x.val) v=inner ℂ x (P.orthogonalProjectionOnto v)
    rw [P.inner_orthogonalProjectionOnto_eq_of_mem_left,←fixed,G.inner_map_map,fixed]
  have estimate:=norm_inner_le_norm (𝕜:=ℂ) y (Q.orthogonalProjectionOnto v)
  rw [eq,inner_self_eq_norm_sq_to_K] at estimate
  have len:‖y‖=‖x‖:=G.norm_map x.val
  rw [len,norm_pow] at estimate
  change ‖(↑‖x‖:ℂ)‖^2≤‖x‖*‖Q.orthogonalProjectionOnto v‖ at estimate
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x)] at estimate
  change ‖x‖≤_
  by_contra! h
  have pos:0<‖x‖:=(norm_nonneg _).trans_lt h
  nlinarith [mul_lt_mul_of_pos_left h pos]

theorem equal_sign_mass (n:Plane) (d:Point→Direction) (v:fixedSpace) (S:Set Point) (q:Physical n):
    mass n d v.val (reflected S q)=mass n d v.val q:=by
  have h(k:Physical n):‖(jointGrade n d k).orthogonalProjectionOnto v.val‖≤
      ‖(jointGrade n d (reflected S k)).orthogonalProjectionOnto v.val‖:=
    proj_le _ _ (spatialGauge (flipGauge d S)) v.val (v.property _) (map_grade n d S k)
  have back:=h (reflected S q);rw [reflected_twice] at back
  have eq:=le_antisymm back (h q)
  have enn:‖(jointGrade n d (reflected S q)).orthogonalProjectionOnto v.val‖₊=
      ‖(jointGrade n d q).orthogonalProjectionOnto v.val‖₊:=NNReal.eq eq
  simp [mass,enn]
theorem equal_magnitude_mass (n:Plane) (d:Point→Direction) (v:fixedSpace) (q k:Physical n)
    (same:∀p,|q.val p|=|k.val p|):mass n d v.val q=mass n d v.val k:=by
  let S:Set Point:={p|q.val p≠k.val p}
  have eq:reflected S q=k:=by
    apply Subtype.ext;ext p;change signs S q.val p=k.val p
    rw [signs_apply];by_cases h:q.val p=k.val p
    · simpa [S,h]
    · have neg: q.val p= -(k.val p):=(abs_eq_abs.mp (same p)).resolve_left h
      simp [S,h,neg]
  simpa only [eq] using (equal_sign_mass n d v S q).symm
#print axioms equal_sign_mass
#print axioms equal_magnitude_mass
end LQG.Kinematics.Graph.PL.Surface.Joint
