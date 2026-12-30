import LQG.SpinFoam.QuantizedSimplexSector
/-! In the rest frame of the first timelike normal, the other four spatial
normal vectors have a signed volume-weighted linear dependence. One
nonzero scalar triple product therefore forces every pair noncollinear.
This removes six separate rank tests from the reconstructed vertex. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix GroupHessian Benchmark Finset
noncomputable section
def spaceRead : Mat2 →ₗ[ℝ] Spatial where
  toFun H:=(readNormal H).2
  map_add' A B:=by ext <;>simp [readNormal] <;>ring
  map_smul' r A:=by ext <;>simp [readNormal,Complex.real_smul] <;>ring
variable (P:NormalGeometry)
def restVec(a:Tet):Spatial:=(normalAt ((P.spinFrame 0)⁻¹*P.spinFrame a)).2
abbrev side(i:Fin 4):Spatial:=restVec P i.succ
theorem spatial_closure:(∑i:Fin 4,P.volume i.succ • side P i)=0:=by
  let F:=spaceRead.comp (restMap (P.spinFrame 0))
  have h:=congrArg F P.baryGram
  simp only [map_sum,map_smul,map_zero] at h
  have each(a:Tet):F (boostGram (P.spinFrame a))=restVec P a:=by
    change (readNormal (restMap _ _)).2=_;rw [rest_relative];rfl
  simp_rw [each] at h;rw [Fin.sum_univ_succ] at h
  have z:restVec P 0=0:=by simp [restVec,normalAt,boostGram,readNormal]
  simpa only [z,smul_zero,zero_add,side] using h
lemma area_geo(i j:Fin 4):areaSq (side P i) (side P j)=geoGram P i j:=(covariant_area _ _ _).trans (spin_triangle P i j)
def signedVolume(u v w:Spatial):ℝ:=(u.2.1*v.2.2-u.2.2*v.2.1)*w.1+(u.2.2*v.1-u.1*v.2.2)*w.2.1+(u.1*v.2.1-u.2.1*v.1)*w.2.2
def volumeForm(u v:Spatial):Spatial→ₗ[ℝ]ℝ where
  toFun w:=signedVolume u v w
  map_add' A B:=by simp [signedVolume];ring
  map_smul' r A:=by simp [signedVolume];ring
lemma vol_rpt_left(u v:Spatial):signedVolume u v u=0:=by unfold signedVolume;ring
lemma vol_rpt_right(u v:Spatial):signedVolume u v v=0:=by unfold signedVolume;ring
lemma vol_swap(u v w:Spatial):signedVolume u v w= -signedVolume u w v:=by unfold signedVolume;ring
lemma vol_cyclic(u v w:Spatial):signedVolume u v w=signedVolume v w u:=by unfold signedVolume;ring
lemma trans_area(u v w:Spatial)(nz:signedVolume u v w≠0):0<areaSq u v:=by
  rw [area_squared];by_contra! h
  have a:u.2.1*v.2.2-u.2.2*v.2.1=0:=by nlinarith [sq_nonneg (u.2.2*v.1-u.1*v.2.2),sq_nonneg (u.1*v.2.1-u.2.1*v.1),sq_nonneg (u.2.1*v.2.2-u.2.2*v.2.1)]
  have b:u.2.2*v.1-u.1*v.2.2=0:=by nlinarith [sq_nonneg (u.2.2*v.1-u.1*v.2.2),sq_nonneg (u.1*v.2.1-u.2.1*v.1),sq_nonneg (u.2.1*v.2.2-u.2.2*v.2.1)]
  have c:u.1*v.2.1-u.2.1*v.1=0:=by nlinarith [sq_nonneg (u.2.2*v.1-u.1*v.2.2),sq_nonneg (u.1*v.2.1-u.2.1*v.1),sq_nonneg (u.2.1*v.2.2-u.2.1*v.1)]
  apply nz;simp [signedVolume,a,b,c]
lemma all_three(u v w:Spatial)(h:signedVolume u v w≠0):0<areaSq u v ∧ 0<areaSq u w ∧ 0<areaSq v w:=by
  exact ⟨trans_area _ _ _ h,trans_area _ _ _ (by rw [vol_swap];exact neg_ne_zero.mpr h),trans_area _ _ _ (by rwa [←vol_cyclic u v w])⟩
def restVolume:ℝ:=signedVolume (side P 0) (side P 1) (side P 2)
private lemma sorted4 (A:Fin 4→Fin 4→Prop)(a:A 0 1)(b:A 0 2)(c:A 0 3)(d:A 1 2)(e:A 1 3)(f:A 2 3)(i j:Fin 4)(ij:i<j):A i j:=by
  fin_cases i <;>fin_cases j <;>first | assumption | (exfalso;revert ij;decide)
attribute [local irreducible] areaSq restVec signedVolume
lemma strict_of_volume(nonzero:restVolume P≠0):StrictGram P:=by
  let V:=side P
  have T:signedVolume (V 0) (V 1) (V 2)≠0:=nonzero
  have R(i j:Fin 4):(∑k:Fin 4,P.volume k.succ*signedVolume (V i) (V j) (V k))=0:=by
    have z:=congrArg (volumeForm (V i) (V j)) (spatial_closure P);simp only [map_sum,map_smul,map_zero] at z;exact z
  have p:signedVolume (V 0) (V 1) (V 3)≠0:=by
    intro e;have z:=R 0 1;simp only [Fin.sum_univ_four,vol_rpt_right,vol_rpt_left,e,mul_zero,zero_add,add_zero] at z
    exact mul_ne_zero (P.proper _) T z
  have n:signedVolume (V 0) (V 2) (V 1)≠0:=by rw [vol_swap];exact neg_ne_zero.mpr T
  have q:signedVolume (V 0) (V 2) (V 3)≠0:=by
    intro e;have z:=R 0 2;simp only [Fin.sum_univ_four,vol_rpt_right,vol_rpt_left,e,mul_zero,zero_add,add_zero] at z
    exact mul_ne_zero (P.proper _) n z
  obtain ⟨h01,h02,h12⟩:=all_three _ _ _ T
  obtain ⟨_,h03,h13⟩:=all_three _ _ _ p
  obtain ⟨_,_,h23⟩:=all_three _ _ _ q
  have inc(i j:Fin 4)(ij:i<j):0<areaSq (V i) (V j):=by
    exact sorted4 (fun i j=>0<areaSq (V i) (V j)) h01 h02 h03 h12 h13 h23 i j ij
  intro i j neq;rw [←area_geo];rcases lt_or_gt_of_ne neq with l|r
  · exact inc i j l
  · have a:areaSq (V i) (V j)=areaSq (V j) (V i):=by unfold areaSq eu;ring
    change 0<areaSq (V i) (V j);rw [a];exact inc j i r
#print axioms spatial_closure
#print axioms strict_of_volume
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
