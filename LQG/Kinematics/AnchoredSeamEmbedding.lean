import LQG.Kinematics.AnchoredSpatialGroup
import LQG.Kinematics.SeamDifferentiability
import LQG.Kinematics.SeamHolonomyTransport
/-! The larger based-arc category admits a genuine spatial map which
breaks a complete analytic carrier. Both forward and backward images
match the entire compact subarc, not just its tangent or endpoints. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
open PL Set
set_option backward.isDefEq.respectTransparency false
private theorem parameter (a:ℝ) (c:Track):Monotone (Seam.time a c):=by
  cases c with
  | X d=>exact monotone_id
  | Y x m b=>intro s t h;exact mul_le_mul_of_nonneg_left h (Seam.pos a x).le
  | Z x y=>exact monotone_id
private theorem along (a:ℝ) (c:Track) {s t:ℝ} (hs:s∈uIcc 0 t):
    point (Seam.carrier a c t) (Seam.time a c s)=Seam.spatial a (point c s):=by
  by_cases z:s=0
  · subst s;rw [Seam.time0,Seam.basepoint]
  · have same:Seam.carrier a c t=Seam.carrier a c s:=by
      cases c with
      | X f=>
        by_cases p:0<t
        · have h:0<s:=lt_of_le_of_ne ((uIcc_of_le p.le ▸ hs).1) (Ne.symm z);simp [Seam.carrier,h,p]
        · have h:s≤0:=((uIcc_of_ge (le_of_not_gt p)) ▸ hs).2;simp [Seam.carrier,p,not_lt.mpr h]
      | Y x m b=>rfl
      | Z x y=>rfl
    rw [same,Seam.real_image]
private theorem subtrace (a:ℝ) (i:Pin.Flag):Seam.spatial a '' arc i⊆arc (Seam.shift a i):=by
  rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
  refine ⟨Seam.time a i.1 s,?_,along a i.1 hs⟩
  have h:Seam.time a i.1 s∈uIcc (Seam.time a i.1 0) (Seam.time a i.1 i.2.val):=(parameter a i.1).image_uIcc_subset (mem_image_of_mem _ hs)
  rwa [Seam.time0] at h
theorem seam_image (a:ℝ) (i:Pin.Flag):Image (Seam.spatial a) i (Seam.shift a i):=by
  refine ⟨Seam.basepoint ..,Seam.real_image ..,Subset.antisymm ?_ (subtrace a i)⟩
  intro p h;refine ⟨Seam.spatial (-a) p,?_,by rw [Seam.spatial_add,add_neg_cancel,Seam.spatial_zero]⟩
  have g:=subtrace (-a) (Seam.shift a i) (mem_image_of_mem _ h)
  rwa [Seam.shift_add,neg_add_cancel,Seam.shift_zero] at g
def seam (a:ℝ):G:=⟨Seam.homeo a,
  ⟨Seam.smooth_once a,fun i=>⟨_,seam_image a i⟩⟩,
  ⟨Seam.inverse_smooth_once a,fun i=>⟨_,seam_image (-a) i⟩⟩⟩
theorem seam_perm (a:ℝ) (i:Pin.Flag):dest (seam a) i=Seam.shift a i:=image_unique (image_dest ..) (seam_image ..)
theorem not_whole (a:ℝ) (ne:a≠0):¬Symmetry.Preserves (seam a).val:=Seam.outside a ne
#print axioms seam_image
#print axioms not_whole
end LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
