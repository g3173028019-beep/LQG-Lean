import LQG.Kinematics.AnchoredOrbitFibers
/-! Off-orbit Gauss matrix elements vanish; on an orbit the exact
physical inner product is an ordinary kinematical overlap after
transporting the residual-projected intertwiner. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
open PL MeasureTheory
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
theorem fixed_moves (F:G) (n:Pin.Color) {u:SpinChart.fixed} (h:u∈fixedBlock n):gauss F u∈fixedBlock (F•n):=by
  refine ⟨block_moves F n h.1,?_⟩;intro A
  let B:Little n:=⟨F⁻¹*A.val*F,by change (F⁻¹*A.val*F)•n=n;rw [mul_smul,mul_smul,show A.val•(F•n)=F•n from A.property,inv_smul_smul]⟩
  have e:gauss A.val (gauss F u)=gauss F (gauss B.val u):=by
    rw [gauss_mul,gauss_mul];apply congrArg (fun t:G=>gauss t u);change A.val*F=F*(F⁻¹*A.val*F);group
  rw [e,h.2 B]
theorem project_moves (F:G) {n m:Pin.Color} (e:F•n=m) (u:SpinChart.fixed):
    (project m (gauss F u)).val=gauss F (project n u).val:=by
  subst m;let w:fixedBlock (F•n):=⟨_,fixed_moves F n (project n u).property⟩
  have eq:project (F•n) (gauss F u)=w:=by
    apply ext_inner_left ℂ;intro q
    let z:fixedBlock n:=⟨gauss F⁻¹ q.val,by
      have hz:=fixed_moves F⁻¹ (F•n) q.property;rwa [inv_smul_smul] at hz⟩
    have back:gauss F z.val=q.val:=by change gauss F (gauss F⁻¹ q.val)=_;rw [gauss_mul,mul_inv_cancel,gauss_one]
    have pairing (v:SpinChart.fixed):inner ℂ q.val (gauss F v)=inner ℂ z.val v:=by rw [←back];exact (gauss F).inner_map_map _ _
    rw [project,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change inner ℂ q.val (gauss F u)=inner ℂ q.val (gauss F (project n u).val)
    rw [pairing,pairing];exact ((fixedBlock n).inner_orthogonalProjectionOnto_eq_of_mem_left z u).symm
  exact congrArg Subtype.val eq
theorem paired (n:Pin.Color) (u v:SpinChart.fixed):inner ℂ (transfer n u) (transfer n v)=inner ℂ (project n u).val v:=by
  let F:=route n;let o:=cls n
  change inner ℂ (lp.single (E:=fun t:Class=>Fiber t) 2 o (project (ref o) (gauss F u))) (lp.single 2 o (project (ref o) (gauss F v)))=_
  rw [lp.inner_single_left,lp.single_apply_self]
  calc inner ℂ (project (ref o) (gauss F u)) (project (ref o) (gauss F v))=inner ℂ (project (ref o) (gauss F u)).val (gauss F v):=
          (fixedBlock _).inner_orthogonalProjectionOnto_eq_of_mem_left _ _
       _=inner ℂ (gauss F (project n u).val) (gauss F v):=congrArg (fun z:SpinChart.fixed=>inner ℂ z (gauss F v)) (project_moves F (routes n) u)
       _=inner ℂ (project n u).val v:=(gauss F).inner_map_map _ _
theorem match_gram (F:G) {n m:Pin.Color} (h:F•n=m) (u v:SpinChart.fixed):
    inner ℂ (transfer n u) (transfer m v)=inner ℂ (gauss F (project n u).val) v:=by
  rw [←transfer_move F n u,h,paired,project_moves F h]
theorem miss_gram {n m:Pin.Color} (h:cls n≠cls m) (u v:SpinChart.fixed):
    inner ℂ (transfer n u) (transfer m v)=0:=by
  change inner ℂ (lp.single (E:=fun t:Class=>Fiber t) 2 (cls n) (project _ (gauss (route n) u))) (transfer m v)=_
  rw [lp.inner_single_left,transfer_other m v h];exact inner_zero_right (𝕜:=ℂ) (project (ref (cls n)) (gauss (route n) u))
#print axioms project_moves
#print axioms match_gram
#print axioms miss_gram
end LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
