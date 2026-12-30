import LQG.Continuum.OrientedHanCompression
import LQG.Continuum.PolarHalfedgeLaw
/-! Original polar variables and ordered plaquette of Han 2612.40411v1
Eqs.(1)–(3): four explicit shared link rotations, seven noncompact boosted
incidences per lattice site. The coherent readout is explicitly converted
to the incoming/outgoing representation convention, not silently reversed. -/
noncomputable section
open Matrix Finset MeasureTheory
open scoped ENNReal
namespace LQG.Continuum.HanPolar
open LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Edge LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort
open CubeStar PolarHaar BoostRadial BoostJet HanFace CenterResidue
variable {V:Type*}[AddCommGroup V]
abbrev BField (V:Type*):=V→BConfig
abbrev Links (V:Type*):=V×Axis→SU2
abbrev Both (V:Type*):=BField V×Links V
def brot (δ:Axis→V)(v:V)(d:Plane)(k:Fin 4)(U:Links V):SU2:=
 let i:=firstAxis d;let j:=secondAxis d
 ![U (v,i),U (v+δ i,j),(U (v+δ j,i))⁻¹,(U (v,j))⁻¹] k
theorem brot_meas (δ:Axis→V)(v:V)(d:Plane)(k:Fin 4):Measurable (brot δ v d k):=by
  fin_cases k <;> simp only [brot,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Matrix.head_cons] <;>
    first|exact measurable_pi_apply _|exact (measurable_pi_apply _).inv|rfl
def wedge (δ:Axis→V)(v:V)(d:Plane)(k:Fin 4)(x:Both V):Frame:=
 (cornerFn δ v d k (fun y=>frames (x.1 y))*embed (brot δ v d k x.2))⁻¹
theorem wedge_meas (δ:Axis→V)(v:V)(d:Plane)(k:Fin 4):Measurable (wedge δ v d k):=
 (((G_meas _).comp (frames_meas.comp ((measurable_pi_apply _).comp measurable_fst))).mul
       (compact_embed_cont.measurable.comp ((brot_meas _ _ _ _).comp measurable_snd))).inv
def faceList (δ:Axis→V)(v:V)(d:Plane)(x:Both V):List Frame:=(List.ofFn (wedge δ v d)).map (fun f=>f x)
def factor (δ:Axis→V)(v:V)(d:Plane)(k:Fin 4)(x:Both V)(g:ℝ)(n:ℕ):Matrix (MagIx n) (MagIx n) ℂ:=
 phi g n (cornerFn δ v d k (fun y=>frames (x.1 y)))*Spin.D n (brot δ v d k x.2)
theorem factor_eq (δ:Axis→V)(v:V)(d:Plane)(k:Fin 4)(x:Both V)(g:ℝ)(n:ℕ):
 operator (-g) n (wedge δ v d k x)=factor δ v d k x g n:=by
  have H:=phi_compact_bi g n 1 (brot δ v d k x.2) (cornerFn δ v d k (fun y=>frames (x.1 y)))
  simpa only [map_one,one_mul,D_one,phi,wedge,factor] using H
theorem ordered_factors (δ:Axis→V)(v:V)(d:Plane)(x:Both V)(g:ℝ)(n:ℕ):
 word (-g) n (faceList δ v d x)=
 factor δ v d 0 x g n*(factor δ v d 1 x g n*(factor δ v d 2 x g n*factor δ v d 3 x g n)):=by
  have E:faceList δ v d x=[wedge δ v d 0 x,wedge δ v d 1 x,wedge δ v d 2 x,wedge δ v d 3 x]:=by
    simp [faceList,List.ofFn_succ]
  rw [E];simp only [word,mul_one,factor_eq]
theorem kth_right (m:ℕ)(G:Frame)(u:SU2):kth m (G*embed u)=kth m G:=by
  have h:=coshDist_SU2_mul_mul 1 u G
  simp only [map_one,one_mul] at h;unfold kth kernel;rw [h]
theorem four_edges (m:ℕ)(δ:Axis→V)(v:V)(d:Plane)(x:Both V):
 ((faceList δ v d x).map (kth m)).prod=
 ∏k:Fin 4,edgeValue (kth m) (pin (frames (x.1 (v+siteStep δ d k)))) (edgeTable (d,k)):=by
  simp only [faceList,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  apply prod_congr rfl;intro k _
  rw [wedge,kth_inv,kth_right];exact (canon_value (kth_inv m) _ (corner d k).1 (corner d k).2).symm
variable [Fintype V]
def model (δ:Axis→V)(A:ℕ)(l g:ℝ)(x:Both V):ℂ:=∏v:V,∏d:Plane,faceIntegral A l (-g) (faceList δ v d x)
theorem model_meas (δ:Axis→V)(A:ℕ)(l g:ℝ):Measurable (model δ A l g):=by
  apply Finset.measurable_prod;intro v _;apply Finset.measurable_prod;intro d _
  apply face_meas A l (-g);intro f hf;obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hf;exact wedge_meas _ _ _ _
theorem polar_density {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ)(x:Both V){m:ℕ}(hm:1  ≤  m):
 ‖model δ (3*m+1) (t^3/4) g x‖ₑ ≤ ∏v:V,prefactor^6*star (kth m) (frames (x.1 v)):=by
  unfold model;rw [norm_prodE];simp_rw [norm_prodE]
  have P(v:V)(d:Plane):‖faceIntegral (3*m+1) (t^3/4) (-g) (faceList δ v d x)‖ₑ ≤ 
    prefactor*((faceList δ v d x).map (kth m)).prod:=by
    let f:=faceList δ v d x
    have L:f.length=4:=by simp [f,faceList]
    rw [←ofReal_norm,←all_as_edges,prefactor,←ENNReal.ofReal_mul (mul_nonneg (by norm_num) Angular.momentBound_nonneg)]
    exact ENNReal.ofReal_le_ofReal ((all_corners ht hm (-g) f L).trans_eq (by ring))
  calc _ ≤ ∏v:V,∏d:Plane,prefactor*((faceList δ v d x).map (kth m)).prod:=by
          apply Finset.prod_le_prod;intro v _;apply Finset.prod_le_prod;intro d _;exact P v d
       _=_:=by
         simp_rw [prod_mul_distrib]
         have Q:(∏v:V,∏d:Plane,((faceList δ v d x).map (kth m)).prod)=∏v:V,star (kth m) (frames (x.1 v)):=by
           simp_rw [four_edges];exact periodic_cover δ (fun v e=>edgeValue (kth m) (pin (frames (x.1 v))) e)
         rw [Q];simp [Plane]
#print axioms ordered_factors
#print axioms polar_density
end LQG.Continuum.HanPolar
