import LQG.Geometry.CoherentGraspReadout
import LQG.Geometry.CoherentProjection
import LQG.Canonical.HalfGaussCompleteness

namespace LQG.Geometry.ProjectedGraspHalf
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge
open LQG.SpinFoam (unitRay sizeSq areaDet)
open LQG.Geometry.HalfSpinActual LQG.Geometry.TetraGrasp
open LQG.Geometry.PauliGrasp (K4 sample basis)
open LQG.Geometry.CoherentProjection LQG.Geometry.GaussBell
open LQG.Geometry.ALFinite (gauss)
open LQG.Geometry.ActualAL
open LQG.Geometry.SingletKernel (pair_closed)
open LQG.Canonical.CoarseTetra
open LQG.Canonical.CoarseTetra.Full (iOf_bOf spans)
open LQG.Geometry.NondegenerateCoherentTetra (dirs raw rays ray_exact scale_det raw_det01 raw_det23)
open LQG.Geometry.CoherentGraspReadout (coherent_ray)
open LQG.Geometry.SpinCoherentProduct (coherent pure productVec)
open LQG.Geometry.FundamentalSpinBridge (emb_one stringOne)

def bitSplit : B≃Bool×Bool×Bool×Bool where
  toFun p := (bOf (p 0),bOf (p 1),bOf (p 2),bOf (p 3))
  invFun q := ![iOf q.1,iOf q.2.1,iOf q.2.2.1,iOf q.2.2.2]
  left_inv p := by funext i;fin_cases i <;> exact iOf_bOf _
  right_inv q := by rcases q with ⟨a,b,c,d⟩;simp [bOf_iOf]

theorem state_inner (f g:K4) : star (toState f) ⬝ᵥ toState g=inner4 f g := by
  unfold dotProduct
  rw [←bitSplit.symm.sum_comp]
  simp [bitSplit,Fintype.sum_prod_type,toState,inner4,bOf_iOf]

theorem overlap_fixed (w v:B→ℂ) (hw:gauss (geomLegs n) w) : star w ⬝ᵥ (P n*ᵥv)=star w ⬝ᵥv := by
  have hs:=congrArg star (P_fixes n w hw)
  have hh : (P n)ᴴ=P n := LQG.SpinFoam.Edge.selfAdjoint n
  have hr : star w ᵥ* P n=star w := by simpa only [star_mulVec,hh] using hs
  rw [dotProduct_mulVec,hr]

theorem project_bridge (f:K4) : P n*ᵥtoState f=toState (project f) := by
  obtain ⟨u,v,h⟩:=spans (P_range n (toState f))
  have hl:=overlap_fixed (toState (sample (pair 1 0))) (toState f) (actual_gauss _ (pair_closed _ _))
  have hr:=overlap_fixed (toState (sample (pair 0 1))) (toState f) (actual_gauss _ (pair_closed _ _))
  rw [h] at hl hr
  change star (toState (sample (pair 1 0))) ⬝ᵥtoState (sample (pair u v))=_ at hl
  change star (toState (sample (pair 0 1))) ⬝ᵥtoState (sample (pair u v))=_ at hr
  rw [state_inner,state_inner] at hl hr
  change leftOverlap (sample (pair u v))=leftOverlap f at hl
  change rightOverlap (sample (pair u v))=rightOverlap f at hr
  rw [(pair_gram u v).1] at hl
  rw [(pair_gram u v).2] at hr
  have hu : u=(2*leftOverlap f-rightOverlap f)/6 := by linear_combination (1/3:ℂ)*hl-(1/6:ℂ)*hr
  have hv : v=(2*rightOverlap f-leftOverlap f)/6 := by linear_combination (1/3:ℂ)*hr-(1/6:ℂ)*hl
  change _=pack ((2*leftOverlap f-rightOverlap f)/6) ((2*rightOverlap f-leftOverlap f)/6)
  rw [h,hu,hv]

theorem coherent_one (u:Fin 2→ℂ) : coherent 1 u=u := by
  funext k
  change (∑ p:Lightlike.SU2.Str 1,star (Lightlike.SU2.emb 1 p k)*(∏ i:Fin 1,u (p i)))=u k
  rw [←stringOne.symm.sum_comp]
  simp [stringOne,Fin.sum_univ_one,emb_one]

theorem D_one_column (g:SU2) (i:Fin 2) : D 1 g i 0=g.val i 0 := by
  have h:=coherent_ray 1 g
  rw [coherent_one] at h
  exact (congrFun h i).symm

theorem bit_value (g:SU2) (i:Fin 2) : bit (ray g) (bOf i)=g.val i 0 := by fin_cases i <;> rfl

def inputK : K4 := product (ray (dirs 0)) (ray (dirs 1)) (ray (dirs 2)) (ray (dirs 3))
theorem input_state : coherentBasis n dirs=toState inputK := by
  funext p
  simp only [coherentBasis,Fin.prod_univ_four,D_one_column,inputK,toState,product,bit_value]

def weight (i:Fin 4) : ℝ := (Real.sqrt (sizeSq (raw i)))⁻¹

theorem weight_product : (weight 0:ℂ)*(weight 1:ℂ)*(weight 2:ℂ)*(weight 3:ℂ)=1/18 := by
  have h0 : sizeSq (raw 0)=6 := by norm_num [raw,sizeSq,normSq_apply]
  have h1 : sizeSq (raw 1)=3 := by norm_num [raw,sizeSq,normSq_apply]
  have h2 : sizeSq (raw 2)=3 := by norm_num [raw,sizeSq,normSq_apply]
  have h3 : sizeSq (raw 3)=6 := by norm_num [raw,sizeSq,normSq_apply]
  have hr : weight 0*weight 1*weight 2*weight 3=1/18 := by
    simp only [weight,h0,h1,h2,h3]
    calc
      _ = (Real.sqrt 6*Real.sqrt 6*(Real.sqrt 3*Real.sqrt 3))⁻¹ := by
        rw [mul_inv,mul_inv,mul_inv];ring
      _ = _ := by rw [Real.mul_self_sqrt (by norm_num:0≤(6:ℝ)),Real.mul_self_sqrt (by norm_num:0≤(3:ℝ))];norm_num
  have hc := congrArg Complex.ofReal hr
  push_cast at hc
  exact hc

theorem scaled_det (i j:Fin 4) : areaDet (ray (dirs i)) (ray (dirs j))=(weight i:ℂ)*(weight j:ℂ)*areaDet (raw i) (raw j) := by
  simp only [ray_exact,rays,unitRay,scale_det,weight]

theorem raw_det02 : areaDet (raw 0) (raw 2)= -3+Complex.I := by norm_num [raw,areaDet] <;> ring
theorem raw_det13 : areaDet (raw 1) (raw 3)= -3+Complex.I := by norm_num [raw,areaDet] <;> ring

theorem input_left : leftOverlap inputK=(-8-6*Complex.I)/18 := by
  unfold inputK
  rw [(product_overlaps _ _ _ _).1]
  change areaDet (ray (dirs 0)) (ray (dirs 1))*areaDet (ray (dirs 2)) (ray (dirs 3))=_
  rw [scaled_det,scaled_det,raw_det01,raw_det23]
  calc
    _ = ((weight 0:ℂ)*(weight 1:ℂ)*(weight 2:ℂ)*(weight 3:ℂ))*((1-3*Complex.I)*(1-3*Complex.I)) := by ring
    _ = _ := by rw [weight_product];apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem input_right : rightOverlap inputK=(8-6*Complex.I)/18 := by
  unfold inputK
  rw [(product_overlaps _ _ _ _).2]
  change areaDet (ray (dirs 0)) (ray (dirs 2))*areaDet (ray (dirs 1)) (ray (dirs 3))=_
  rw [scaled_det,scaled_det,raw_det02,raw_det13]
  calc
    _ = ((weight 0:ℂ)*(weight 1:ℂ)*(weight 2:ℂ)*(weight 3:ℂ))*((-3+Complex.I)*(-3+Complex.I)) := by ring
    _ = _ := by rw [weight_product];apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]

def uCoef : ℂ := -2/9-Complex.I/18
def vCoef : ℂ := 2/9-Complex.I/18

theorem packet_exact : packet n dirs=pack uCoef vCoef := by
  change P n*ᵥcoherentBasis n dirs=_
  rw [input_state,project_bridge]
  change pack ((2*leftOverlap inputK-rightOverlap inputK)/6) ((2*rightOverlap inputK-leftOverlap inputK)/6)=_
  rw [input_left,input_right]
  congr 1 <;> simp [uCoef,vCoef] <;> ring

theorem pack_inner (u v x y:ℂ) : star (pack u v) ⬝ᵥpack x y=star u*(4*x+2*y)+star v*(2*x+4*y) := by
  unfold pack
  rw [state_inner]
  simp [inner4,Fintype.sum_bool,sample,pair,eps,LQG.Geometry.PauliGrasp.basis] <;> ring

theorem projected_norm : star (packet n dirs) ⬝ᵥpacket n dirs=19/81 := by
  rw [packet_exact,pack_inner]
  apply Complex.ext <;> norm_num [uCoef,vCoef,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem projected_grasp_unnormalized : star (packet n dirs) ⬝ᵥ(q*ᵥpacket n dirs)=2/27 := by
  rw [packet_exact,q_pack,pack_inner]
  apply Complex.ext <;> norm_num [uCoef,vCoef,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem projected_grasp_value : (star (packet n dirs) ⬝ᵥ(q*ᵥpacket n dirs)).re/(star (packet n dirs) ⬝ᵥpacket n dirs).re=6/19 := by
  rw [projected_grasp_unnormalized,projected_norm]
  norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]

#print axioms project_bridge
#print axioms packet_exact
#print axioms projected_norm
#print axioms projected_grasp_value
end
end LQG.Geometry.ProjectedGraspHalf
