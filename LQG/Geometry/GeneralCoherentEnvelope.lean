import LQG.Geometry.GeneralCoherentHaar
import LQG.Geometry.CoherentSaddleEnvelope
namespace LQG.Geometry.GeneralCoherentEnvelope
noncomputable section
open Matrix Finset Complex MeasureTheory
open scoped ComplexConjugate Topology Interval
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam (Spinor herm boundaryAxis pauli_coordinate_norm)
open LQG.SpinFoam.Edge (ray ray_unit ray_mul)
abbrev Vec := Fin 3 → ℝ
open LQG.Geometry.CoherentSaddleEnvelope (xCoord yCoord zCoord coords_unit loss loss_nonneg overlap_coords)
open LQG.Continuum.MatrixClass (su2HalfTr canonical_half_circle continuous_su2HalfTr)
open LQG.Geometry.GeneralCoherentHaar
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def sqLength (b:Vec) : ℝ := b ⬝ᵥb

theorem sqLength_nonneg (b:Vec) : 0 ≤ sqLength b := by unfold sqLength;rw [vec3_dotProduct];nlinarith [sq_nonneg (b 0),sq_nonneg (b 1),sq_nonneg (b 2)]

theorem dot_cauchy (a b:Vec) : (a ⬝ᵥb)^2 ≤ sqLength a*sqLength b := by
  unfold sqLength
  simp only [vec3_dotProduct]
  nlinarith only [sq_nonneg (a 0*b 1-a 1*b 0),sq_nonneg (a 0*b 2-a 2*b 0),sq_nonneg (a 1*b 2-a 2*b 1)]

def normal (u:ι→SU2) (i:ι) : Vec := fun k=>boundaryAxis k (ray (u i))
def spatial (g:SU2) : Vec := ![xCoord g,yCoord g,zCoord g]
def coord (u:ι→SU2) (g:SU2) (i:ι) : ℝ := spatial g ⬝ᵥnormal u i

theorem normal_unit (u:ι→SU2) (i:ι) : sqLength (normal u i)=1 := by
  have h:=pauli_coordinate_norm (ray (u i))
  rw [ray_unit,one_pow] at h
  simpa [sqLength,vec3_dotProduct,normal,pow_two] using h

theorem spatial_length (g:SU2) : sqLength (spatial g)=loss g := by
  norm_num [sqLength,spatial,loss,vec3_dotProduct]
  nlinarith only [coords_unit g]

theorem coord_bound (u:ι→SU2) (g:SU2) (i:ι) : (coord u g i)^2≤loss g := by
  have h:=dot_cauchy (spatial g) (normal u i)
  rwa [spatial_length,normal_unit,mul_one] at h

def FrameLower (u:ι→SU2) (γ:ℝ) : Prop := ∀b:Vec,γ*sqLength b≤∑i,(sqLength b-(b ⬝ᵥnormal u i)^2)
def Closed (u:ι→SU2) : Prop := ∀k:Fin 3,∑i,normal u i k=0

theorem closed_coord (u:ι→SU2) (h:Closed u) (g:SU2) : (∑i,coord u g i)=0 := by
  unfold Closed at h
  simp only [coord,vec3_dotProduct,sum_add_distrib,←Finset.mul_sum,h, mul_zero,add_zero]

def overlap (u:ι→SU2) (g:SU2) (i:ι) := herm (ray (u i)) (ray (g*u i))
def weight (u:ι→SU2) (g:SU2) (i:ι) := normSq (overlap u g i)
def base (u:ι→SU2) (g:SU2) := ∏i,overlap u g i

def equalSpins (n:ℕ) : ι→ℕ := fun _=>n

theorem overlap_formula (u:ι→SU2) (g:SU2) (i:ι) : overlap u g i=(su2HalfTr g:ℂ)+Complex.I*(coord u g i:ℂ) := by
  unfold overlap
  rw [ray_mul,overlap_coords g _ (ray_unit (u i))]
  simp [coord,spatial,normal,vec3_dotProduct]; change (↑(xCoord g):ℂ)*↑(boundaryAxis 0 (ray (u i)))+↑(yCoord g)*↑(boundaryAxis 1 (ray (u i)))+↑(zCoord g)*↑(boundaryAxis 2 (ray (u i))) = _; change _ = (↑(xCoord g):ℂ)*↑(boundaryAxis 0 (ray (u i)))+(↑(yCoord g)*↑(boundaryAxis 1 (ray (u i)))+↑(zCoord g)*↑(boundaryAxis 2 (ray (u i)))); ring

theorem weight_formula (u:ι→SU2) (g:SU2) (i:ι) : weight u g i=(su2HalfTr g)^2+(coord u g i)^2 := by
  unfold weight
  rw [overlap_formula]
  simp [normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

theorem weight_le_one (u:ι→SU2) (g:SU2) (i:ι) : weight u g i≤1 := by
  rw [weight_formula]
  have h:=coord_bound u g i
  unfold loss at h
  linarith

theorem defect_bound (u:ι→SU2) (γ:ℝ) (h:FrameLower u γ) (g:SU2) : (∑i,weight u g i)≤(Fintype.card ι:ℝ)-γ*loss g := by
  unfold FrameLower at h
  have hh:=h (spatial g)
  have hterm (i:ι) : loss g-(coord u g i)^2=1-weight u g i := by rw [weight_formula];unfold loss;ring
  change γ*sqLength (spatial g)≤∑i,(sqLength (spatial g)-(coord u g i)^2) at hh
  simp_rw [spatial_length,hterm] at hh
  rw [sum_sub_distrib] at hh
  simp at hh
  linarith

theorem prod_exp_bound (w:ι→ℝ) (hw:∀i,0≤w i) : (∏i,w i)≤Real.exp ((∑i,w i)-(Fintype.card ι:ℝ)) := by
  have he(i:ι):w i≤Real.exp (w i-1) := by linarith only [Real.add_one_le_exp (w i-1)]
  have hp:(∏i,w i)≤∏i,Real.exp (w i-1) := Finset.prod_le_prod₀ (s:=univ) (f:=w) (g:=fun i=>Real.exp (w i-1)) (fun i _=>hw i) (fun i _=>he i)
  have hh:(∑i,(w i-1))=(∑i,w i)-(Fintype.card ι:ℝ) := by rw [sum_sub_distrib];simp
  rw [←hh,Real.exp_sum]
  exact hp

theorem base_power (u:ι→SU2) (n:ℕ) (g:SU2) : kernel (equalSpins n) u g=base u g^n := by rw [kernel_overlap,base]; change (∏ i,overlap u g i ^ n)=(∏ i,overlap u g i)^n; rw [Finset.prod_pow]

theorem kernel_envelope (u:ι→SU2) (γ:ℝ) (h:FrameLower u γ) (n:ℕ) (g:SU2) : ‖kernel (equalSpins n) u g‖≤Real.exp (-(γ/2)*(n:ℝ)*loss g) := by
  have hP:(∏i,weight u g i)≤Real.exp (-γ*loss g) := by
    apply (prod_exp_bound (weight u g) (fun i=>normSq_nonneg _)).trans
    apply Real.exp_le_exp.mpr
    linarith only [defect_bound u γ h g]
  have h0:0 ≤ ∏i,weight u g i:=prod_nonneg (fun i _=>normSq_nonneg _)
  have hK:normSq (kernel (equalSpins n) u g)≤Real.exp (-γ*(n:ℝ)*loss g) := by
    rw [base_power,map_pow,base,map_prod]
    change (∏i,weight u g i)^n≤_
    calc
      _≤(Real.exp (-γ*loss g))^n := pow_le_pow_left₀ h0 hP n
      _=_ := by rw [←Real.exp_natCast_mul];congr 1;ring
  rw [normSq_eq_norm_sq] at hK
  have he:(Real.exp (-(γ/2)*(n:ℝ)*loss g))^2=Real.exp (-γ*(n:ℝ)*loss g) := by rw [←Real.exp_natCast_mul];congr 1;push_cast;ring
  rw [←he] at hK
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp hK

def envelope (γ:ℝ) (n:ℕ) (a:ℝ) := Real.exp (-(γ/2)*(n:ℝ)*(1-a^2))

theorem packet_upper (u:ι→SU2) (γ:ℝ) (h:FrameLower u γ) (n:ℕ) :
    (star (packet (equalSpins n) u) ⬝ᵥpacket (equalSpins n) u).re≤(2/Real.pi)*∫t in (0:ℝ)..Real.pi,envelope γ n (Real.cos t)*Real.sin t^2 := by
  let K:=kernel (equalSpins n) u
  have hK:Integrable K H := (kernel_cont _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hC:Continuous (envelope γ n) := by unfold envelope;fun_prop
  have hI:Integrable (fun g:SU2=>envelope γ n (su2HalfTr g)) H := (hC.comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [packet_norm]
  change RCLike.re (∫g:SU2,K g ∂H)≤_
  rw [←integral_re hK,←canonical_half_circle (envelope γ n) hC]
  exact integral_mono hK.re hI (fun g=>(Complex.re_le_norm _).trans (kernel_envelope u γ h n g))

#print axioms dot_cauchy
#print axioms closed_coord
#print axioms kernel_envelope
#print axioms packet_upper
end
end LQG.Geometry.GeneralCoherentEnvelope
