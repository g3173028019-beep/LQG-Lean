import LQG.Geometry.ProjectedGraspHalf
import LQG.Canonical.EntireHalfSpinVolume

namespace LQG.Geometry.ProjectedBornHalf
noncomputable section
open Matrix Finset Complex
open LQG.SpinFoam.Edge
open LQG.Geometry.ProjectedGraspHalf (uCoef vCoef packet_exact pack_inner projected_norm projected_grasp_unnormalized projected_grasp_value)
open LQG.Geometry.NondegenerateCoherentTetra (dirs)
open LQG.Geometry.HalfSpinActual LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GaussBell
open LQG.Canonical.CoarseTetra LQG.Canonical.CoarseTetra.Full
open LQG.Canonical.VarTetra.Realized (root3 root3_positive r rpos volume volume_pos)
open LQG.Geometry.FourVolumeRegularizations LQG.Geometry.ActualVolume

def w : B→ℂ := packet n dirs

def α : ℂ := (uCoef+vCoef/2)/(2*(root3:ℂ))+vCoef/(4*Complex.I)
def β : ℂ := -(uCoef+vCoef/2)/(2*(root3:ℂ))+vCoef/(4*Complex.I)
def posState : B→ℂ := α • eigenstate (root3:ℂ)
def negState : B→ℂ := β • eigenstate ((-root3:ℝ):ℂ)

theorem root_sq : root3^2=3 := Real.sq_sqrt (by norm_num)
theorem decomposition : w=posState+negState := by
  unfold w posState negState α β
  rw [packet_exact]
  exact resolution uCoef vCoef

theorem pos_eigen : q*ᵥposState=(r:ℂ) •posState := by
  have h : q*ᵥeigenstate (root3:ℂ)=(r:ℂ) •eigenstate (root3:ℂ) := eigenstate_grasp root3 root_sq
  rw [posState,mulVec_smul,h,smul_comm]

theorem neg_eigen : q*ᵥnegState=((-r:ℝ):ℂ) •negState := by
  have h : q*ᵥeigenstate ((-root3:ℝ):ℂ)=((-r:ℝ):ℂ) •eigenstate ((-root3:ℝ):ℂ) := by
    simpa only [q,r,neg_div] using eigenstate_grasp (-root3) (by rw [neg_sq,root_sq])
  rw [negState,mulVec_smul,h,smul_comm]

theorem eigen_cross : star (eigenstate (root3:ℂ)) ⬝ᵥ eigenstate ((-root3:ℝ):ℂ)=0 := by
  change star (pack ((root3:ℂ)-Complex.I) (2*Complex.I)) ⬝ᵥpack (((-root3:ℝ):ℂ)-Complex.I) (2*Complex.I)=0
  rw [pack_inner]
  apply Complex.ext <;>
    norm_num [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply] <;>
    nlinarith [root_sq]

theorem cross_zero : star posState ⬝ᵥnegState=0 := by
  unfold posState negState
  rw [star_smul,smul_dotProduct,dotProduct_smul,eigen_cross,smul_zero,smul_zero]

theorem cross_zero' : star negState ⬝ᵥposState=0 := by rw [star_dotProduct,cross_zero,star_zero]

def mass (v:B→ℂ) : ℝ := (star v ⬝ᵥv).re

theorem w_mass : mass w=19/81 := by rw [mass,w,projected_norm];norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem mass_split : mass w=mass posState+mass negState := by
  rw [decomposition]
  simp only [mass,star_add,add_dotProduct,dotProduct_add,cross_zero,cross_zero',add_zero,zero_add,Complex.add_re]

theorem signed_mass : (star w ⬝ᵥ(q*ᵥw)).re=r*(mass posState-mass negState) := by
  rw [decomposition,mulVec_add,pos_eigen,neg_eigen]
  simp [mass,star_add,add_dotProduct,dotProduct_add,dotProduct_smul,cross_zero,cross_zero',smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] <;> ring

theorem branch_masses : mass posState=19/162+(4/81)*root3 ∧ mass negState=19/162-(4/81)*root3 := by
  have hsum : mass posState+mass negState=19/81 := mass_split.symm.trans w_mass
  have hmean : r*(mass posState-mass negState)=2/27 := by
    rw [←signed_mass,w,projected_grasp_unnormalized]
    norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  have hdiff : mass posState-mass negState=(8/81)*root3 := by
    calc
      _ = (4/3:ℝ)*root3*(r*(mass posState-mass negState)) := by
        unfold r
        calc _ = (root3^2/3)*(mass posState-mass negState) := by rw [root_sq];ring
             _ = _ := by ring
      _ = _ := by rw [hmean];ring
  constructor <;> linarith

def probabilityPlus : ℝ := mass posState/mass w
def probabilityMinus : ℝ := mass negState/mass w

theorem exact_probabilities : probabilityPlus=1/2+4*root3/19 ∧ probabilityMinus=1/2-4*root3/19 := by
  constructor
  · rw [probabilityPlus,w_mass,branch_masses.1];ring
  · rw [probabilityMinus,w_mass,branch_masses.2];ring

theorem probability_law : 0 < probabilityPlus ∧ 0 < probabilityMinus ∧ probabilityPlus+probabilityMinus=1 := by
  have h : root3<19/8 := by nlinarith [root_sq,root3_positive]
  rw [exact_probabilities.1,exact_probabilities.2]
  refine ⟨?_,?_,?_⟩ <;> linarith [root3_positive]

theorem w_gauss : gauss (geomLegs n) w := by
  change gauss (geomLegs n) (P n*ᵥcoherentBasis n dirs)
  exact P_range n _

theorem square_w : (q*q)*ᵥw=(3/16:ℂ) •w := by
  rw [decomposition,mulVec_add]
  simp only [←mulVec_mulVec,pos_eigen,neg_eigen,mulVec_smul,smul_smul]
  have hp : (r:ℂ)*(r:ℂ)=3/16 := by
    have hr : r*r=3/16 := by
      unfold r
      calc
        _ = root3^2/16 := by ring
        _ = _ := by rw [root_sq]
    have hc := congrArg Complex.ofReal hr
    push_cast at hc
    exact hc
  simp only [Complex.ofReal_neg,neg_mul_neg,hp,smul_add]

def secondMoment : ℝ := (star w ⬝ᵥ((q*q)*ᵥw)).re/mass w
def varianceQ : ℝ := secondMoment-((star w ⬝ᵥ(q*ᵥw)).re/mass w)^2

theorem second_exact : secondMoment=3/16 := by
  rw [secondMoment,square_w,dotProduct_smul]
  simp only [smul_eq_mul,mass,w,projected_norm]
  norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem variance_exact : varianceQ=507/5776 := by
  unfold varianceQ
  rw [second_exact]
  have h : (star w ⬝ᵥ(q*ᵥw)).re/mass w=6/19 := projected_grasp_value
  rw [h];norm_num

theorem rs_sharp (κ:ℝ) : RSvolume κ n*ᵥw=(volume κ:ℂ) •w := whole_RS κ w_gauss

theorem al_sharp (κ:ℝ) (T:Fin 4→LQG.Geometry.FluxTetrahedron.V) :
    Vop κ n T*ᵥw=(Real.sqrt (κ^3*(|sigma T| * root3/4)/8):ℂ) •w := whole_AL κ T w_gauss

theorem two_embeddings {κ:ℝ} (hk:0<κ) :
    Vop κ n zeroEmbedding*ᵥw=0 ∧ Vop κ n maximalEmbedding*ᵥw=RSvolume κ n*ᵥw ∧ RSvolume κ n*ᵥw≠0 := by
  refine ⟨AL_zero_embedding κ n w w_gauss,?_,?_⟩
  · rw [al_sharp,rs_sharp,maximal_sigma]
    have h : |(4:ℝ)| * root3/4=root3 := by norm_num <;> ring
    rw [h];rfl
  · rw [rs_sharp]
    have hw : w≠0 := by
      intro h
      have hh:=w_mass
      rw [h,mass,dotProduct_zero] at hh
      norm_num at hh
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (volume_pos hk).ne') hw

#print axioms decomposition
#print axioms exact_probabilities
#print axioms probability_law
#print axioms variance_exact
#print axioms two_embeddings
end
end LQG.Geometry.ProjectedBornHalf
