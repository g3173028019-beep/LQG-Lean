import LQG.Continuum.BoostSpinProbes
import LQG.Continuum.BoostCriticalProfile
import LQG.Continuum.PhysicalCenterBalance
/-! A real central SU(2) link insertion in the Lorentzian word. In the
negative central sector the entire noncommuting boost Gaussian carries
the same signed ultraviolet coefficient η as the zero-field microscopic
state sum; a balanced fugacity cancels the full shrinking boost ray. -/
noncomputable section
open Matrix Finset Filter Complex
open scoped BigOperators Topology
namespace LQG.Continuum.BoostJet
open HanFace CenterResidue
def centralStrand (j:ℕ)(g r:ℝ)(xs:List Insertion):ℂ:=
    ((Lightlike.SU2.spinMat (j+1) Lightlike.SU2.negOne.val)*
      (matrixWord (n:=j+1) (by omega) g xs).val r).trace/((j+1:ℕ)+1:ℂ)
theorem central_strand (j:ℕ)(g r:ℝ)(xs:List Insertion):
    centralStrand j g r xs=(-1:ℂ)^(j+1)*strandShape j g xs r:=by
  unfold centralStrand
  rw [Lightlike.SU2.spinMat_negOne,Matrix.smul_mul,one_mul,trace_smul,smul_eq_mul]
  change _=(-1:ℂ)^(j+1)*(((matrixWord (n:=j+1) (by omega) g xs).val r).trace/((j+1:ℕ)+1:ℂ));ring
def centralPacket {A:ℕ} (N:Occupation A)(g r:ℝ)(xs:List Insertion):ℂ:=∏i:Fin A,(centralStrand i.val g r xs)^(N i).val
theorem central_packet {A:ℕ}(N:Occupation A)(g r:ℝ)(xs:List Insertion):
    centralPacket N g r xs=(-1:ℂ)^(energy N)*packet N g xs r:=by
  have parity(j:ℕ):(-1:ℂ)^j=(-1:ℂ)^(cas j):=by exact_mod_cast (center_cas_parity j).symm
  simp only [centralPacket,central_strand,mul_pow,prod_mul_distrib,packet]
  congr 1;unfold energy;rw [←Finset.prod_pow_eq_pow_sum];apply prod_congr rfl
  intro i _;rw [parity (i.val+1),←pow_mul,mul_comm]
def parityProbe (m:ℕ)(n:Occupation (3*m+1)):ℂ:=(-1:ℂ)^m*(-1:ℂ)^(energy n)
theorem mean_parity (l:ℝ)(m:ℕ):complexMean l (parityProbe m)=(demod l m:ℂ):=by
  unfold complexMean parityProbe demod
  have S:∑N∈states (3*m+1),(-1:ℂ)^(energy N)*(weight l N:ℂ)=(((HanFace.face l (3*m+1)).eval (-1):ℝ):ℂ):=by
    exact_mod_cast (show ∑N∈states (3*m+1),(-1:ℝ)^(energy N)*weight l N=(HanFace.face l (3*m+1)).eval (-1) by simpa [signedFace,sgn] using (signed_stacks l (3*m+1) true).symm)
  have E:(∑N∈states (3*m+1),(weight l N:ℂ)*((-1:ℂ)^m*(-1:ℂ)^(energy N)))=(-1:ℂ)^m*(∑N∈states (3*m+1),(-1:ℂ)^(energy N)*(weight l N:ℂ)):=by rw [Finset.mul_sum];apply sum_congr rfl;intro N hn;ring
  rw [E,S];push_cast;ring
theorem central_tangent_profile {t:ℝ}(ht:t∈band)(g y:ℝ)(xs:List Insertion):
    Tendsto (fun m:ℕ=>(-1:ℂ)^m*complexMean (t^3/4) (fun N:Occupation (3*m+1)=>centralPacket N g (y/Real.sqrt m) xs))
     atTop (𝓝 (((CenterResidue.eta t)*Real.exp (-(y^2)*actionRay g xs):ℝ):ℂ)):=by
  let l:=t^3/4
  let rad:=fun m:ℕ=>y/Real.sqrt m
  have z:Tendsto rad atTop (𝓝 0):=tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hC m n:‖parityProbe m n‖≤1:=by simp [parityProbe,norm_mul]
  have B:=spin_probe_factorizes (band_switch ht).1 (band_switch ht).2 g xs parityProbe hC z
  have P:Tendsto (fun m=>complexMean l (parityProbe m)) atTop (𝓝 (CenterResidue.eta t:ℂ)):=by simp_rw [mean_parity];exact Complex.continuous_ofReal.continuousAt.tendsto.comp (physical_center_limit ht)
  have T:=(B.add (P.mul (half_power_profile g y xs)))
  simp only [l,rad,sub_add_cancel,zero_add] at T
  rw [Complex.ofReal_mul]
  apply T.congr';apply Eventually.of_forall;intro m
  simp only [central_packet,complexMean,parityProbe,rad,l];rw [←mul_div_assoc,Finset.mul_sum]
  congr 1;apply sum_congr rfl;intro N _;ring
#print axioms central_tangent_profile
end LQG.Continuum.BoostJet
