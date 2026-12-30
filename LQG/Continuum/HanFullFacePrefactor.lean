import LQG.Continuum.PhysicalCenterBalance
import LQG.Continuum.HanPhysicalBulkNormalization
/-! The exact spin-occupation face at the identity has a single positive
large-cap prefactor (not merely a growth exponent). It is the canonical
convergent excitation product times the physical energy-residue average. -/
noncomputable section
open Filter Real Set Finset
open scoped Topology
namespace LQG.Continuum.HanBulk
open CenterResidue HanFace
def excitationProduct (t:ℝ)(D:ℕ):ℝ:=measureFactor (fug t D)
theorem excitation_floor {t:ℝ}(ht:t∈band)(D:ℕ):
 (Real.exp 8)⁻¹ ≤ excitationProduct t D:=by
  let q:=fug t D
  have hq(i:Fin D):0 ≤ q i ∧ q i<1:=rel_lt_one ht _ (by omega)
  have es:=finite_exponential_moment ht D
  have ls:=summable_weight D q hq
  have ww(n:Fin D→ℕ):productWeight q n ≤ productWeight q n*tilt^(totalEnergy (grades D) n):=
    le_mul_of_one_le_right (Finset.prod_nonneg (fun i _=>pow_nonneg (hq i).1 _)) (one_le_pow₀ (by norm_num [tilt]))
  have cap:∑' n,productWeight q n ≤ Real.exp 8:=(ls.tsum_le_tsum ww es.1).trans es.2
  have total:=total_comparison_mass D q hq
  have unit:1 ≤ measureFactor q*Real.exp 8:=total.symm.le.trans (mul_le_mul_of_nonneg_left cap (product_positive hq).1.le)
  change (Real.exp 8)⁻¹ ≤ measureFactor q;rw [←one_div];exact (div_le_iff₀ (Real.exp_pos 8)).mpr unit
theorem product_antitone {t:ℝ}(ht:t∈band):Antitone (excitationProduct t):=by
  apply antitone_nat_of_succ_le;intro D
  rw [excitationProduct,excitationProduct,measureFactor,Fin.prod_univ_castSucc]
  have q:=rel_lt_one ht (D+2) (by omega)
  change measureFactor (fug t D)*(1-rel t (D+2)) ≤ measureFactor (fug t D)
  exact mul_le_of_le_one_right (product_positive (fun i:Fin D=>rel_lt_one ht _ (by omega))).1.le (by linarith)
def Pinf (t:ℝ):ℝ:=⨅D:ℕ,excitationProduct t D
theorem excitation_limit {t:ℝ}(ht:t∈band):Tendsto (excitationProduct t) atTop (𝓝 (Pinf t)) ∧ 0 < Pinf t:=by
  have B:∀D,(Real.exp 8)⁻¹ ≤ excitationProduct t D:=excitation_floor ht
  exact ⟨tendsto_atTop_ciInf (product_antitone ht) ⟨_,Set.forall_mem_range.mpr B⟩,(inv_pos.mpr (Real.exp_pos 8)).trans_le (le_ciInf B)⟩
def facePrefactor (t:ℝ):ℝ:=allMean false t 0/((1-(t^3)⁻¹)*Pinf t)
theorem actual_face_prefactor {t:ℝ}(ht:t∈band):
 Tendsto (fun m:ℕ=>faceUnit (t^3/4) (3*m+1)/(t^3)^m) atTop (𝓝 (facePrefactor t)) ∧ 0<facePrefactor t:=by
  have t1:1<t:=by have a:=ht.1;unfold lowerT at a;linarith
  have z1:1<t^3:=one_lt_pow₀ t1 (by decide)
  have a:0<1-(t^3)⁻¹:=sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr z1)
  have p:=excitation_limit ht
  have am:0<allMean false t 0:=by linarith [denominator_lower ht]
  have div:∀m:ℕ,faceUnit (t^3/4) (3*m+1)/(t^3)^m=adjusted false t m/((1-(t^3)⁻¹)*excitationProduct t (3*m)):=by
    intro m
    have pp:=product_positive (q:=fug t (3*m)) (fun i=>rel_lt_one ht _ (by omega))
    have rel:adjusted false t m = (1-(t^3)⁻¹)*excitationProduct t (3*m)*(faceUnit (t^3/4) (3*m+1)/(t^3)^m):=by simp [adjusted,sgn,excitationProduct,signedFace,faceUnit]
    rw [rel];field_simp [a.ne',show excitationProduct t (3*m)≠0 from pp.1.ne']
  have tt:Tendsto (fun m:ℕ=>3*m) atTop atTop:=tendsto_atTop.mpr (fun n=>(eventually_ge_atTop n).mono (fun m h=>by omega))
  refine ⟨?_,div_pos am (mul_pos a p.2)⟩
  simp_rw [div]
  exact (adjusted_tendsto false ht).div ((p.1.comp tt).const_mul (1-(t^3)⁻¹)) (mul_pos a p.2).ne'
#print axioms excitation_limit
#print axioms actual_face_prefactor
end LQG.Continuum.HanBulk
