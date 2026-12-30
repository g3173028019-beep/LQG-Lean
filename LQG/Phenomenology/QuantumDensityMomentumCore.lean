import LQG.Phenomenology.QuantumDensityVolumeWeighted

/-! # Exact scalar-momentum quadratic form for finite physical packets
Evaluate the actual pφ² Jacobi numerator on the same normalized state;
the volume factors sit on *both* sides of the density. The reference
volume is the lowest occupied value, not an artificially commuting
volume eigenvalue. The finite cutoff lies above all occupied sites. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.FlatFLRW
open Real Complex Finset
open scoped Topology BigOperators InnerProductSpace
noncomputable section

def lastLabel (L:ℕ):ℕ:=L^2+L+3
def scalarP2 (M:Model)(hb:ℝ)(L:ℕ)(z:ℂ):ℝ:=hb^2*(12*π*M.G)*rowSum (lastLabel L) (amp (primary L z))
def referenceV (M:Model)(hb:ℝ)(L:ℕ):ℝ:=cellVolume M hb*center L

theorem packet_tail {L k:ℕ}(z:ℂ)(hk:lastLabel L<k):amp (primary L z) k=0:=by
  cases k with
  | zero=>rfl
  | succ j=>
    change primary L z j=0;apply primary_outside;intro h;rw [Finset.mem_Ioc] at h;unfold lastLabel at hk;omega

theorem unscale_volume (L k:ℕ)(z:ℂ):
    fromScaled (amp (raisedVolume L z)) k=(((center L)⁻¹:ℝ):ℂ)*scaled (amp (primary L z)) k:=by
  cases k with
  | zero=>simp [fromScaled,scaled,amp]
  | succ j=>
    let s:=Real.sqrt (((j+1:ℕ)):ℝ)
    have hs:0<s:=by unfold s;positivity
    have hsq:s^2=(j:ℝ)+1:=by unfold s;rw [Real.sq_sqrt (by positivity)];simp
    have hr:volWeight L j /s=(center L)⁻¹*s:=by
      unfold volWeight;field_simp [hs.ne',(center_pos L).ne'];nlinarith [hsq]
    have hC:=congrArg Complex.ofReal hr
    simp only [Complex.ofReal_div,Complex.ofReal_mul] at hC
    change raisedVolume L z j/(s:ℂ)=↑((center L)⁻¹)*((s:ℂ)*primary L z j)
    rw [raised_at];calc _=(↑(volWeight L j)/(s:ℂ))*primary L z j:=by ring
                        _=_:=by rw [hC];ring

theorem exact_momentum_row (L:ℕ)(z:ℂ):
    (inner ℂ (raisedVolume L z) (dimensionlessDensity (raisedVolume L z))).re=
    rowSum (lastLabel L) (amp (primary L z))/(4*(center L)^2):=by
  let u:=primary L z;let v:=raisedVolume L z;let C:=lastLabel L
  have step (j:ℕ):low (amp v) j=(center L)⁻¹^2*(edge j*mag (scaled (amp u) (j+1)-scaled (amp u) j)):=by
    unfold low;dsimp only [v,u];rw [unscale_volume,unscale_volume,←mul_sub,mag_scale];ring
  have tail (j:ℕ)(hj:j∉range (C+1)):low (amp v) j=0:=by
    have h:C<j:=by simp only [mem_range] at hj;omega
    rw [step];simp [scaled,u,packet_tail z h,packet_tail z (show C<j+1 by omega : C<j+1),mag_zero]
  rw [actual_expectation]
  change (∑'j,low (amp v) j)/4=rowSum C (amp u)/(4*center L^2)
  rw [tsum_eq_sum tail,quantum_green C (amp u) (packet_tail z (Nat.lt_succ_self C)),edgeForm]
  simp_rw [step];rw [←mul_sum];ring

theorem packet_momentum_in_units (M:Model){hb:ℝ}(hh:0<hb)(L:ℕ)(z:ℂ):
    scalarP2 M hb L z/(2*rhoC M*referenceV M hb L^2)=
       (inner ℂ (raisedVolume L z) (dimensionlessDensity (raisedVolume L z))).re:=by
  rw [exact_momentum_row];unfold scalarP2 rhoC referenceV cellVolume
  field_simp [pi_ne_zero,M.γ_pos.ne',M.G_pos.ne',M.lam_pos.ne',hh.ne',(center_pos L).ne'];ring

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.packet_momentum_in_units
