import LQG.Phenomenology.SolvableClockConstructed

/-! # Exact reflection symmetry of a coherent double-clock preparation
Time reflection comes from conjugating the genuine spectral kernels
and from the real coefficients of the ordered density, not from the
classical symmetry of an effective volume trajectory. -/
namespace LQG.Phenomenology.ClockReturn.Dilution
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityVolume LQG.Phenomenology.ClockReturn.Site
open Real Complex Filter
open scoped Topology ComplexConjugate
noncomputable section

theorem density_reversal {u v:Hilb}(h:∀j,u j=conj (v j)):densityMean u=densityMean v:=by
  have ha(n:ℕ):amp u n=conj (amp v n):=by cases n with
    | zero=>simp [amp]
    | succ n=>exact h n
  have hb (n:ℕ):derivativeAmp u n=conj (derivativeAmp v n):=by
    simp only [derivativeAmp,fromScaled,map_mul,map_sub,map_div₀,Complex.conj_ofReal,ha]
  rw [mean_as_square,mean_as_square,hilb_norm,hilb_norm];apply tsum_congr;intro j
  change mag (derivativeAmp u j)=mag (derivativeAmp v j)
  simp [mag_norm,hb]

theorem density_scaled (c:ℂ)(w:Hilb):densityMean (c • w)=‖c‖^2*densityMean w:=by
  rw [mean_as_square,mean_as_square,map_smul,norm_smul,mul_pow]

def twin (V:PhysicalClock)(T:ℝ):Hilb:=V.evolve T (eye 0)+V.evolve (-T) (eye 0)

theorem twin_at {V:PhysicalClock}(hg:ClockGroup V)(T s:ℝ):V.evolve s (twin V T)=
    V.evolve (s+T) (eye 0)+V.evolve (s-T) (eye 0):=by rw [twin,map_add,hg,hg,sub_eq_add_neg]

theorem twin_even {V:PhysicalClock}(hg:ClockGroup V)(T s:ℝ):clockDensity V (twin V T) (-s)=clockDensity V (twin V T) s:=by
  apply density_reversal;intro j;rw [twin_at hg,twin_at hg]
  change V.evolve (-s+T) (eye 0) j+V.evolve (-s-T) (eye 0) j=conj (V.evolve (s+T) (eye 0) j+V.evolve (s-T) (eye 0) j)
  rw [map_add,V.matrix,V.matrix,V.matrix,V.matrix,show -s+T= -(s-T) by ring,show -s-T= -(s+T) by ring,opposite_clock,opposite_clock,add_comm]

end
end LQG.Phenomenology.ClockReturn.Dilution
#print axioms LQG.Phenomenology.ClockReturn.Dilution.twin_even
