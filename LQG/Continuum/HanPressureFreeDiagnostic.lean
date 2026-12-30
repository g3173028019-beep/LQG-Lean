import LQG.Continuum.HanThreeClockRigidity
import LQG.Continuum.ClockPressureInvariantRigidity
/-! Observable pressure-independent integer-rank and saturation tests
for the actual unrenormalized signed spin-foam integral. No vacuum
energy is fitted. Provided the first two even traces are positive,
their ratio gives the actual modulus at exact saturation; all longer
even clocks then have a common finite multiplicity. -/
noncomputable section
open Filter Finset Real
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect ClockMoments
def rawClock (a b c n m:ℕ)(t g:ℝ)(h:ℝ≥0)(j:ℕ):ℝ:=
 let f:=(n+1)*(j+1)-1
 rawBox (generators a b c f) (3*m+1) (t^3/4) g h

private theorem raw_modes (a b c n m:ℕ)(hm:1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0):
 ∃L:List ℝ,(∀x∈L,0 ≤ x) ∧ ∀q:ℕ,rawClock a b c n m t g h q=SpectralTail.totalPower (q+1) L:=by
 obtain ⟨L,P,E⟩:=actual_modes a b c n m hm tp g h 0
 exact ⟨L,P,fun q=>by simpa [rawClock,boxClock,subtracted,compensated] using E q⟩

theorem measured_effective_rank (a b c n m:ℕ)(hm:1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0):
 let M:=rawClock a b c n m t g h
 0<M 0→0<M 1→∃K:ℕ,
 (M 0^2/M 1-K)^2 ≤ 4*(M 0^2/M 1)^2*(M 0*M 2/M 1^2-1):=by
 intro M h1 h2
 obtain ⟨L,P,E⟩:=raw_modes a b c n m hm tp g h
 have H(q:ℕ):M q=SpectralTail.totalPower (q+1) L:=E q
 let d:=M 0/M 1
 have mt:d*SpectralTail.totalPower 2 L=SpectralTail.totalPower 1 L:=by
   rw [←H 0,←H 1];exact div_mul_cancel₀ _ h2.ne'
 let K:=TraceRigidity.rank (L.map (fun x=>d*x))
 have Q:(M 0^2-(K:ℝ)*M 1)^2*M 1^2 ≤ 4*(M 0)^4*(M 0*M 2-M 1^2):=by
   simp only [H]
   exact TraceRigidity.pressure_free_rank L P d (div_nonneg h1.le h2.le) mt
 refine ⟨K,?_⟩
 field_simp [h2.ne']
 nlinarith only [Q]

theorem exact_exponential_if_saturated (a b c n m:ℕ)(hm:1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0):
 let M:=rawClock a b c n m t g h
 0<M 0→M 0*M 2=M 1^2→∃K:ℕ,∀q:ℕ,M q=(K:ℝ)*(M 1/M 0)^(q+1):=by
 intro M hp sat
 obtain ⟨L,P,E⟩:=raw_modes a b c n m hm tp g h
 have H(q:ℕ):M q=SpectralTail.totalPower (q+1) L:=E q
 let r:=M 1/M 0
 have eq:r*SpectralTail.totalPower 1 L=SpectralTail.totalPower 2 L:=by
   rw [←H 0,←H 1];exact div_mul_cancel₀ _ hp.ne'
 rw [H 0] at hp
 have s:SpectralTail.totalPower 1 L*SpectralTail.totalPower 3 L=(SpectralTail.totalPower 2 L)^2:=by
   simpa only [H] using sat
 have K:=TraceRigidity.saturated_all_clocks L P r hp eq s
 exact ⟨TraceRigidity.countPos L,fun q=>(H q).trans (K.2 q)⟩
#print axioms measured_effective_rank
#print axioms exact_exponential_if_saturated
end LQG.Continuum.HanBulk
