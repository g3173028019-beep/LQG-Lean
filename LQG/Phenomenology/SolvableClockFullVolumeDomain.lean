import LQG.Phenomenology.SolvableClockVolumeCompleteness
import LQG.Phenomenology.SolvableClockTwoTimeDomain

/-! # No hidden spectral-series premise in the two-time volume-domain theorem
For every vector of the actual lattice Hilbert space the partial volume-mode
expansion converges to its own spectral representative in weighted L². The
clock multiplies that same representative by exp(isk). Consequently finite
positive volume moments at two different scalar times force the zero vector,
without imposing independent spectral input on either time slice. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.ClockReturn.Dilution LQG.Phenomenology.QuantumDensity
open Complex Real MeasureTheory Filter Set Finset Polynomial
open scoped Topology ENNReal InnerProductSpace
noncomputable section

def fullBasis:=physicalBasis concrete_complete
def representative (f:Spe)(z:ℂ):ℂ:=f z.re

theorem approximate_row (f:Spe)(N:ℕ):
    (fun x:ℝ=>(∑j∈range N,fullBasis.repr f j • fullBasis j:Spe) x)=ᵐ[physicalMeasure]
    partialSpectrum (fullBasis.repr f) N:=by
  have G:=Lp.coeFn_finsetSum (range N) (fun j=>fullBasis.repr f j • fullBasis j)
  apply G.trans
  rw [show partialSpectrum (fullBasis.repr f) N=∑j∈range N,fun x:ℝ=>fullBasis.repr f j*mode (x:ℂ) j by funext x;simp [partialSpectrum]]
  apply eventuallyEq_sum;intro j hj
  have B:=basis_mode concrete_complete j
  have h1:=Lp.coeFn_smul (fullBasis.repr f j) (fullBasis j)
  apply h1.trans
  filter_upwards [(mode_mem j).coeFn_toLp] with x h
  change fullBasis.repr f j*(fullBasis j x)=fullBasis.repr f j*mode (x:ℂ) j
  rw [show fullBasis j=eigenmode j from B,show eigenmode j x=modal (statePoly j) x from h]
  unfold modal mode;rw [←Complex.ofReal_pow,show ((x^2:ℝ):ℂ)=Complex.ofRealHom (x^2) from rfl,Polynomial.eval_map_apply];rfl

theorem actual_resolution(f:Spe):SpectralResolution (fullBasis.repr f) (representative f):=by
  have H:=(fullBasis.hasSum_repr f).tendsto_sum_nat
  have E:=H.edist (tendsto_const_nhds (x:=f));rw [edist_self] at E
  apply E.congr;intro N
  rw [Lp.edist_def];apply eLpNorm_congr_ae
  exact (approximate_row f N).sub (Eventually.of_forall fun x=>by simp [representative])

private theorem resolution_congr {c:ℕ→ℂ}{f g:ℂ→ℂ}(h:SpectralResolution c f)(he:(fun x:ℝ=>f x)=ᵐ[physicalMeasure]fun x:ℝ=>g x):SpectralResolution c g:=by
  apply h.congr;intro N;apply eLpNorm_congr_ae;exact ae_eq_rfl.sub he

theorem no_two_volume_moments {s a b:ℝ}{ψ:Hilb}
    (hs:s≠0)(ha:0<a)(hb:0<b)(hψ:ψ≠0)(hc:FinMoment a ψ):
    ¬FinMoment b (concreteClock.evolve s ψ):=by
  let F:=fullBasis.repr.symm ψ
  have x:fullBasis.repr F=ψ:=fullBasis.repr.apply_symm_apply _
  have y:fullBasis.repr (twist s F)=concreteClock.evolve s ψ:=rfl
  have h0:=actual_resolution F;rw [x] at h0
  have h1:=actual_resolution (twist s F);rw [y] at h1
  have Hz:(fun x:ℝ=>representative (twist s F) x)=ᵐ[physicalMeasure]fun x:ℝ=>clockMultiply s (representative F) x:=by
    filter_upwards [twistLin_ae s F] with k hk
    change (twist s F) k=LQG.Phenomenology.SpectralDomain.branch s k * F k
    with_unfolding_all exact hk
  have ni:¬(fun x:ℝ=>representative F x)=ᵐ[physicalMeasure]0:=by
    intro H
    have f0:F=0:=Lp.eq_zero_iff_ae_eq_zero.mpr (by simpa [representative] using H)
    exact hψ (by rw [←x,f0,map_zero])
  exact unique_finite_moment_time hs ha hb ni h0 (resolution_congr h1 Hz) hc

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.actual_resolution
#print axioms LQG.Phenomenology.ClockReturn.Spectral.no_two_volume_moments
