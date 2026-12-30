import LQG.Canonical.GammaDerivative
import LQG.Canonical.ThiemannIntegrated

/-! # The second classical Hamiltonian ingredient: varying ∫K·E *at fixed A*
K is not held fixed when the densitized triad is varied with A held fixed:
K=(A−Γ[e])/γ. Compute that contribution from the actual spin-connection
derivative. The local correction is an identified spatial three-divergence, not
assumed zero at each point.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

def fixedK (A e : Form1) (γ : ℝ) : Form1 := fun a y => γ⁻¹ • (A a y-canonicalGamma e a y)
def generatorDensity (A e : Form1) (γ : ℝ) (x : V3) :=
  fiberPair (triadAt e x) (fun i=>fixedK A e γ i x)

theorem fixedK_rate (A e v : Form1) (γ : ℝ) (x : V3) (he : ChartRegular e x)
    (hv : ChartRegular v x) (hn : fiberDet (fun i=>e i x)≠0) (a : Coord) :
    pathDeriv (fun t=>fixedK A (connection e v t) γ a x)
      ((-γ⁻¹) • spinResponse (canonicalGamma e) e v x a) := by
  intro i
  have h := gamma_has_derivative e v x he hv hn a i
  simpa [fixedK] using (((hasDerivAt_const (0:ℝ) (A a x i)).fun_sub h).const_mul γ⁻¹)

private theorem conZero (e v : Form1) : connection e v 0=e := by funext i x; simp [connection]

theorem generator_density_rate (A e v : Form1) (γ : ℝ) (x : V3) (hγ : γ≠0)
    (he : ChartRegular e x) (hv : ChartRegular v x) (hn : fiberDet (fun i=>e i x)≠0) :
    HasDerivAt (fun t=>generatorDensity A (connection e v t) γ x)
      (fiberPair (fun i=>fixedK A e γ i x) (cofVar (fun i=>e i x) (fun i=>v i x))
        -boundaryDivergence e v x/(2*γ)) 0 := by
  let p : FiberForm := fun i=>e i x
  let u : FiberForm := fun i=>v i x
  let B := spinResponse (canonicalGamma e) e v x
  let k : FiberForm := fun i=>fixedK A e γ i x
  have d (i j : Coord) : HasDerivAt
      (fun t=>triadAt (connection e v t) x i j*fixedK A (connection e v t) γ i x j)
      (k i j*cofVar p u i j+(-γ⁻¹)*(triadAt e x i j*B i j)) 0 := by
    have de : HasDerivAt (fun t=>triadAt (connection e v t) x i j) (cofVar p u i j) 0 :=
      cof_derivative p u i j
    convert de.fun_mul (fixedK_rate A e v γ x he hv hn i j) using 1
    dsimp only [k,B]
    simp only [conZero,Pi.smul_apply,smul_eq_mul]
    ring
  have ds := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => d i j
  have hD := spinConnection_variation_divergence (canonicalGamma e) e v B x he hv
      (canonicalGamma_torsion e x hn) (spinResponse_spec (canonicalGamma e) e v x hn)
  change boundaryDivergence e v x=2*fiberPair (triadAt e x) B at hD
  change HasDerivAt (fun t=>∑ i,∑ j,_) _ 0 at ds
  apply ds.congr_deriv
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  change fiberPair k (cofVar p u) + -γ⁻¹*fiberPair (triadAt e x) B =
    fiberPair k (cofVar p u)-boundaryDivergence e v x/(2*γ)
  rw [hD]; field_simp; ring

theorem lifted_generator_density_rate (A e : Form1) (U : Form1) (γ : ℝ) (x : V3) (hγ : γ≠0)
    (he : ChartRegular e x) (hn : fiberDet (fun i=>e i x)≠0)
    (hv : ChartRegular (fun a y=>liftFluxVariation (fun i=>e i y) (fun i=>U i y) a) x) :
    let v : Form1 := fun a y=>liftFluxVariation (fun i=>e i y) (fun i=>U i y) a
    HasDerivAt (fun t=>generatorDensity A (connection e v t) γ x)
      (fiberPair (fun i=>fixedK A e γ i x) (fun i=>U i x)-boundaryDivergence e v x/(2*γ)) 0 := by
  let v : Form1 := fun a y=>liftFluxVariation (fun i=>e i y) (fun i=>U i y) a
  have h := generator_density_rate A e v γ x hγ he hv hn
  have hU : cofVar (fun i=>e i x) (fun i=>v i x) = fun i=>U i x := cof_flux_lift _ _ hn
  simpa only [hU] using h

#print axioms fixedK_rate
#print axioms generator_density_rate
#print axioms lifted_generator_density_rate
end
end LQG.Canonical
