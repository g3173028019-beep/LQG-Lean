[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The gravitational backreaction of a positive metric pulse: a common stochastic Einstein history

This connects two previously separate true observables. Prepare the radiative gravitational state by a positive Killing length at the clock s as in canonical-gowdy-positive-length-refocusing.md. Then *measure how far the longitudinal geometry actually changes* between s and later clocks by integrating the remaining nonlinear Einstein constraint. The two observables need not commute. No spectator scalar, infrared endpoint, graph-restoration hypothesis or independent Gaussian clock noise is substituted.

## 1. The exact physical state and the constrained ultraviolet energy

Use the canonical polarized Gowdy T³ representation, fixed homogeneous zero mode, outgoing Hankel vacuum Ω, angular modes n=1,2,…, and the exact positive, spatially averaged cutoff pulse
    Ψ_N=A_{s,N}Ω/||A_{s,N}Ω||,   A_{s,N}=(2π)⁻¹∫ :exp(λ P_N(s,x)): dx.
The ordinary positive y-generator length has λ=1/2 (its deterministic 2π√s normalization drops out). Work in the heavy but subcritical range 1<b=λ²gℏ/(2πs)<2. Both the pulse and every subsequent meter are invariant under the remaining circle translation. The physical vacuum realization is the one normal to [Corichi–Cortez–Mena Marugán](https://arxiv.org/abs/gr-qc/0603006).

In chiral Fourier variables the normalized vector is exactly the zero-angular-momentum projection of a coherent vector at angular origin 0. Before projection each chiral occupation N_{±,n} is an independent Poisson of identical mean θ_n=|z_{s,n}|²/2=a/n+O(n⁻³), a=b/2, z_{s,n}=λ√(gℏ/4)H₀⁽²⁾(ns), for n≤N; modes above N are vacuum. This is an identity for the full Fock counting probabilities after the coherent sum over angles, not a replacement by an incoherent mixture. In fact after projection their joint law is the same independent product conditioned on
    K_+=K_−,    K_±=Σ n N_{±,n}.
The magnitudes of the two unprojected coherent amplitudes agree at every mode; their phases at the origin are both conj(z_{s,n})/√2. Although this conditioning event has probability of order 1/N, it creates **no** uncontrolled rare-event multiplier in the following estimates.

Let S_a be the sum of points of the Poisson random measure with intensity a dv/v on (0,1). Its characteristic function φ_a(u)=exp(a∫₀¹(e^(−iuv)−1)dv/v) has modulus O((1+|u|)^(−a)), so the variable has an L² density f_a since a>1/2. Let Z be positive with density f_a(x)²/∫ f_a². Angular Fourier inversion as in the preceding note, now applied to the *number distribution* of the prepared state, gives

    K_+/N=K_−/N ⇒ Z,       H₀/N ⇒ 2Z,
    H₀=Σ n (N_{+,n}+N_{−,n}).

Here H₀ is the positive free angular number-energy, not the observable actually measured below. To check the probability normalization explicitly, let D=K_+−K_− before projection. Its characteristic function is F_N(r)=exp(2Σ θ_n(cos(nr)−1))≥0. Thus P(D=0)=(2π)⁻¹∫F_N dr∼(2πN)⁻¹∫|φ_a(u)|²du, from r=u/N and the bound C(1+|u|)^(-2a). To insert exp(ihK_+/N) on D=0 use symmetric half phases on K_+ and K_−. The scaled angular integral becomes φ_a(−h/2−u)φ_a(−h/2+u) and division by its value at 0 gives the positive-sign characteristic function of Z. The finite Fourier coefficient remainders θ_n−a/n are absolutely summable and disappear from this scaling. For every fixed real h the exponential moments of the rescaled energy are uniformly bounded: with a real exponential tilt the angular integrand relative to F_N has modulus bounded by exp(2Σ θ_n |e^(|h|n/N)−1|)≤C_h. This gives convergence of every polynomial energy moment to that of 2Z.

Projection lowers the mean backreaction compared with treating the angularly localized coherent state as physical. In fact
    E Z = a∫₀¹ dv ∫ f_a(x)f_a(x−v)dx / ∫ f_a²,     0<E Z<a.
Differentiate the Laplace transform of S_a to obtain x f_a(x)=a∫₀¹f_a(x−v)dv, setting the density zero on negative arguments. Integrating against f_a proves the formula. The real autocorrelation is continuous and positive near zero; for each v>0 it is strictly below ∫f_a² since a nonzero L² function cannot be periodic. The comparison value a is the *unconstrained* mean K_+/N, not a universal energy bound for every gravitational state.

## 2. Actual spacetime measurement, including non-number-conserving terms

For a fixed later clock T>s put Δ=T−s. The physically gauge-invariant observable is
    X_Δ = Wick[Λ̄(T)−Λ̄(s)],
the integral of (1/(2π)) ∫ ds dx s[(∂_sP)²+(∂_xP)²]. Its positive spectral exponential measures the geometric-mean longitudinal length change. The subtraction, signs and genuine gravitational coupling are those in canonical-gowdy-positive-longitudinal-ruler.md. Written on the chiral Fock core, exactly
    X_Δ = (1/π) Σ [ A_n (N_{+,n}+N_{−,n}) +
                   B_n a_{+,n}a_{−,n}+conj(B_n)a_{+,n}†a_{−,n}† ].
Here A_n and B_n are the exact time integrals of the squared Hankel mode amplitudes in that note. At fixed positive clocks, A_n/π=c_Δ n+O_Δ(n⁻¹), B_n/π=O_Δ(n⁻¹), c_Δ=gℏΔ/π. It would not suffice simply to replace this true constraint by H₀ when the preparations themselves have growing energy and contain coherent pairs.

Write R_Δ=X_Δ−c_Δ H₀. We prove the *state-norm* estimate
    sup_{N,v∈ℝ} || R_Δ exp(ivH₀) Ψ_N || < ∞.

For any finite product of occupation falling factorials the conditional expectation is exactly its product of Poisson means raised to the required powers, multiplied by P(D=d)/P(D=0) for the net shift d. The ratio is at most one at all d: D's characteristic function F_N is pointwise nonnegative, so the modulus of any Fourier coefficient is bounded by the zero coefficient. This elementary bound is uniform up to and across the ultraviolet preparation cutoff. It gives ||N_{±,n}Ψ_N||≤C n^(-1/2), ||a_{+,n}a_{−,n}Ψ_N||≤C/n. Rotations by H₀ preserve the same counting probabilities. Hence the diagonal remainder and the pair-annihilation sum B=Σ(B_n/π)a_{+,n}a_{−,n} have absolutely summable state-norm bounds. For creation do *not* sum its vacuum norms absolutely: instead use
    ||B† ψ||²=||B ψ||²+Σ |B_n/π|² (1+⟨N_{+,n}+N_{−,n}⟩).
The same identity on tails gives the strong Cauchy property of every creation sum, including all n>N. Finite mode and occupation approximants give the formula on the coherent projected vectors and their H₀ rotations; high vacuum tails have square-summable creation coefficients. X_Δ is the self-adjoint integrated constraint (implemented squeeze plus its finite scalar), not the potentially singular bare instantaneous derivative. These estimates place all vectors used here in its operator domain.

Duhamel on the H₀-rotated vectors then gives
    ||[exp(iuX_Δ/N)−exp(iu c_Δ H₀/N)] Ψ_N|| ≤ C_Δ |u|/N.
For any ordered product of such characteristic unitaries at finitely many distinct later clocks, replace the factors from right to left. The uniform bound on every H₀ rotation gives the same O(Σ |u_j|/N) error. Thus their *joint ordered characteristic readout* converges to that of one and the same classical nonconstant slope:
    (1/N) X_{T_j−s}  ↝  (2gℏ/π)(T_j−s) Z,   all j with the same Z.
This does not assign a joint classical law to the unsmeared noncommuting operators at any finite N; it is convergence of the ordered quantum tests. It also shows directly that changes between clocks at leading macroscopic scale are not independent increments. For each T the first two moments converge as well: ||(X_Δ−c_Δ H₀)Ψ_N|| is bounded, and H₀/N has bounded second moment. In particular a genuine positive probability of order-N gravitational backreaction is forced even with exactly zero total spatial momentum. Because Z>0 almost surely,
    log Y_Δ/N ⇒ (gℏΔ/(2π)) Z,  and  Y_Δ→∞ in probability,
    Y_Δ=exp[(X_Δ−log(T/s))/4].
This is a family of increasingly fine *metric-prepared states* at fixed clocks, not the growth of the vacuum geometry or a Planck singularity.

An important noninterchange: every limiting Z moment is finite but the fixed-N **true** X_Δ in Ψ_N still has divergent moments of order ≥3. Its modes above the preparation cutoff remain the independent outgoing vacuum. Their compound-Poisson metric tail is still proportional to R⁻³, unaffected by dropping finitely many angular modes. The finite-mode contribution has a finite lower spectral bound and cannot remove it. Consequently all positive Y_Δ moments are infinite despite the precise typical normalized backreaction. The first two moment comparisons above do not claim third-moment convergence. Independently, the coherent state before angular projection has eigenvalue conj(z_{s,n})²/2 for each neutral pair annihilator n≤N; the same holds after projection since that monomial commutes with the circle action. A number-only replacement not respecting its pair creation would have missed the state-domain argument.

**Scope.** GowdyLengthBackreaction checks the opposite-chiral decomposition, exact pair commutator with its vacuum term, opposite-pair constraint shift, finite counting normalization and linear clock composition. The self-adjoint domain estimates, conditioned counting law and common physical stochastic-history limit are analytic. Nothing assumes a universal nonreduced LQG evolution or extrapolates the infinite-energy state sequence to every gravitational state.
