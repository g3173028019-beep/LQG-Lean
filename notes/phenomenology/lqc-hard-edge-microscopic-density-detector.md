[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A shrinking spectral detector: the geometric-density crossover from soft logarithms to bulk arcsine

The old finite-site soft edge and the large-volume arcsine law are different orders of limits. Here is their *resolved microscopic crossover*, including a regime in which the original negative-exponential scalar packets realize it in a simultaneous physical measurement. Measure either edge of ρ=N⁻¹ΘN⁻¹, e.g. E=ρ near zero. Prepare sharp volume n and let n→∞. At each fixed z>0,

    n Pr_n[0≤E≤c² z²/n²] → ∫₀ᶻ v J₀(v)² dv
                            = (z²/2)[J₀(z)²+J₁(z)²].

Thus the density per site at the shrinking argument, (1/n)(dμ_n/dE)(c²z²/n²), tends to J₀(z)²/(2c²). This is a genuinely positive finite-bin detector, not an assertion that a singleton event has nonzero probability. Its limiting intensity has dark microscopic rings at the zeros of the order-zero Bessel function (the true finite-site singletons have zero probability at all energies). Near z=0 the limiting rate integrated to z is ∼z²/2; for large z it is ∼z/π, recovering the bulk arcsine scale. Reflection applies identically to the upper edge.

**Why is the Bessel function determined by the genuine lattice?** Put H_k=Σ_{i=1}ᵏ(2i−1)⁻¹ and use the [original spectral polynomials](lqc-exact-elliptic-volume-density-measure.md). Their flux g_k=(2k+1)(p_{k+1}−p_k) obeys g₀=1, g_k−g_{k−1}=4k(x−1)p_k. Exact double summation therefore gives

    p_k=H_k+4(x−1)Σ_{i<k} i p_i (H_k−H_i).

Set x=1−z²/(2n²), q_k=p_k/H_n, k≤n. Uniformly for z≤Z and all n, |q_k|≤C_Z: use i(H_k−H_i)≤(k−i)/2 ≤n/2 to dominate the finite Volterra iteration by the product (1+Z²/n)^n. On every δ≤k/n≤1 the interpolated profiles are equicontinuous since |g_k|≤C_Z H_n from the first sum, whence |q_{k+1}−q_k|≤C_Z/k. Any limit along z_n→z satisfies, for t>0,

    q(t)=1−z²∫₀ᵗ u log(t/u) q(u)du.

Indeed H_floor(nt)/H_n→1; H_floor(nt)−H_floor(nu)→(1/2)log(t/u) locally uniformly for u>0. The contribution from i≤δn is O_Z(δ) by the preceding elementary kernel bound. The bounded Volterra equation has unique solution: termwise integration of its Neumann series gives Σ_{r≥0}(−z²t²/4)^r/(r!)²=J₀(zt); equivalently iteration of the bounded kernel gives uniqueness by factorial estimates. Compactness thus gives q_n→J₀(z) locally uniformly in z, including sequences tending to 0, without relying on a fitted continuum boundary condition.

For fixed z>0 the first-site density at c² z²/n² is ∼2/[c² log(n)²], whereas H_n∼(1/2)log n. The exact n-th site density is n p_n² times that first-site law, giving the asserted intensity. To integrate through zero, for 0<z≤Z the first-site density is uniformly O_Z(1/log(n)²) from the [elliptic formula](lqc-exact-elliptic-volume-density-measure.md), and q_n is bounded. Dominated convergence after dE=2c² z dz/n² proves the displayed finite-bin scaling. The integral identity follows by differentiating the right-hand side with J₀'=−J₁, J₁'=J₀−J₁/z.

**A logarithmic layer below 1/n².** For z=z_n→0 the Volterra bound strengthens uniformly to p_n/H_n=1+O(z_n²). The complete elliptic denominator shows that the density divided by n is now asymptotic to

    [1/(2c²)] [log n / log(8n/z_n)]².

The associated edge probability is asymptotic to (z_n²/(2n))[log n/log(8n/z_n)]². For the last assertion integrate with z=z_n y, 0<y<1: the varying logarithm produces a ratio tending to one at every fixed y and bounded uniformly for domination. At z_n=n^(−α) the relative prefactor is 1/(1+α)²; at still tinier exponentially small z_n it can vanish. This resolves why passing from the fixed-volume vanishing density to a nonzero limiting microscopic intensity at z=0 is not uniform there.

**Transfer to the actual simultaneous scalar measurement.** Take the true positive-band physical packet matched on incident/reflected volume j=n and its unresolved scalar window [T,HT]. If n/T² stays bounded, the above fixed-z finite-bin limit holds for its genuine conditioned geometric-density PVM, even if n and T are sent to infinity together. This is stronger than naively multiplying a total-variation o(1) error by n. On each comparison ray F=A exp(inQ) the centered Fourier coefficients of exp(−inb)F, hence the true sine amplitudes at n+ℓ including √((n+ℓ)/n), decay uniformly to any algebraic order in |ℓ|, since derivatives of n(Q−b) in b are bounded in this regime. At every fixed ℓ, the spectral wavefunction of e_{n+ℓ}, divided by √n at E=c²v²/n², has the same real limit J₀(v)/(√2 c) for each v>0: use the just-proved Volterra limit at v(n+ℓ)/n and the positive square root of the first-site density. It is uniformly bounded for v≤Z, n/2≤n+ℓ≤2n because the same Volterra proof applies with upper site 2n and rescaled Z; the very far sidebands contribute o(n⁻¹ᐟ²) in total Hilbert norm by arbitrarily high polynomial decay. Consequently, for this detector, the weighted sum of spectral wavefunctions shares the same limit times the sum of the coherent sideband amplitudes; squared-amplitude convergence is measured with the finite weight 2c²v dv. That sum differs by o(1) from F(0), because summing the √((n+ℓ)/n) correction costs o(1) with these uniform tails, and the negative alias is superalgebraically small. At the opposite edge use (−1)^ℓ and F(π), up to the common staggering sign.

The [exact subprincipal propagation](lqc-true-joint-volume-second-moment.md) costs O(1/(nT)) in actual K norm, which is o(1/√n) even after projecting to the shrinking bin. The projected true comparison vectors themselves have norm O(1/√n), so their normalized squared probabilities transfer at precision o(1/n). In the two-sign conditional state the remaining scalar factor is |g₊ exp(inQ₊(0))+g₋ exp(inQ₋(0))|²+o(1) uniformly after integrating v on this fixed bin; the phase separation in τ is ≥dn and its weighted cross term vanishes. The pure signs normalize to the original nonzero clock mass. This proves the simultaneous detector result for actual bounded-width crossover waves, not just for free basis eigenvectors. No uniform claim is made here for physical shrinking z_n or for unbounded n/T²: the earlier all-rate inverse response is an integrated, different observable.

Lean 4.37.1 LQCExponentialDensityHardEdgeScaling.lean certifies the genuine single-flux recurrence and arbitrary-site two-step Volterra identity, including the correct physical boundary. Continuous Volterra limit, Bessel line and true packet transfer are analytic results.
