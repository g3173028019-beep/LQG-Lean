[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A scalar-clock readout of the actual geometric volume carried by the shallow zero modes

The [global shallow dilation construction](lqc-negative-exponential-shallow-global-dilation-modes.md) gives exact finite-Cauchy-energy complex homogeneous modes f=f_j for ρ=a/c<1, η=atanh ρ, μ=πj/η, j≥1. This note identifies what their currents do in the **original volume basis n=|ν|/(4λ)**, not in the Fourier angle, optical coordinate, or an imposed volume distribution at the scalar right endpoint. It applies in particular to the λ_s=1 source family of [Cailleteau et al.](https://arxiv.org/pdf/0808.0190) in the [standard full difference ordering](https://arxiv.org/pdf/1108.0893). Let t=φ=−T, T→∞, and r_n=log n/(cT). The conjugate quadrature reverses the sign of the Klein–Gordon current; below the sign is chosen so that its limiting density is positive.

## Recovering true n from the Fourier fields

The inverse sine transform at any fixed time is

    f_n=(2n/π)∫_0^π χ(b)sin(nb)db=(2/π)∫_0^π χ_b(b)cos(nb)db.

Both endpoint values vanish, so there is no boundary term. For the smooth joined dilation approximant separate the last integral at b=1/n. Replacing cos(nb) by 1 on (0,1/n) integrates to χ(1/n); the error is ≤C/T because |χ_b|≤C/(Tb) and |cos(nb)−1|≤(nb)²/2. On (1/n,π) integrate once by parts, using |χ_bb|≤C/(T b²) and the endpoint |χ_b(1/n)|≤Cn/T. These pointwise angular estimates follow from the displayed outer fields and the inner B_h(z) profiles: |u_x|,|u_xx|≤C/T over the moving wall, with exponential decay toward b=0, while b|∂b x|+b²|∂b² x|≤C on (0,π]. They hold uniformly for the joined approximation, taking enough expansion orders. Thus

    f_app,n=(2/π)χ_app(1/n)+O(T^−1).

For a compact subinterval r₀≤r_n≤r₁ of (0,ρ), the stronger derivative estimate is

    f'_app,n=(2/π)∂tχ_app(1/n)+O(T^−2).

Indeed choose δ>0 with r₁+δ<ρ. On b≥exp[−c(r₁+δ)T] the field is purely outer for T large, so the two angular derivative bounds for χ_t improve to C/(T² b), C/(T² b²). Smaller b can only enter the low-b replacement of cos(nb) by 1; use the full C/(Tb) bound for (χ_t)_b there, with (nb)² exponentially small. Scalar differentiation is at fixed n or b, not at fixed r. Uniform estimates plus square-integrable exact-solution errors suffice below; we do not assert a pointwise exponentially-uniform asymptotic for each exact coefficient. The [physical norm bridge](lqc-shallow-physical-volume-norm.md) and the matched error bound yield ||f−f_app||_K+||f'−f'_app||_K=O(T^−3) if desired.

Now x(1/n)=c^−1log cot[1/(4n)]=c^−1log(4n)+O(n^−2); hence x(1/n)/T=r_n+O(T^−1) uniformly on each compact bulk interval. Put P(r)=(1+r)^(iμ)−(1−r)^(iμ). The leading actual bulk coefficients in physical K-mean are (2/π)T^(iμ)P(r_n) and (2/π)T^(iμ−1)[−iμ P(r_n)+r_n P'(r_n)] for the scalar derivative. The positive measure Σ1/n on the indicated n values is a logarithmic Riemann sum equal at leading order to cT dr. All constants refer to this original auxiliary volume normalization.

## Two distinct, directly specified scalar-time readouts

1. **Geometric K norm at a fixed scalar clock.** The probability measures with masses |f_n(−T)|²/(n||f(−T)||²_K) converge weakly in r_n to

       |P(r)|² dr / ∫_0^ρ |P(v)|²dv,         0<r<ρ.

   Bulk asymptotics give the numerator on compact subintervals. The total norm divided by T tends to (4c/π²)∫|P|² by the physical norm bridge and negligible wall contribution. This proves tightness and excludes hidden norm at unbounded volumes beyond r=ρ. It is an explicitly chosen **equal-scalar auxiliary normalized norm**, not asserted to equal a unique full Dirac Born norm.

2. **Volume-resolved on-shell Klein–Gordon flux.** The fixed-bin physical symplectic current is Im Σ_{r_n∈B} conjugate(f_n) f'_n/n. In every compact B⊂(0,ρ) its limit for the above sign choice, before absolute total normalization, is

       −(4cμ/π²)∫_B |P(r)|² dr/(1−r²).

   This is traced directly to the actual lattice coefficient and its scalar derivative, not inferred by substituting x for the volume observable. For the full weak convergence, the total variation outside a compact interior set is bounded by ||1_out f||_K ||f'||_K. The fixed-clock norm law and ||f'||_K=O(T^−1/2) make the limiting contribution near the two boundaries arbitrarily small. The limiting signed measure has a definite sign and its normalization agrees with the exactly conserved Wronskian. On writing s=atanh r, its **normalized positive flux law** is simply

       (2/η) sin²(πj s/η) ds,       0<s<η.                      (1)

   Thus at a true negative scalar clock the jth global mode has j flux lobes in logarithmic volume. Its limiting median rapidity is η/2 by the symmetry of (1), so its median log-volume exponent is tanh(η/2)=ρ/(1+√(1−ρ²)), independent of j. At the paper's λ_s=1 this is **√6−√5**, strictly below the largest allowed exponent 1/√6. Quantiles here refer to the normalized limiting flux, not to finite-time signed bins claimed to be nonnegative without qualification.

The complex traveling mode supplies the bilinear current of its two real homogeneous quadratures. Those quadratures need not be admitted simultaneously by the same real right-end extension, since their mutual flux is nonzero: the previous construction in fact uses them to distinguish two positive scalar-slab responses. Equation (1) is the clock-Cauchy flux within that exact sector. It neither fixes a preferred extension nor asserts universal volume statistics for all LQC states.

The Lean leaf `LQG.Phenomenology.LQCExponentialDilationVolumeLaw` certifies the physical quadrature signs and radial Jacobian, the median-doubling identity, and the exact illustrated exponent. The inverse-sine estimates, tightness and weak limits are analytic.
