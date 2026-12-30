[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Vacuum convergence without energy convergence in the genuine Regge graviton Hessian

The earlier curved Kasner Fock result controls total particle number, not its energy weight. This is a sharp counterexample to upgrading that result from its stated hypotheses: already on a flat, zero-deficit four-dimensional vacuum background, genuine plus polarization of the all-original-edge action has a sequence of evolved vacua which converges to the Minkowski vacuum in norm and in total particle number, yet whose normal-ordered energy tends to a **strictly positive** constant. Almost surely there are no excitations in the limit: with probability of order 1/n one opposite-momentum pair escapes to physical energy of order n. There is no physical graviton creation by a Minkowski clock; this measures the nonuniform ultraviolet sensitivity of the explicitly specified finite boundary state/readout. Nor is quantization of this Hessian a full nonlinear physical-state construction on a closed vacuum torus.

## Actual lapse history, canonical oscillator and measured quantity

Use the unit-period flat T³ zero-deficit Regge solution of continuum-regge-kasner-fock.md. All three periods have n equal subdivisions, n odd. Lapse heights are h_j=c(j/n)/n, j=0,...,n−1; extend the same smooth schedule one step to each side to define the established endpoint canonical coordinates. Take c(s)=1/2+s²/10 on [0,1]. The initial slope is zero; the final slope d is 1/5 at final c=3/5. The proper final time tends to the integral of c, 8/15. The geometric coefficients of the original squared-length Hessian have no angular remainder on this flat background. For q=2πm/n, λ=4 sin²(q/2), its exact one-step transfer is
    p₊=p−b_j u,  u₊=u+c_j p₊,  b_j=λ(c_{j−1}+c_j)/2.
Here p is the incoming discrete momentum per site; constant common normalization does not affect a Bogoliubov coefficient. The actual finite comparison uses exactly the prior positive frozen-step basis
    z_j=√(Z_j/2)u+i(p−b_j u/2)/√(2Z_j),   Z_j²=b_j/c_j−b_j²/4.
No new endpoint excitations are imposed. The plus-mode Fock energy reported first is the common unit-period massless energy H=Σ 2π|m|N_m in the embedding used to state convergence; the result persists also for the final positive logarithm of the true frozen-step transfer, whose one-particle energy is n θ/c, θ=2 asin(c sin πm/n). The small differences from the true finite b in this last formula tend to zero after scaling the one-particle energy by n. The two signed modes m,−m form ONE squeezed pair channel, not two independent one-mode squeezed vacua.

## From the original transfer to a cutoff-scale probability law

In its own initial basis each step multiplies z by exp(−iθ_j), cos θ_j=1−c_j b_j/2. On changing to the next basis the Bogoliubov mixing is exactly
    g_j=(√(Z_{j+1}/Z_j)−√(Z_j/Z_{j+1}))/2
          + i(b_j−b_{j+1})/(4√(Z_j Z_{j+1})).
The diagonal coefficient replaces the minus by a plus in the real part and is of modulus √(1+|g_j|²). Define r²=1−λc²/4, e=1/n. For a macroscopic nonzero band of q, Z tends to √λ r and straightforward smooth differentiation gives
    g_j/e → c'[-λc/(8r²)−i√λ/(4r)].
The associated twice-phase denominator has squared modulus 4 sin²θ=4c²λr². Hence the squared endpoint mixing, AFTER division by the phase gap and by e², is
    W(q)=d²/[64 c² (1−c² sin²(q/2))³].
The two summands in g come respectively from the changing impedance and from the changing centered canonical momentum. Dropping the latter would give the wrong frequency dependence.

Uniform justification: write the recurrence after the diagonal phases have been removed, absorbing the small imaginary correction of the diagonal basis change into the fast phase. Smooth c, 0<c_min≤c≤c_max<1 implies |g|≤Ce√λ, |Δg|≤Ce²√λ, and the twice-phase gap is ≥a√λ with its first difference O(e√λ). The smooth discrete derivatives of c_j and of b_j/λ give these same estimates up to the next two orders, uniformly down to the first nonzero mode. The exceptional factor Z_j/√λ depends on c_{j−1}/c_j even at λ=0: its variation contributes O(e²), so the full global bounds actually read |g|≤C(e√λ+e²) and |Δg|≤C(e²√λ+e³). Since √λ≥4/n on the odd grid, the preceding shorter estimates hold there. Interaction amplitudes are initially bounded by finite products; one summation by parts on the fast phase, using the variation of the amplitudes as well as that of g, yields sup_j|β_j|≤Ce. On any fixed q≥q0>0 a second summation by parts leaves O_q0(e²) beyond the two endpoint terms: after the first estimate the diagonal interaction amplitude varies by O(e²) per step, and g and the slowly varying phase denominators have second differences O(e³) and O(e²), respectively. The initial endpoint term vanishes to first order because c'(0)=0. Thus, uniformly on compact subintervals of (0,π], n²|β_{m,n}|²→W(2πm/n); globally n²|β|²≤C. These estimates are for true finite transfer, including adjacent-lapse averaging in b; they do not identify b with λc at subleading order.

## Observable limits and interpretation

Write B(x)=W(2πx), 0<x<1/2. In each independent pair channel the number of pairs is geometric of mean |β|²; in an occupied channel both signed modes are excited. Dominated Riemann sums and the uniform bound therefore give:
- n Pr(at least one pair) → A=∫B dx=17215/9437184=0.0018241670.... The probability of two or more pairs is O(n⁻²). Conditional on a pair, m/n has limiting density B(x)/A; all these states lie in the zero net momentum sector.
- ⟨H⟩ → 2∫(2πx) B(x)dx=0.00723109166..., while Var(H)/n → 4∫(2πx)² B(x)dx=0.0339507101.... The probability law of H converges to a point at zero anyway. The vacuum does not converge in the graph norm of H^(1/2).
- The true frozen-step readout has the same formulas with 2πx replaced by 2 asin(c sin πx)/c, also strictly positive. Changing the sampling so both endpoint slopes vanish instead makes the limiting excitation energy zero, by the same compact-band estimate and uniform domination. These **readout-dependent** limits cannot be attributed to spacetime curvature, a semiclassical backreaction, or a failure of standard unitary Gowdy quantization.

The elementary integral used above is ∫₀^(1/2) (1−v sin²πx)^−3 dx=(8−8v+3v²)/(16(1−v)^(5/2)), obtained by differentiating the n=1 integral twice after the standard tangent substitution. continuum-regge-kasner-uv-leak.py evaluates three short finite transfers independently in double precision, not as proof of the limits. ReggeKasnerUVLeak checks the phase-gap numerator identity and the two exact rational coefficients; the uniform Bogoliubov and many-mode probability limits are analytic derivations, not kernel-checked infinite-dimensional theorems.
