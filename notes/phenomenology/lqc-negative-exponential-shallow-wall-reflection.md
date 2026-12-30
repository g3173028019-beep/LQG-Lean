[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual shallow scalar past wall: exact single-reflection coefficient and static scattering length

This result concerns the *past moving wall* of the original full negative-exponential LQC constraint, not the scalar right-end extension and not a homogeneous volume cutoff. It includes the source's canonical λ_s=1 (ρ=a/c=1/√6). It is a scattering matrix for a rigorously derived wall scaling limit on the physical zero equation. A single reflection is not the complete sequence of passages between this wall and the opposite spatial endpoint, and its squared coefficient is not a Dirac Born probability.

## Obtaining the wall from the true difference equation

The [exact volume sine transform](lqc-shallow-actual-optical-energy.md) gives χ_tt=[4c² sin²(b/2)+q e^(2at)]χ_bb+c² sin b χ_b, 0≤b≤π, with Dirichlet endpoint b=0. Take t=−T+s, b=e^(−aT)r and T→∞. On bounded s,r intervals the true second-derivative coefficient converges with all fixed derivatives to c²r²+q e^(2as), the first-derivative coefficient to c²r, and the error is O(e^(−2aT)). The boundary condition remains Dirichlet at r=0. Finite-time convergence of smooth compact-Cauchy packets follows by the inhomogeneous strictly hyperbolic energy estimate: odd reflection handles r=0, the full and limiting cones through bounded r over bounded s stay in a common bounded r interval since characteristic speeds are ≤C(1+r), and the coefficient perturbations acting on the smooth limiting solution have the displayed order. The receding boundary π e^(aT) cannot influence that domain. Thus this is a controlled zoom of the real lattice, not a guessed effective operator. The sources are [Ashtekar–Singh (2.45),(4.22)](https://arxiv.org/pdf/1108.0893) and [Cailleteau et al. (3)](https://arxiv.org/pdf/0808.0190).

In the limiting wall use ξ=r e^(−as), w(s,r)=e^(−iωs)G(ξ). With σ²=c²−a²>0 the exact stationary Dirichlet equation is

    (q+σ² ξ²)G''+(σ²−2iaω)ξ G'+ω² G=0,      G(0)=0.             (1)

For ω=0 its regular nonconstant solution is G=arsinh(σ ξ/√q), up to normalization. At large ξ it is log ξ+log(2σ/√q)+O(ξ^−2), giving the absolute static logarithmic offset used to match the wall to the cavity. Replacing the wall with a fixed zero at ξ=1 discards this offset.

## Connection formula, including both the laboratory branches

Let z=arsinh(σ ξ/√q), ℓ=aω/σ², κ=cω/σ², and G=(cosh z)^(iℓ)H. The exact equation for H is

    H''+[κ²+(iℓ)(1+iℓ) sech² z]H=0,      H(0)=0.                 (2)

At infinity normalize H± to exp(±iκ z). The corresponding solutions are Γ(1∓iκ)P_{iℓ}^{±iκ}(tanh z), with P the Ferrers function on |x|<1, as follows from its [normalized hypergeometric expression](https://dlmf.nist.gov/14.3.E1). For G=A₋(cosh z)^(iℓ)H₋+A₊(cosh z)^(iℓ)H₊ the Dirichlet ratio is −H₋(0)/H₊(0). The factor (cosh z)^(iℓ) must *not* be discarded when reading laboratory scalar frequencies: at r fixed and large ξ the two scalar frequencies are cω/(c+a) incoming and cω/(c−a) outgoing. This is blueshift as the contracting cavity advances in clock t, not a pair at identical laboratory frequency.

Set p=ω/[2(c−a)], m=ω/[2(c+a)] for ω>0. The [Ferrers value at zero](https://dlmf.nist.gov/14.5.E1) gives

    H₊(0)=Γ(1−iκ)2^(iκ)√π / [Γ(1/2−ip) Γ(1−im)],
    H₋(0)=Γ(1+iκ)2^(−iκ)√π / [Γ(1/2+im) Γ(1+ip)].

Then the real [Gamma modulus identities](https://dlmf.nist.gov/5.4) give the exact, origin-independent **squared coefficient ratio**

    |A₊/A₋|² = (m/p) tanh(πp)/tanh(πm)
             = [(c−a)/(c+a)] tanh[πω/(2(c−a))]/tanh[πω/(2(c+a))].        (3)

It is strictly between (c−a)/(c+a) and 1 since tanh is increasing and tanh(x)/x decreases on x>0. At low and high frequency respectively,

    |A₊/A₋|²=1−π² a c ω²/[3(c²−a²)²]+O(ω⁴),
    |A₊/A₋|²→(c−a)/(c+a).

For the paper's illustrated λ_s=1 the second limit is (√6−1)/(√6+1). Equation (3) is a statement about asymptotic Fourier amplitudes in the specified moving-coordinate normalization, not lost quantum probability or a global one-bounce prediction. It supplies a nontrivial boundary transfer function needed to match the unscaled, shallow constraint. Convergence on each finite rescaled domain by itself does not commute with taking infinitely many reflections or with zero-constraint group averaging.

The matching Lean leaf `LQG.Phenomenology.LQCExponentialShallowWallReflection` certifies the moving-mode equation, Ferrers potential, lab Doppler factors, gamma-ratio algebra, IR coefficient and static wall ODE; special-function evaluation and PDE convergence are analytic.
