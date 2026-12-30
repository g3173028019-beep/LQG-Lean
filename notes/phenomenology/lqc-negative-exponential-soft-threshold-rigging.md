[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The shallow negative-exponential source: one-sided physical threshold and an actual asymptotic relational observable

This addresses the λ_s=1 case in Fig. 1 of [Cailleteau et al., arXiv:0808.0190v3](https://arxiv.org/pdf/0808.0190). Use the **full** nonzero even volume lattice and negative exponential matter constraint from [Ashtekar–Singh, Eqs. (2.45), (4.22)](https://arxiv.org/pdf/1108.0893). The companion escape-cone note constructed a genuine isometry Ω_A from an open momentum wedge into each full self-adjoint A, intertwining the complete group. That construction required only a>0. Its *transverse*, nonzero-momentum zero-shell example needed a>c. For 0<a<c (λ_s<√6) the very same wave operator has a different physical zero-energy limit: it is a spectral **threshold**, not the transversal finite-momentum mass shell. The test space matters and is specified below.

## Spectrum all the way to the threshold

For t→+∞ the wedge is −2c²k>0, −2c²k+2a p<0. For a<c it is strictly timelike, and E=p²−c²k² is positive there. Introduce

    k = −√E sinhθ/c,       p = −√E coshθ,
    E>0,       0<θ<θ_* = artanh(a/c).

This parametrizes all of W except its null-measure edges. The exact Jacobian is dk dp = dE dθ/(2c). This is the spectral multiplicity and measure on this reducing part of the *actual* A via Ω_A. The outer boundary x→∞ was sampled at the original discrete spacing and all internal shifts were retained in proving the isometry. Here no WDW operator is substituted for A.

For a compact smooth *ambient Fourier profile* F(k,p), consider the restriction F|W and its actual image Ω_A(F|W). These states need not be compact support in φ or smooth across the angular boundary after extension by zero; they are nevertheless normalizable auxiliary vectors by the proven isometry. Since θ_* is finite, (k,p)→(0,0) uniformly in this interval as E↓0. The image cross-density therefore satisfies

    ρ_FG(0+) = θ_* conjugate(F(0,0)) G(0,0)/(2c).

With the symmetric Gaussian averaging convention (1/2π)∫ dt exp(−εt²)〈f,exp(−itA)g〉, the energy smearing is the normalized Gaussian on the full real line. The selected channel has density only on E>0; hence exactly half its unit mass contributes at the endpoint. Its regular-at-the-apex physical form is θ_* conjugate(F(0,0))G(0,0)/(4c), positive and of rank one after removing the nullspace. In particular the physical form for suitable specified probes of the actual λ_s=1 system is nonzero. This is *not* the coarea evaluation of a nonexistent finite-momentum ray, nor is the rank of the whole physical space one.

## A bounded Dirac reading that resolves directions at the soft threshold

Take a bounded smooth function m of a single variable, and on the actual auxiliary lattice let M_m multiply by m(log n/(−φ)) at φ<−1, extended boundedly elsewhere. A dimensionful volume scale is absorbed in n; a fixed additive shift of log n does not affect the following limit. For every normalizable f supported in Fourier W,

    s-lim_{t→∞} exp(itA) M_m exp(−itA) Ω_A f = Ω_A [m(b) f],
    b = v_x/(−v_φ) = c tanhθ .

Multiplication by b on the right is by the genuine outgoing momentum label. To verify the strong limit, start with compact Fourier support K⊂W and a cutoff supported in −v_φ>δ. Exact comparison lets one replace exp(−itA)Ω_A f by the moving sampled wave J_t exp(−itH)f at an error o(1). On the velocity cutoff support the readout is a smooth function of x/t,φ/t. In free Fourier variables, each X_i/t on exp(−itH)f equals exp(−itH)(v_i f+X_i f/t); on a compact velocity neighborhood this identity, continuous polynomial approximation, and the rapid nonstationary tail yield the same statement for the smooth ratio multiplier. Equivalently one can apply stationary phase to the free quadratic symbol, whose gradient map is invertible, on the entire compact velocity cutoff. The estimate holds also with one x derivative by applying it to differentiated packets; derivatives of the multiplier cost O(1/t). The sampled norm estimate in the companion transfers this o(1) to the true lattice. The difference between J_t exp(−itH)[m(b)f] and exp(−itA)Ω_A[m(b)f] tends to zero as well. By uniform boundedness extend from compact momentum support to all of W. Thus the limiting operator on the reducing space commutes with the constraint group, and it is a limit of *actual* volume/scalar measurements, not an arbitrarily chosen degeneracy label. This is a constraint-orbit asymptotic, not a measurement at finite cosmological proper time.

Allow these smooth readouts to act on the regular apex preparations. Equivalently work with tests whose (E,θ) wave functions are continuous at E=0 with values in L²((0,θ_*),dθ) and have integrable compact energy support, taking a dense invariant test subspace with smooth coefficients in r=√E. One convenient space is finite sums of smooth functions of (r,θ) on [0,∞)×[0,θ_*], compactly supported in r. It contains the restrictions of the stated regular ambient profiles and their products by smoothed readouts. It is dense in the comparison auxiliary L² and invariant under exp(−itE). The same group average, **without changing its regularization**, now gives

    η_A(h,g)= (1/(4c))∫₀^θ_* conjugate(h(0,θ))g(0,θ) dθ.

Equivalently this is the completion of the physical cyclic subspace generated from one ambient profile with value 1 at the origin by the readouts m. Their endpoint values m(c tanhθ) are dense among continuous angular profiles since this ratio is smooth and one-to-one with bounded inverse on the compact interval; continuous profiles are dense in L². The normalized regular apex state's actual asymptotic slope distribution therefore is

    P(b≤b₀) = artanh(b₀/c)/artanh(a/c),       0≤b₀≤a.

For the source figure, √(8πG)=1, λ_s=1: c=√(3/2), a=1/2 and a/c=1/√6. The median slope is a/(1+√(1−(a/c)²)), strictly above a/2 but below a. Both measured asymptotic velocities vanish at the apex; this reads their *prelimit* ratio by the genuine bounded auxiliary observable. It is not the undefined operation 0/0 on an individual zero-energy classical trajectory. Smooth ambient momentum tests alone have constant threshold profile and would not be invariant under general bounded slope readouts. Conversely C_c^∞ tests separated from the apex have zero threshold form. We do not claim a unique rigging test algebra for a singular energy threshold. Positivity, the constraint identity and adjointness of the specified readouts hold on the stated operationally enlarged space directly from the formula.

## What this settles

The generic Weyl sequence at zero does not give a physical density. Here the exact full-constraint isometry plus the one-sided threshold Jacobian provides one such density, its inner product and a family of concrete relational observables, including for the *illustrated* shallow potential. Different extensions supply potentially different auxiliary embeddings Ω_A; these results do not show the same finite-volume local experiment has identical answers across extensions. The degenerate endpoint subspace is distinct from large-momentum null scattering at steep slopes. Other sectors, physical selection of domain, and the singular point at a=c are not being filled by analogy.

Lean checks the signed volume and wall velocities, the rapidity Jacobian, the shell and physical slope derivative; wave operators, limits and group averaging are analytic.
