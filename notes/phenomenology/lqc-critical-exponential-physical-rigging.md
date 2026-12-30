[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# λ_s=√6: two distinct physical zero limits and a true scalar-momentum measurement

**What is established.** At the previously unaddressed critical slope a=c of the *original, full*, negative-exponential LQC constraint, its genuine escaping reducing sector has an explicit physical threshold. Finite nonzero null momentum gives a one-sided ordinary rigging, while momentum approaching the apex gives a logarithmically divergent ordinary density, a positive renormalized rigging and a uniform measurable log-momentum label. Neither is deduced by taking a→c in a subcritical fit.

Use the original even-orientation, nonzero-volume constraint in [Ashtekar–Singh, (2.45),(4.22)](https://arxiv.org/pdf/1108.0893) and the exponential of [Cailleteau et al., (3)](https://arxiv.org/pdf/0808.0190). For every self-adjoint realization A, the [previously constructed genuine wave operator](lqc-negative-exponential-rigging-escape-cone.md) Ω_A is isometric and intertwines the entire group on the open comparison wedge W. The construction used only a>0 and compact Fourier subsets of W, then extended by isometry to all of L²(W). Here no uniform Cook bound all the way up to the tangential boundary is assumed. The initial construction followed by the exact spectral representation and a limit of normalizable preparations is what permits evaluation at the critical edge. This is an on-shell result *in this reducing sector*, not the missing same-compact-slab-source cross-extension comparison at a=c.

## The actual density, including its finite part

In the Fourier wedge write s=−ck>0, P=−p>s. At a=c the inequalities v_x>0, v_x+c v_φ<0 are equivalent to exactly these signs. Thus E=P²−s²>0, and the null line P=s is approached **from one side**. Set r=P+s, so r>√E, s=(r−E/r)/2, P=(r+E/r)/2. The full pushed-forward measure in this reducing subspace is exactly

    dk dp = dr dE/(2c r).

Let F,G be arbitrary compact smooth ambient Fourier profiles restricted to W and transported by Ω_A. They need not vanish up to the boundary of W. Define H(r,E)=conj(F(−s/c,−P))G(−s/c,−P) and H₀=conj F(0,0) G(0,0). The original A spectral cross-density is ρ(E)=(2c)^−1∫_{√E}^∞H(r,E)dr/r for E>0 and zero for E<0. For an arbitrary reference momentum r₀>0, E₀=r₀², an explicit expansion is

    ρ(E) = (H₀/(4c)) log(E₀/E)
        +(1/(2c))∫₀∞ [H(r,0)−H₀ 1_{r≤r₀}]dr/r + O(√E).

Indeed each of s,P differs from r/2 by exactly E/(2r) in magnitude. Bounded first derivatives give an integrated replacement error at most C E∫_{√E}∞r^-2 dr=C√E; the omitted subtracted shell trace below √E costs at most C√E because H(r,0)−H₀=O(r). This proves the expansion directly, including for preparations with vanishing trace, without an ordinary density assumption at the threshold.

**Ordinary hard sector.** On the dense test space of such smooth restrictions with F(0,0)=0, an even normalized energy approximate identity gives a genuine limit equal to one half of the one-sided finite trace:

    η_hard(F,G)=(1/(4c))∫₀∞ conj F(−r/(2c),−r/2) G(−r/(2c),−r/2) dr/r.

This includes normalized Gaussian and Poisson (Abel constraint-group) averages. Every compact smooth trace away from r=0 has an ambient tubular lift, so the quotient completion is L²((0,∞),dr/(4c r)). The actual outgoing scalar magnitude is r/2 on this physical sector. Smooth compact data supported strictly *inside* W alone would have zero ordinary threshold trace, which is why the edge-bearing tests were specified.

**Renormalized soft sector.** On generic regular ambient preparations F(0,0)≠0, the same normalized Gaussian/Poisson group average with energy resolution ε>0, divided by log(E₀/ε), tends to H₀/(8c). This is an actual limit, not just upper and lower bounds or a subsequence. The coefficient follows by E=εs, evenness/normalization and the finite log moment; the error from large E is controlled by the compact energy support or the kernel tail. On smooth ambient sources alone the resulting apex form is rank one. The ordinary hard norm survives on the vanishing-apex ideal, but that ideal is null for the soft normalization. We do not combine these two normalization conventions into one automatic physical inner product.

## Resolving the critical apex by a measurement on the original lattice

The original auxiliary scalar translation T_ℓ u(n,φ)=u(n,φ+ℓ) is unitary; it does not generally commute with the potential. Restricted to the escaping image its actual asymptotic limit is

    s-lim_{t→∞} exp(itA) T_ℓ exp(−itA) Ω_A f = Ω_A(exp(iℓp)f).

First take compact Fourier support in W. Translate the actual sampled packet in φ: the log-volume sampling commutes exactly with this translation; the cutoff χ(x/t,(φ+ℓ)/t) changes by O(|ℓ|/t) in sup norms including an x derivative, and free propagation commutes with the translation. The established controlled sampling and comparison give the stated strong limit. The uniform unitary bound and density extend it to all f. This supplies a self-adjoint outgoing scalar momentum P_out on the reducing sector, commuting spectrally with A. Thus the following uses a real measurement operator derived from the original lattice, not an imposed tensor-factor label.

For 0<E<E₀ form the bounded joint spectral observable

    Y = clip_[0,1](2 log(r₀/|P_out|)/log(E₀/E)),

with arbitrary bounded extension outside that energy interval. The denominator is the actual constraint spectral value before taking its zero limit. The record Y distinguishes how fast the physical scalar momentum tends to zero relative to resolving the constraint. Since r/2≤P≤r, replacing |P_out|=P by r in Y changes it by at most 2 log 2/log(E₀/E). In the region √E<r<r₀, H(r,E)=H₀+O(r) uniformly; the r>r₀ contribution is bounded. Now 2 log(r₀/r)/log(E₀/E) sends dr/r to a constant times Lebesgue dy on [0,1], with total mass log(E₀/E)/2. For any bounded continuous m,

    ρ_{F,m(Y)G}(E)/log(E₀/E) → H₀/(4c) ∫₀¹m(y)dy.

For Lipschitz m the error before dividing by log is O(1). In particular the asymptotic distribution of Y for a nonzero regular apex preparation is *uniform*. Taking finite sums of m(Y)Ω_A F enlarges the test space. Its soft group average has Gram form (8c)^−1∫₀¹conj f(y)g(y)dy, where f(y) is the sum of the independently prepared apex amplitudes times their measured profiles. Its completion is L²([0,1],dy/(8c)); continuous readouts on a single preparation with F(0,0)=1 are already dense. Compact energy supports ensure the zero constraint and group invariance directly; the asymptotic observables act by multiplication and have the required adjoints. This is not an undefined evaluation of 0/0 on one exact classical trajectory, and no universal bounce dynamics is asserted.

Lean 4.37.1 targeted leaves: `LQCExponentialCriticalEscapeThreshold.lean` checks the literal critical wedge sign equivalence, its positive energy, full chart and inverse, original Hamiltonian in both momenta, positive Jacobian expression, true momentum versus r bounds, and exact shell-coordinate displacement. `LQCExponentialCriticalApexMeasurement.lean` checks a uniform cumulative error on every finite logarithmic grid for the actual shell coordinates and every bounded positive detector bin. Strong scattering, continuous spectral integrals, limits and completion above are analytic. No other self-adjoint channels, full physical space, or preferred extension are supplied by this construction.
