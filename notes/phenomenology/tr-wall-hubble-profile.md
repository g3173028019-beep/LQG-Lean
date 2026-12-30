[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What the actual Hubble operator measures at de Sitter conformal infinity

This strengthens the probability law in tr-two-bounce-wall-law.md.
The quantity here is the paper's **kinematic commutator**, externally
compressed onto its physical Hilbert space, not a derivative of an
unbounded mean volume. In units ℏ=1, [arXiv:1906.05315v1
§IV.B (iii)](https://arxiv.org/html/1906.05315v1#S4.SS2) gives
```
 H_r=(i/6)[V,V⁻¹ Θβ V⁻¹] = i[N,D]/(4γ√Δ),
 D=N⁻¹ [Θβ/(12πG)] N⁻¹, V=4αN.
```
We use true rescaled spectral profiles F, their Fourier transforms Φ as
in the preceding note, time sign exp(+iku), and H_ds=1/[(1+γ²)√Δ].
At a fixed u≠0 the Hubble rate converges in mean square to
```
 −sgn(u) cosh u [(1+γ²)−γ²sinh²u]/[√Δ(1+γ²cosh²u)²].
```
In particular both bounces have H_r→0. On the finer time scale
u=v/√K the limit of the true prepared state is not generally a
sharply determined Hubble rate: its two outcomes are ±H_ds. The positive
probability is w(v)=(2π)^−1∫_v^∞ |Φ(s)|²ds, the negative probability
is 1−w(v). Thus at u=0 for real F the limiting mean vanishes whereas
the variance is H_ds², even though the bounded matter density goes to
zero in mean square. A zero mean is not evidence for a Minkowski
transition. As v increases the expanding branch weight decreases and
the contracting branch weight increases. This is a result for the
spectral law of the **compressed Hubble operator itself**, not only the
POVM obtained by measuring a kinematical observable on a constrained
state. It does not assert that some finite-K cosmological observation
returns exactly two eigenvalues.

## Why the compression and the two signs are legitimate

Each band of D tends to d_r, with d_±1=γ², d_±2=−(1+γ²)/4;
the diagonal is (1−3γ²)/2. In fact the ratio of its off-diagonal
coefficient to d_r is (2n+r)/(2√(n(n+r))), so the correction is
O(n⁻²) for n>|r|, with finitely many harmless boundary rows.
The commutator has band coefficients −ir times those of D, not
+ir. On a lattice carrier exp(inθ), i[N,D] therefore acts by −d'(θ),
where d=sin²θ−γ²(1−cosθ)². Each localized angular outgoing wave
exp(iσkz) has lattice carrier θ=−2σ b (the nonstationary half of the
cosine kernel contributes vanishing norm). Hence it measures
σ d'(2b)/(4γ√Δ), not the same Hubble rate for both phase signs.
At b_*=π/2+atanγ this number is σH_ds; at b(|u|) only σ=−sgn(u)
is present. The angular cutoff packets from the two-bounce proof allow
this statement directly in norm: express an angular packet and its
mirror on the full periodic interval, retain its correct Fourier
frequency sign, discarding the opposite sign by the established
nonstationary-phase estimate. Restricting to positive n then turns
shifts into the indicated smooth multipliers near b or its mirror;
the physical angular transform uses |D_b|^(1/2) and the smooth
cutoff commutator is bounded. The compact band remainders disappear
since n→∞ in probability. Thus for each compact X piece the two
packets are actual approximate Hubble eigenvectors. Exhaust X as
before, including both branches. Their norms sum in quadrature to one.

One must *not* conclude the spectrum of a compression by naively
taking moments of the uncompressed operator. Here there is an actual
asymptotic intertwining map. For fixed v let T_K(v) send any profile
F∈L²(R) to the old normalized positive k-space rescaling, projected to
k>0 and evolved with exp(ikv/√K). It is a contraction, asymptotically
isometric on each fixed F because its lower-profile cutoff is
q>−E√K. Let S_v be the self-adjoint involution on profile space that
in the Φ Fourier picture multiplies by sgn(s−v). Then
```
 ||H_r T_K(v)F − H_ds T_K(v)S_v F||_kin → 0.                  (1)
```
Indeed the strong action on each compact X interval just proved gives
the limiting squared norm H_ds²||F||². By polarization the mixed pair
with any T_K(v)G tends to H_ds⟨G,S_v F⟩: the two branch norms are
exactly the two half-line integrals. Use smooth compact F,G first.
The norm identity, uniform boundedness and density extend these
claims to L², allowing G=S_v F even though its Fourier transform
may jump at s=v. Expanding the squared difference now proves (1).
As the image of T_K lies in the true positive spectral subspace,
applying Πβ to (1) gives the same limit for ΠβH_rΠβ. Iterating (1)
and using polynomial approximation establishes the complete spectral
law of the bounded *physical* Hubble observable as claimed.

For each bounded continuous volume test g, the very same argument,
using the mixed and squared limits from tr-two-bounce-wall-law.md,
gives
```
 ||g(N/K^(3/2)) T_K(v)F − T_K(v) M_g F||_kin → 0,
 (M_g F)^∧(s)=g(C/|s−v|) Φ(s), C=E(1+γ²)/(2γ).
```
Thus in this limit bounded volume tests and Hubble tests commute
on the prepared sector, in either order and also after physical
compression. Their **joint** law is the pushforward of
|Φ(s)|² ds/(2π) under
```
 s ↦ ( C/|s−v| , H_ds sgn(s−v) ).
```
It determines, for instance, separately the expanding and contracting
large-volume tails, not just a mean and an unsigned volume distribution.
This is an asymptotic measurement statement; it is not an exact
commutation identity of the finite-K physical operators. No claim that
other gravitational observables, perturbations, or finite-proper-time
measurements make this transition is intended.

Analytic proof on the actual normalized mLQC-I spectral subspace.
Stock Lean leaf ThiemannWallHubbleReadout covers the signed five-band
commutator, its root-normalization defect, the exact wall coefficient
and the physical two-point law mean/variance. The continuum convergence
and the Hilbert-space functional calculus are not marked kernel-checked.
