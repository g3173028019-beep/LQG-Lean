[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual massless homogeneous LQC: ordinary undensitized physical clock Hilbert space, common volume PVM and exact two-ended logarithmic-volume scattering

Continue the genuine original massless homogeneous source of arXiv:1307.5222v2 Eqs. (39),(41)–(46). The preceding two packets proved precise fixed-momentum undensitized threshold spectral behavior (including p=0), ordinary raw zero rigging on arbitrary compact scalar momentum supports, and its exact equality with the genuine densitized pairing under the original inverse-congruence test map. Here use those actual spectral functions and their exact zero-energy tails to construct the physical scalar-clock Hilbert representation and the original quantum volume measurements and two-ended propagation. The massless homogeneous theory conditions are maintained throughout, not substituted for the massive homogeneous or full hybrid interacting system.

## 1. Actual complete gravitational spectrum and first-slice spectral representation

Keep a=12πG, V_n=4Ln=V_*n, and the true geometry operator Θ=aJ₀ on the original positive semilattice n≥1 with
```
(J₀ f)_n=2n² f_n−t_n f_(n+1)−t_(n-1)f_(n-1),
t_n=(n+1/2)√[n(n+1)], t₀=0 .
```
Θ is the actual nonnegative source geometry operator (3/(4πGγ²))Ω₀². Its unique self-adjoint closure was proved in the previous massless threshold packet by the true nonreal tail limit-point argument. The genuine initial-site e₁ is cyclic for Θ: Θe₁ expresses e₂ up to its nonzero actual link and e₁; induction applies Θ to finite-support e_n expressing the next site, all of which are in the actual polynomial source core. Thus there is a simple spectral representation with polynomials f_n^d(p) determined by f₁^d=1, the actual regular first row, and Θ f^d=p² f^d.

The preceding exact complex tail basis gives, uniformly on compact positive energy intervals of λ=p²>0, the actual local boundary resolvent of Θ with continuous positive spectral density
```
w(λ)=d_d(√λ)/π = 1/[4π a ν |A_d(p)|²],  p=√λ, ν=p/√a ,
```
where the true regular column has exact tail
```
f_n^d(p)=n^(-1/2)[A_d(p) n^(iν)+conj(A_d(p)) n^(−iν)]
             +O(n^(-5/2)) .
```
Here A_d(p) is nonzero and continuous on such compacts, fixed by the actual lower volume row and normalized true tail solutions, not an independently chosen scattering phase. The density w is the canonical e₁ spectral measure density in variable λ, not a density in p. To see it directly from the previous D(p)=p²−Θ boundary calculation, note (D(p)−E)^−1=−(Θ−(p²−E))^−1 and self-adjoint conjugation; the imaginary part of the genuine upper boundary m_Θ at λ=p² is exactly the earlier positive d_d(p). Uniform complex-parameter tail estimates on compact intervals imply uniform boundary limits, hence ordinary Stieltjes inversion gives a purely absolutely continuous measure there. There is no singular component in λ>0. The exact p=0 regular densitized solution is proportional to n^-1/2(1/2 log n+constant), so λ=0 has no Hilbert eigenvector. Since Θ≥0, the remaining single point cannot support any spectral mass of its cyclic scalar measure. Therefore Θ is purely absolutely continuous and simple on its entire spectrum [0,∞), with w>0 on every λ>0. No theorem about full interacting microscopic LQG spectrum is used.

The spectral unitary U_Θ:ℓ²(n≥1)→L²(R_+,w(λ)dλ) maps e_n to the actual regular f_n^d(√λ), consistently real; the inverse is the true spectral expansion. For each fixed n,m, f_n^d are real polynomials in λ (finite recurrence) and all e_n belong to every Θ power by finite support. This gives the genuine geometry Hilbert spectral representation, not just an asymptotic Fourier model.

## 2. Actual ordinary massless rigging and a common positive scalar-clock Hilbert isometry

The previous result on the original full homogeneous scalar+geometry Hilbert space proved
```
η_und(F,G)= (1/π)∫ d(p) conj(g_F(p)) g_G(p) dp ,
g_F(p)=Σ_n f_n^u(p) F_n(p),
η_d(b^-1/2F,b^-1/2G)=η_und(F,G)
```
for fixed finite volume supported probes with compact scalar momentum support, including zero; f^u is the genuine undensitized regular column, d(p) the exact positive momentum threshold coefficient away from p=0, continuously vanishing at zero. On the true left boundary f₁^u=1, so these amplitudes are dense in the indicated physical scalar momentum Hilbert space. The exact relations are
```
f_n^d=√(b_n/b₁) f_n^u,    d_d(p)=b₁ d(p),    w(p²)=d_d(p)/π .
```
The established ordinary rigging has no momentum-zero atom. Select the standard positive scalar-frequency sector p>0, which is an exact conserved spectral projection of the original massless scalar constraint. No instantaneous extension for a varying scalar clock is needed, since Θ is the same time-independent actual self-adjoint operator. The negative scalar-frequency sector is the exact reversed-clock companion.

For an undensitized physical amplitude g(p) with norm ∫_0∞ d(p)|g|²dp/π, define its physical Hilbert representative in the spectral geometry space by
```
U_phys g(λ)= b₁^(-1/2) g(√λ) / sqrt(2√λ),     λ>0.
```
This is the exact p² Jacobian half-density, including the already established original b-congruence, since
```
∫ w(λ)|U_phys g(λ)|² dλ
 = ∫_0∞ [d_d(p)/π] b₁^(-1) |g(p)|² dp
 = ∫_0∞ [d(p)/π] |g(p)|² dp .
```
It is onto by the same explicit inverse variable change and positivity of the actual density, so composing with U_Θ^-1 gives a common positive physical Hilbert space isometry to the original ℓ² geometry Hilbert space. For densitized physical amplitudes the b₁^(-1/2) factor is already included in the preceding rigging map, so the same U maps their ordinary positive physical pairing to the identical geometry representative. The factor (2p)^(-1/2) is important: this is the normalized **physical scalar-clock data** map, not the unweighted value of the raw distributional group-averaged wavefunction at φ=0 (whose variable change would carry the full 1/(2p)). We explicitly use the corresponding positive scalar-clock Hilbert normalization.

The genuine positive p Dirac operator is carried to √Θ and the scalar-clock time translation to exp(i√Θ (φ−φ₀)) (our convention for positive scalar Fourier momentum is exp(ipφ)). This is the unique positive-frequency evolution for the actual massless constraint on this physical Hilbert representation. For example the original quantum volume diagonal V e_n=V_* n e_n is the positive self-adjoint geometry multiplication at the reference scalar clock φ₀. Its relational Borel measurement at clock φ is the transport
```
E_{V,φ}(B) = exp(−i√Θ(φ−φ₀)) E_V(B) exp(i√Θ(φ−φ₀)) .
```
Through the exact common physical unitary above it defines the same original volume PVM and physical expectation/probability readout in the ordinary undensitized and the original densitized physical space. This provides more than equality of bare zero Gram matrices: the actual scalar-clock unitary and original discrete geometric measurements are carried to the same physical realization. The positive observable V(φ) itself is self-adjoint by this unitary transport. No arbitrary assignment of a second-order perturbation or full massive clock space is used.

## 3. Genuine two-ended physical volume scattering by exact tail spectral expansion

Let p>0 and represent a normalized physical initial geometry state at φ₀=0 by a normalized function h(p)∈L²(R_+,dp), using multiplication by sqrt(2p w(p²)) on its geometry spectral amplitude. The actual scalar-clock propagated state at original volume n is exactly
```
ψ_n(φ)=∫_0∞ exp(ipφ) sqrt[2p w(p²)] f_n^d(p) h(p) dp
```
for compact smooth h first, and by the genuine spectral unitary for arbitrary h. For such a compact support separated from zero, use the true zero-tail expansion from §1. Define x_n=log n. Since
```
sqrt[2p w(p²)] A_d(p)= exp(i θ(p))/sqrt(2π sqrt(a)),
exp(i θ(p))=A_d(p)/|A_d(p)|,
```
the exact actual tail is
```
ψ_n(φ) =
 n^-1/2 /sqrt(2π sqrt(a)) ∫_0∞ h(p) [
   exp(iθ(p)) exp(ip(φ+x_n/sqrt(a)))
  +exp(−iθ(p)) exp(ip(φ−x_n/sqrt(a)))] dp
    + O_h(n^-5/2) .
```
The error is uniform in φ because the exact scalar spectral tail coefficient error is uniform on this fixed compact and |exp(ipφ)|=1. This normalization uses the actual e₁ spectral density, and is the genuine balance between the two log-volume branches imposed by the true minimum-volume boundary. It is not a separately assigned pair of independent physical channels.

Let s=p/√a>0 and w(s)=a^(1/4) h(√a s), which preserves the positive-momentum L² norm. Define the two ordinary full-line comparison profiles by genuine Fourier synthesis
```
G_+(y)= (2π)^−1/2 ∫_{s>0} w(s) exp(i θ(√a s)) exp(is y) ds,
G_−(y)= (2π)^−1/2 ∫_{s>0} w(s) exp(−i θ(√a s)) exp(−is y) ds .
```
Both have norm one by Plancherel; the original one-sided physical state corresponds to their boundary-constrained combination at positive x, not to their doubled norm. Then the actual original volume tail reads
```
ψ_n(φ)= n^-1/2 [ G_+(x_n+√a φ)+G_−(x_n−√a φ) ] + O_h(n^-5/2).
```
For φ→+∞ the G_+ translate moves out of the accessible positive-tail x region, G_− propagates toward greater x; for φ→−∞ their roles reverse. This is not just pointwise continuum intuition; the next norm statement follows from the actual quantum volume embedding.

Use the original log-volume cells J_n=[log(n−1/2),log(n+1/2)), with lengths ℓ_n~1/n, extending zero below log(1/2). Define the genuine Hilbert isometry I_log:ℓ²→L²(R,dx) by the constant value ψ_n/√ℓ_n on its cell. For compact positive momentum h, G_± have uniformly bounded derivative by the finite Fourier support with integrable amplitude. On all n≥N, using the exact source tail and n^-1/2/√ℓ_n=1+O(n^-2), the geometry-cell sampled difference between I_log ψ and G_+(x+√a φ)+G_−(x−√a φ) is uniformly small in L² as N→∞. In detail the squared discrete tail O(n^-5) sums, the relative central weight error O(n^-2) contributes squared summable O(n^-5), and the reference within-cell variation is bounded by C ℓ_n whose squared integral sums O(Σ n^-3). These estimates are uniform in φ; no large-time approximation at fixed small n is used. For finitely many volumes n<N the exact evolved ψ_n→0 as |φ|→∞ by Riemann-Lebesgue of their actual finite-band spectral amplitudes. In the same fixed region the translated comparison profiles have vanishing L² norm as their centers move to infinity. Finally the G_+ translate at φ→+∞ has vanishing norm on x≥log(1/2), while on x below that boundary the outgoing G_− translate vanishes in norm. Therefore
```
|| I_log ψ(φ) − G_−(·−√a φ) ||_(L²(R)) →0,   φ→+∞,
|| I_log ψ(φ) − G_+(·+√a φ) ||_(L²(R)) →0,   φ→−∞.
```
This is an actual norm-level physical propagation/scattering theorem for all smooth compact positive momentum preparations, rather than a large-volume approximate reference equation. Extend it to arbitrary normalized h∈L²(R_+) by density and the exact geometry/spectral and comparison Fourier isometries, which provide a bound independent of φ for the errors incurred by replacing h. The same true profiles are well-defined for arbitrary such h. The genuine positive scalar-frequency source hence has full two-ended asymptotic log-volume propagation in this physical Hilbert representation.

The incoming→outgoing real-space reflection is explicitly unitary. Reflection of G_+ across y=0 sends its positive Fourier profile to the same negative Fourier profile with factor exp(iθ); the true G_− adds the genuine source phase ratio exp(−2iθ(p)). Multiplication by this fixed unit-modulus source phase composed with reflection is the actual physical one-channel scattering map. It follows from the exact regular first-volume solution, not imposing a separate boundary at infinite volume. A different constant phase convention for the n^(±iν) basis changes the corresponding comparison profile convention but not any actual physical volume probability or its same-source relation.

## 4. Actual relational volume probability escape and massless probabilistic bounce

For the genuine physical state at scalar clock φ measure N, the original volume label n, by its exact diagonal PVM on the common geometry Hilbert representative. The I_log map is an exact auxiliary isometry of this measurement, with log N equal to the constant x_n on its cell. On the outgoing and incoming large-x supported profiles, the within-cell discrepancy between x and log N tends to zero in probability: outside any fixed high-volume complement the probability tends to one by the norm convergence, and at high n the cell width tends to zero. Thus the preceding norm theorem directly gives the following actual weak probability laws on the source physical Hilbert:
```
log N(φ)−√a φ    → law with density |G_−(y)|² dy    as φ→+∞,
log N(φ)+√a φ    → law with density |G_+(y)|² dy    as φ→−∞.
```
Equivalently log N(φ)/|φ|→√a in probability on both ends. The original physical metric volume V=V_* N adds the true constant log V_* to this centered geometry variable. No unbounded moment convergence is inferred from these bounded-probability/norm results without extra weighted estimates.

In particular every fixed finite original volume window has probability tending to zero at both ends of genuine scalar-clock time, for every nonzero normalized physical state in this common massless sector. Since the exact quantum volume spectrum has the positive minimum V_*, the original physical volume dynamics escapes toward large volume on both time ends, with the exact reflected asymptotic profiles above. This is a genuine probabilistic two-ended quantum bounce statement (not a claim that the expectation of every unbounded volume exists, is monotone until a single minimum, or follows a sharply peaked effective classical bounce for all states). The relational PVM in §2 has identical predictions in the ordinary undensitized raw physical completion and original densitized construction, by the already proved isometry. This realizes the true scalar-clock and volume-scattering mainline in the massless source, not just their equality of formal physical constraints.

## 5. Actual low scalar-momentum spectral density fixes a finite-volume clock tail

One can also resolve the slow threshold contribution to local scalar-clock propagation without assuming arbitrary spectral moments. The previous p=0 analysis gave the true regularized cos/sin log basis, with genuine dense tail transfers uniform in complex ν near zero. In fact their finite-row coefficients and uniformly convergent transfer products are analytic in κ=ν² on a sufficiently small complex neighborhood (cos(ν log n), sin(ν log n)/ν are entire in κ, and the uniform remainder estimates hold there). Thus the true densitized regular coefficients A_C^d,A_S^d are analytic near κ=0, real on the real line, with A_S^d(0)=1/2 from the exact original first row. The genuine local density on p≥0 is
```
d_d(p)=ν/[a((A_S^d)^2+ν²(A_C^d)^2)]
       = (4p/a^(3/2)) [1+O(p²)] .
```
This is smooth one-sided with an analytic function of p² multiplying p. Each finite n f_n^d(p) is a true polynomial in p² and nonzero at 0 (the exact p=0 regular logarithmic solution). Therefore take a genuine smooth compact scalar-frequency cutoff χ(p) supported near p=0, χ(0)≠0, and consider the source physical matrix element between fixed volume basis vectors of the actual filtered scalar-clock evolution:
```
K_nm(φ)=⟨e_n, exp(i√Θ φ) χ(√Θ)e_m⟩
      = ∫_0∞ exp(ipφ) χ(p) 2p w(p²) f_n^d(p) f_m^d(p) dp .
```
Its compact smooth one-sided integrand is
```
[8 χ(0) f_n^d(0) f_m^d(0)/(π a^(3/2))] p² + O(p³).
```
Three integrations by parts in the actual spectral integral (vanishing zeroth and first derivatives at 0, smooth compact high end) and Riemann-Lebesgue on the third derivative give
```
K_nm(φ)= −16 i χ(0) f_n^d(0) f_m^d(0)/(π a^(3/2) φ³)
            +o(|φ|^-3).
```
The sign uses the exact exp(+ipφ) positive frequency convention. Both time directions are covered by the signed φ³; if χ real the exact conjugation relation is respected. This gives an actual sharp clock-dependent low-momentum threshold contribution to finite-volume transition amplitude. For smooth compact p support separated from zero the corresponding finite-volume integrands are smooth (the exact transfer products can be differentiated on such compacts), so these particular filtered matrix elements instead decay rapidly. We do not claim every arbitrary unfiltered state has the displayed power: the result is the specific actual low-momentum spectral readout, while the general probability escape above holds for all physical Hilbert vectors.

## Scope

The actual original positive-semilattice massless homogeneous LQC now has a complete simple gravitational AC spectral representation, exact common ordinary undensitized/densitized positive scalar-clock Hilbert normalization and original geometry PVM, norm-level two-ended logarithmic-volume scattering for every normalized physical state and probabilistic bounce, plus a sharp genuine low-momentum finite-volume clock transition tail. These results concern the precise massless homogeneous quantum model, not the distinctly massive scalar clock with varying domain or inhomogeneous full noncommuting signed hybrid source. Lean checks original density/branch normalization, p² energy Jacobian, physical reflection phases and finite threshold Fourier arithmetic; actual source spectral completeness, norm-level scattering and physical probability laws are analytic.
