[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Entire regular physical-band asymptotic decoupling of the actual all-mode Gowdy interaction

Use the original scheme-A full hybrid constraint K=K_S of the canonical note plus the established weighted physical graph estimate in scheme-a-gowdy-physical-energy-localization.md. In contrast to the preceding explicitly constructed wave channels, this result applies to every absolutely continuous vector of the true coupled operator on a compact negative regular shell, without scattering completeness. It gives asymptotically exact finite-clock-window inhomogeneous propagation under the genuine full free comparison, and controls the surviving question of asymptotic completeness.

## 1. Compactness at finite volume is an actual constraint-energy property

At fixed S≠0, let P=1_I(K), I compact real (we will take I<0 for the clock construction), and let E_n denote the projector to volume site n, viewed also as a map to the full Fock fibre. The established uniform estimate
|| (n+1)^(-1/3) H0 f ||_(volume×Fock) ≤ C(||Kf||+||f||)
implies H0 E_n P is bounded for each n. The original H0 has compact resolvent on the balanced full Fock space: a finite energy threshold allows only finitely many mode pairs and finitely many integer occupation arrays, since a mode of index m costs at least m per quantum. Thus (H0+1)^(-1) is compact, and E_n P=(H0+1)^(-1)(H0+1)E_n P is compact for every n. The same holds for E_n K P because K P is bounded and E_n K P=E_n P K P. It follows already that any finite-volume local readout has probability tending to zero along the actual evolution of absolutely continuous states on this band (and Cesàro mean for continuous states), even if their number of accessible Fock occupations increases with volume.

The stronger local energy result does not require H0² or products of H0 and Hint. Write F_n=A_n H0+B_n Hint, the exact stable onsite oscillator. Pick d_n so F_n+d_n≥1. Both H0(F_n+d_n)^(-1) and Hint(F_n+d_n)^(-1) are bounded by the true fibre graph equivalence. The exact K row gives the identity of bounded maps from the band:
```
(F_n+d_n) E_n P = E_n K P-a_n E_(n+1)P-a_(n-1) E_(n-1)P
                    +(d_n-c_S) E_n P.
```
Every right-hand term is compact from the previous paragraph. Hence H0 E_n P and Hint E_n P are compact, not just bounded. This uses the actual noncommuting coupled onsite eigenoperator rather than a product-domain estimate.

## 2. Full original interaction is compact on every finite constraint-energy band

Let V=diag(B_n Hint), the true pair interaction part. On the full D(K) the weighted estimate and exact relative H0 bound yield
```
||1_{n>N} V f|| ≤ C (N+1)^(-1/3)(||Kf||+||f||).
```
Indeed B_n=O((n+1)^(-2/3)), each ||Hint f_n||≤C(||H0f_n||+||f_n||), and one factor (n+1)^(-1/3) is controlled by the graph estimate. This establishes a bounded V on the K graph domain by closure of the direct sum, not by discarding its high-frequency creation term. On P H the tail is O((N+1)^(-1/3)) in operator norm. The finite n part V 1_{n≤N}P is compact by §1. Therefore V P is compact on the true spectral band. The same argument applies to H0 E_n P and finite-volume bounded observables. It does not assert global V(K−i)^(-1) compact (the local row then contains a noncompact identity term).

Let K_free be the original constraint with only the Fock pair interaction removed, keeping exactly the same source geometry hopping, c_S and volume-dependent A_n H0. It is self-adjoint on its graph closure: decompose original Fock occupation channels, each a real scalar Jacobi with same positive linear growth and Carleman divergence; their orthogonal direct sum has finite occupation×finite-volume as core by graph density. On the original coupled graph core K_free=K−V. Since V is K-graph bounded and K_free closed, closure gives D(K)⊂D(K_free) and this identity on D(K). No assertion of their domains being equal is needed.

## 3. Compact difference of actual smooth physical clock generators

For real t the exact Duhamel formula on the compact band is
```
(e^-itK−e^-itK_free)P = -i ∫_0^t e^-i(t-s)K_free V e^-isK P ds.
```
Just differentiate the original unitary product on P H, which is in D(K)⊂D(K_free) with K_free graph-continuous evolution. The integrand is norm-continuous compact: V e^-isK P=(V P)e^-isK, where V P is compact; strongly continuous bounded unitaries and their adjoints vary norm-continuously when multiplied on the appropriate side by compact operators (approximate compact maps by finite rank). The resulting difference is compact, with norm at most |t| ||V P||. For every f∈C_c∞(R), its Fourier representation, ∫|t||fhat(t)|<∞ thus proves (f(K)−f(K_free))P compact. This argument does not assume equality of spectral subspaces or use a relative trace-class perturbation theorem.

Choose now I=[−E2,−E1] with E1>0 and a slightly larger compact negative I'. Let Φ∈C_c∞(R) real, agreeing with √(-2γ² E) on an open neighborhood of I'; choose g∈C_c∞ supported in I', 0≤g≤1, g=1 on I. Then the preceding result gives two compact operators on P H:
```
A=(Φ(K)−Φ(K_free))P,    B=(g(K)−g(K_free))P.
```
The actual physical generator on P H is Φ(K), via the exact regular coarea/flux rigging. Φ(K_free) coincides with its true free positive-frequency generator on I'. The source comparison retains every Fock mode and the actual triad dependence; only V is explicitly dropped in this asymptotic comparison.

## 4. Actual all-mode propagation: every AC band state asymptotically obeys the free clock on finite windows

Let ψ∈P H be an absolutely continuous K-state, normalized, and ψ_T=exp(-i T Φ(K))ψ its exact interacting physical evolution. Since Φ is strictly monotonic with nonzero derivative on I, its spectral measures are absolutely continuous as well (change variable on I), so ψ_T⇀0 as |T|→∞ by the Riemann–Lebesgue lemma; use polarization for each fixed test vector. Compact A,B imply
```
||(Φ(K)−Φ(K_free))ψ_T||→0,
||(1−g(K_free))ψ_T||→0.
```
The second equation says the same state is, asymptotically, in the true free *negative* spectral sector near its physical regular band: in particular ||(1−1_{I'}(K_free))ψ_T||→0. It is not a projection onto the Fock vacuum.

Now for every fixed L>0 the bounded-generator Duhamel formula and the compactness just proved give
```
lim_(|T|→∞) sup_(|s|≤L)
  || exp(-i s Φ(K))ψ_T − exp(-i s Φ(K_free))ψ_T || =0.
```
Indeed the integrand norm is ||A ψ_(T+u)|| uniformly on |u|≤L, which tends to zero since Aψ_t→0 as |t|→∞. One can replace the comparison by exp(-i s sqrt(-2γ²K_free))1_{I'}(K_free)ψ_T, with additional norm error tending to zero from the second spectral estimate. Thus every exact AC physical state has true full inhomogeneous asymptotic finite-clock-window dynamics equal, in norm, to those of the physical free comparison at the same evolving geometry/occupation state. All bounded joint volume/Fock effects agree uniformly on each fixed such window. In particular the full occupation-number probabilities change by o(1) over bounded clock increments, because K_free and Φ(K_free) preserve all occupation projectors. This goes beyond constructing one incoming/outgoing class, yet does not claim eventual convergence of the individual occupations over a growing interval.

For an arbitrary continuous (including singular continuous) K-state on I, the same statements hold in time-averaged squared norm. The clock spectrum remains continuous since Φ is injective; by the compact-operator RAGE theorem, (2T)^-1∫_|t|≤T ||Aψ_t||²dt→0 and likewise B and V P. Duhamel plus Cauchy–Schwarz on the finite window and Fubini bounds the time average of the squared supremum over |s|≤L by L times the squared-norm integral over |u|≤L, which vanishes by the compact RAGE average. No result about a residual point-spectrum component is inferred.

## Scope

This is a true positive asymptotic dynamical result on the entire continuous physical band, with finite-volume escape and all-mode interaction decay. It requires no assumption that the Cook channels exhaust K's AC space. Infinite clock-time scattering completeness and possible bound/singular sectors remain separate: compactness supplies no integrable global-in-time estimate or occupation convergence by itself. The degenerate zero-frequency clock is excluded here because the regular band lies strictly below zero; its separate selected flux-rigging was constructed in scheme-a-gowdy-flux-threshold-rigging.md. The relation to standard volume-time proper-time evolution is still not assumed.

Lean boundary: SchemeAGowdyPhysicalAsymptoticDecoupling.lean checks the original exact row, free/interacting difference, inverse cube-root scaling and elementary tail estimates. Full Fock graph compactness, functional calculus, direct integral and RAGE/Duhamel arguments are analytic proofs.
