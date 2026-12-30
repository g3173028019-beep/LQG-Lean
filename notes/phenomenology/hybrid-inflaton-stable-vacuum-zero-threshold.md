[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual normalized leading hybrid inflaton stable dressed-vacuum sector: quartic zero threshold, quadratic finite-subtraction alternative, and positive prepared rigging

The original uncompressed massive background coefficient a=F_∞^+/4 now has proven actual real essential spectrum and a genuine Airy preparation with ordinary positive reference spectral density at a=0. Its normalized renormalized leading field operator D_lead is the true self-adjoint direct integral over this actual coefficient. The previous unstable balanced pair branch gives fixed-original-probe ordinary absolutely continuous zero rigging on an actual negative spectral region. Here analyze the **stable dressed-vacuum branch near a=0**, where every perturbative oscillator is stable, and derive the exact different threshold exponent and a positive physical normalization of true prepared source densities. The finite low-mode counterterm convention actually changes this exponent. This is not the full noncommuting interacting constraint and does not infer fixed-probe threshold regularity of a from essential spectrum.

## 1. True exact stable vacuum reducing sector of the full-background leading operator

Choose compact symmetric J=[−ξ0,ξ0] entirely inside |ξ|<w_min²/2, where ξ is spectral value of the actual a and w_min>0 is the lowest true nonzero T³ frequency of the original real-mode Fock space. By the just-established real essential spectrum of a this interval and all its interior subintervals carry actual spectral projection. Every original real mode is stable there. For each ξ, use the actual exact operator
```
h_(ξ,m)=w_m N_m+(ξ/w_m) X_m^+,
Ω_m(ξ)=√(w_m²−4ξ²/w_m²).
```
Its genuine positive-frequency squeezed vacuum, with equal squeeze on sine/cos partners, belongs to the original full Fock space: the high squeeze coefficients are O(ξ/w²) uniformly on J and sum of their squares converges in the actual three-dimensional lattice. Denote the full normalized vacuum Ω_ξ, choosing its phase by positive vacuum overlap. The field is norm continuous in ξ on compact J by the uniform product squeeze convergence, and respects the original translation balance.

For the all-nonzero-mode counterterm convention of the proved leading source, the exact ground energy of the full renormalized stable fibre is
```
e_4(ξ)=Σ_m [(Ω_m(ξ)−w_m)/2+ξ²/w_m³]
      =−Σ_m 4ξ⁴/[w_m⁵(Ω_m(ξ)+w_m)²].
```
The latter rationalized identity is exact, and its series converges absolutely uniformly on J. The actual source's original mode counting is retained. For any fixed background vector h in the true spectral band J of a, define the full actual vector V_g h by the spectral direct-integral map h(ξ)↦h(ξ)⊗Ω_ξ. This is an isometry onto a closed reducing subspace of the already proved genuine D_lead, intertwining D_lead there with e_4(a). It is not a frozen coefficient oscillator calculation. All later ground-sector spectral expectations are exact spectral theorem calculations of this actual full-background/Fock vector subspace. The same construction works for the other finite subtraction convention below, differing by a scalar function of actual a.

On J, expansion of each true term and uniform absolutely summable remainder gives
```
e_4(ξ)=−C_4 ξ⁴+O(ξ⁶),  C_4=Σ_m w_m^-7∈(0,∞).
```
Indeed √(1−u)=1−u/2−u²/8+O(u³), u=4ξ²/w_m⁴; its quadratic ξ term cancels the actual logarithmic subtraction. The ξ⁴ term is −ξ⁴/w_m⁷, and remainder bounded by C ξ⁶/w_m^11, summable with all needed derivatives. For ξ>0 the exact derivative of each corrected term is (2ξ/w_m³)(1−w_m/Ω_m)<0, so e_4 is even, strictly negative off zero, and strictly decreasing with |ξ|. Its sole zero on J is a quartic endpoint rather than a regular level.

The later fixed-high-frequency convention subtracts only above W, keeping its specified finite low-modes original normal-order energy. If this W includes any genuine nonzero mode, the exact fibre vacuum energy is
```
e_2(ξ)=e_4(ξ)−C_2 ξ²,
C_2=Σ_(w_m≤W) w_m^-3>0.
```
Then e_2(ξ)=−C_2 ξ²+O(ξ⁴), again even and strictly decreasing with |ξ|. If no low mode is left unsubtracted one recovers e_4. This is a finite, real background-operator counterterm difference, not a change of Fock vacuum eigenvectors or a rephasing of a frozen c-number energy. At ξ near zero it changes the leading threshold order.

## 2. Actual prepared background density induces a singular but controlled zero shell

Use the genuine high-volume/high-oscillator Airy comparison for a established in the preceding note. Select fixed smooth reference probes f,g in that channel with compact angular support away λ(θ)=0, giving continuous matrix spectral density ρ_a(ξ) near zero and a pair with ρ_a(0) nonzero. Let I_N be its actual original source contractions and χ a smooth scalar cutoff supported inside J, equal to one near zero. Then the true original stable-background dressed probes are
```
Ψ_N=V_g χ(a) I_N f,   Φ_N=V_g χ(a) I_N g.
```
For fixed spectral window r_ε of the physical leading energy,
```
〈Ψ_N,r_ε(D_lead)Φ_N〉
 = 〈I_N f, χ(a)^2 r_ε(e_p(a)) I_N g〉, p=4 or 2 .
```
The actual source graph/resolvent comparison of a gives convergence as N→∞ to the reference density integral ∫χ(ξ)^2 ρ_a(ξ) r_ε(e_p(ξ))dξ. For continuous Abel/Gaussian kernels this follows directly. The normalized sharp window also converges by the true reference absence of atoms at its finite preimage endpoints (e_p is strictly monotone in |ξ|), with the earlier spectral projection comparison. No fixed-original-probe density is inferred from these moving actual preparations.

For any actual continuous density ρ near zero on either that reference channel or an independently verified actual a-probe, the pushforward to E=e_p(ξ) on negative E has exact leading density
```
ρ_D(E) ~ [2 ρ_a(0)/(p C_p^(1/p))] |E|^(-1+1/p), E→0^-,
```
C_p=C_4 or C_2. To see this, the two exact roots satisfy |ξ|~(|E|/C_p)^(1/p) and |e_p'(ξ)|~p C_p |ξ|^(p−1), and their individual densities add. The edge at zero is genuine one-sided. In particular the normalized symmetric hard raw window of the actual prepared stable vacuum has
```
(2ε)^-1 ∫_(|e_p(ξ)|≤ε) χ² ρ_a(ξ)dξ
  ~ C_p^(-1/p) ρ_a(0) ε^(-1+1/p).
```
For the all-mode subtraction this diverges as ε^-3/4; the finite-high-subtraction convention with C_2>0 diverges as ε^-1/2. This is a different zero-shell singularity from the regular fixed-source unstable radial channel. The actual stable vacuum is a positive well-defined Hilbert sector and the divergence is a spectral-density threshold property, not a dynamical nonexistence.

## 3. Positive stable threshold form and normalized regulator constants

For r_ε(E)=ε^-1 r(E/ε), let r be any of the usual normalized nonnegative symmetric hard, Abel or Gaussian profiles. Scale ξ=(ε/C_p)^(1/p) z. Since e_p(ξ)=−C_p ξ^p(1+o(1)), on compact z the ratio tends to −z^p. On the cutoff support near zero, |e_p(ξ)|≥c|ξ|^p by the strict analytic expansion; choose χ sufficiently near zero for this uniform two-sided bound. Thus for Abel/Gaussian the rescaled r is bounded by an integrable envelope O(1/(1+|z|^(2p))) (and hard profile has bounded z support). Dominated convergence gives the exact positive renormalized threshold pairing
```
lim_(ε↓0) ε^(1−1/p) lim_(N→∞) 〈Ψ_N,r_ε(D_lead)Φ_N〉
 = C_p^(-1/p) ρ_a(0) J_p(r),
J_p(r)=∫_R r(−z^p) dz .
```
For hard r=1/2·1_|E|≤1 one has J_p=1. For Abel r=1/[π(1+E²)] one obtains J_p=(1/p)csc(π/(2p)) by the elementary beta integral. For Gaussian r=π^-1/2 exp(−E²), J_p=Γ(1/(2p))/(p√π) by the direct substitution z^(2p). Thus one can divide by this explicit fixed regulator factor if one wishes to compare the same chosen positive threshold pairing across these regulators. Such scaling is not the ordinary raw group average; it is a specific stable-threshold physical completion for these actual prepared probes. The reference ρ_a(0) carries its true background Airy fibre normalization ∫dθ /λ(θ), and is positive on the corresponding θ amplitudes.

For any fixed finite family choose N(ε) sufficiently large after each ε so the source spectral pairing error times ε^(1−1/p) tends to zero, giving the same limit on actual original prepared states. This uses the proven true spectral comparison, not an uncontrolled interchange of source scaling and threshold width.

## 4. Actual high-cutoff removal and the physical convention difference

At finite Fock cutoff R with all lower modes included and free spectators, the actual stable vacuum energy e_(4,R) has exactly the same expansion with C_(4,R)=Σ_(w_m≤R)w_m^-7→C_4; Taylor remainder is uniform in R due to absolute w^-11 convergence. The fixed-high-only variant likewise has C_2 fixed once R≥W, and uniform quartic correction. The corresponding true finite-cutoff controlled stable vacuum embeddings V_(g,R) converge strongly on the chosen background spectral band to V_g by uniform high squeeze convergence. For matched prepared probes V_(g,R)χ(a)I_N f and g, the exact spectral pairing is e_(p,R)(a) in the corresponding actual stable sector. In the Airy reference, the same dominated scaled integral proof therefore applies along **any simultaneous** R→∞, ε↓0: C_(p,R)→C_p, uniform remainders and uniform lower bound for the small-|ξ| power hold. A corresponding actual source preparation sequence N=N(R,ε) is selected using the proven fixed-window comparison. We do not claim uniform normalized-window comparison at arbitrary N(ε,R) or on different bare cutoff probes.

This displays a concrete physical effect of renormalization convention on the true normalized leading constraint: changing the finite low-mode counterterm changes the order of its stable vacuum zero-shell threshold, even though the exact all-mode squeezed vacuum eigenvectors and UV convergence remain the same. Moreover a single scalar threshold renormalization cannot simultaneously retain the ordinary nonzero unstable-sector raw densities previously proved and these divergent stable-threshold prepared densities: multiplying by ε^(1−1/p) annihilates the ordinary regular branch while leaving the stable threshold form. A physical selection/sector treatment is therefore necessary if both are retained. This is not a claim that a particular convention is physically favored by the full interacting problem.

## Scope

The actual uncompressed leading UV-renormalized vacuum sector, supported on true a-spectrum near zero, has the described threshold orders and positive prepared physical forms. It uses the original Airy spectral preparations for the actual a, not a fixed-probe AC claim or a frozen scalar background. The full noncommuting subleading interaction may mix the stable vacuum sector and alter the threshold. The original unbounded densitization, unique fully interacting self-adjoint closure and its fixed-probe raw zero rigging are still open. Lean checks the exact oscillator shift rationalization, finite counterterm difference and threshold scaling arithmetic; the actual stable ground map, spectral calculus, asymptotic and regulator integrals are analytical proofs.
