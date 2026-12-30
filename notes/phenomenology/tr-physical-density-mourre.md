[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual positive-frequency matter-density measurement has no singular continuous spectrum

For the original [Assanioussi–Dapor–Liegener–Pawłowski, arXiv:1906.05315v1, §IV.B](https://arxiv.org/html/1906.05315v1#S4.SS2) density ordering, let `Tβ=Πβ N⁻¹[Θβ/(12πG)]N⁻¹ Πβ` restricted to its positive gravitational space. The physical density is `ρc Tβ/4`. Earlier trace-class comparison identifies its *absolutely continuous portion* and its trace-summable negative eigenvalues but cannot exclude a third, singular continuous kind of measurement distribution. We now exclude that third part for **the physical compression itself**, for each γ>0 and separated β:
```
 σ_sc(Tβ)=∅.
 On every closed interval inside (0,Q), Q=1/(1+γ²), there are at most
 finitely many embedded eigenvalues, counting multiplicities.
```
Thus each state's density-measurement law is an absolutely continuous density on the closed band plus countably many atoms. The ac multiplicity is exactly two in the open band; negative atoms remain possible and are certified at the previously documented γ,β. Possible in-band atoms are locally finite and may accumulate only at the thresholds; (for example) **their complete absence and a possible zero eigenspace are not established here**. The spectral upper endpoint cannot be an eigenvalue by the discrete square form. This result is stronger than the separate [purely a.c. kinematic stencil](tr-elliptic-kinematic-density.md), which could not be carried across a projection by fiat.

## The missing model-specific smoothness: localizing the genuinely forbidden tower

Work on the unweighted normalized cosine-angle Hilbert space of b∈(π/2,π), equivalently the even reflected circle, including its constant ket for convenience. Let P be the physical positive projector, R the genuine negative gravity tower projection, P₀ the constant: `P+R+P₀=I`. Write `d(b)=sin²(2b)−γ²(1−cos(2b))²`, its positive and negative parts d₊,d₋, and `b*=π/2+atan γ`. The actual profile Π⁻ mode of normalized negative order ν is the fixed normalization times `|D_b|^(1/2)Bν`, with
```
 Bν(b_in(x))=ν^(-1/2) cos(νx),       b_in(x)=π/2+atan(γ sin x), 0≤x≤π/2,
 Bν(b_out(z))=ν^(-1/2)cos(πν/2)exp(−νz),
 b_out(z)=π/2+atan(γ cosh z),         z≥0,  ν=a+2j>0.
```
These are the original Bessel modes, including the nonlocal half-derivative normalization. For every smooth χ compactly supported in the exterior open arc (b*,π) and integer m≥0,
```
 χ R : L² → H^m is Hilbert–Schmidt.                             (1)
```
To prove this, take a slightly larger cutoff η=1 around supp χ but still supported strictly inside the exterior arc, and include the reflections. The contribution `χ |D|^(1/2) ηBν` is O_m(ν^(m+2) exp(−cν)) in H^m by ordinary differentiated bounds on this compact arc away from both ends. The off-diagonal periodic kernel of `χ |D|^(1/2)(1−η)` is smooth with all output/input derivatives uniformly bounded (e.g. use arbitrarily high finite differences of the Fourier multiplier |l|^(1/2) on disjoint arcs). Integrate that smooth kernel against Bν. On the inner chart, for each derivative in the output b, the resulting smooth multiplier in x contains b_in′(x). In the first integration by parts of cos(νx), the endpoint terms vanish because sin(0)=0 and b_in′(π/2)=0. One more integration gives O_m(ν⁻²). On the outer chart use b_out′(z)≤Cz and the Laplace factor exp(−νz), again O_m(ν⁻²). Including ν^(-1/2) gives `||χ |D|^(1/2) Bν||_(H^m)=O_m(ν^-5/2)` at high ν. The finitely many small positive ν have smooth exterior localization. Since these actual normalized columns are orthonormal in the original unweighted representation and Σν^-5<∞, summation proves (1). The scalar constant action of |D|^(1/2) vanishes. In particular this is much stronger away from the wall than a bare compactness or an estimate just on raw Bν.

## Local transport and all hypotheses of the commutator theorem

Extend the physical T by zero on R+P₀, so T=PDP with D the genuine kinematic bounded operator (zero on the extra constant). In the cosine circle, `D=M_d+K₂`, where K₂ maps H^s→H^(s+2) for every real s: the true band defects are O(n^-2), shifts have fixed width, and the finitely many boundary rows/constant are smooth finite rank. From the [two forbidden-weight estimates](tr-density-negative-spectrum.md), `sqrt(d₋)P` and `sqrt(d₊)(R+P₀)` are Hilbert–Schmidt. It follows that
```
                         T−M_(d₊) is compact.                 (2)
```
Indeed PM_(d₋)P is trace class, PM_(d₊)P−M_(d₊) compact by inserting I−P on either side, and PK₂P compact. This comparison on the common angular Hilbert space is used only to localize spectral cutoffs modulo compact errors, not to infer singular spectra.

Fix any closed energy window strictly inside (0,Q), enlarge it slightly within that interval. Its preimage under d₊ lies on two interior exterior arcs away from all endpoints and from the turning maximum. Choose χ smooth, 0≤χ≤1, compact in those arcs and equal to one on the enlarged preimage. Let `a=−χ ∂b d`, `A=(a D_b+D_b a)/2`, D_b=−i∂b. The vector field and half-density transport are smooth on the compact reflected circle; extend a with opposite reflected sign to preserve the even sector. The complete flow gives a self-adjoint generator with smooth-core commutator calculus. In particular, on smooth tests `[M_d,iA]=M_{χ (∂b d)²}`. On an energy band `lo≤d≤hi` with `0<lo≤hi<Q`,
```
 (∂θ d)²=4(1+γ²)(Q−d) sin²θ ≥4(1+γ²)(Q−hi)lo,  θ=2b,
```
since `d≤sin²θ`. Thus *both* physical density sheets have the same strictly positive lower escape bound; the b-derivative squares contribute another factor four.

Here all localized commutator regularity required by the theorem is available. K₂ and its first commutator are compact, and its second commutator is bounded: on the smooth core AK₂ and K₂A gain a derivative and A²K₂, AK₂A, K₂A² are bounded by the Sobolev shifts above. Formula (1), also for any smooth derivative of the supported vector field, gives `A^j R` and `R A^j` compact bounded for j=1,2; `A R A=(RA)* RA` bounded as a form. P₀ has the same property trivially. Consequently P and D, and then T, are C²(A) by the bounded iterated-commutator criterion. Expanding gives
```
 [T,iA] = P M_{χ (∂b d)²} P + compact = M_{χ (∂b d)²} + compact.
```
The second equality is another direct use of (1), since this multiplier is supported strictly in the good arcs. For a smooth energy cutoff h equal to one on the initial window and supported in the enlarged window, (2) gives `h(T)−h(M_(d₊))` compact by continuous functional calculus. Multiplying the displayed commutator by h(T) on both sides and using the pointwise escape bound therefore gives the true local Mourre estimate on the spectral window, up to a compact remainder. No regularity of the sign projection across the wall itself is assumed: A vanishes in an open neighborhood of it.

Apply the bounded self-adjoint positive-commutator theorem ([É. Mourre, Commun. Math. Phys. 78 (1981), 391–408](https://doi.org/10.1007/BF01942331); see also the [self-adjoint formulation, Thm 2.1](https://www.mat.uc.cl/prepublicaciones/download/37#page=3)). It gives local finiteness of point spectrum, absence of singular continuous spectrum in the open band, and the usual local limiting absorption principle away from these eigenvalues with A-weights. The negative spectrum was already discrete; the finite threshold set cannot carry any singular continuous measure. Return from the zero extension to the actual physical subspace by restriction. The infinite-dimensional zero eigenspace deliberately added outside P is not a conclusion about the physical subspace.

Stock Lean 4.37.1 `ThiemannPhysicalDensityMourre` a7d484d9d1a7 checks the actual two-branch escape constant and arbitrary finite detector weights and commutator sign. The local tower smoothing, C² regularity and application of the operator theorem are analytic and are not marked as a full kernel-verified spectral theorem.
