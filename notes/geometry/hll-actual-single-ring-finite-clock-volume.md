[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Same finite-area cylindrical Wilson loop: a genuine finite fluctuation-time volume law

**Result.** The earlier unscaled-generator obstruction and separated Taylor jet concern ONE fixed Wilson loop under genuine refinement. Here the same fixed AL cylindrical gravity vector has a full, nontrivial counting limit at each finite fluctuation time t, **without** filling every transverse line, assuming that the bulk vacuum is dark, or truncating the actual physical evolution. Each transverse material sheet initially has precisely the finite area a_(1/2) at every resolution (the full initial volume is zero). On the loop, under the full signed 3D source at proper time τ=t/√N, newly positive AL-volume markers converge to a genuine Poisson point measure on the material circle. Marking the four resolved nondegenerate plaquette geometries gives the microscopic rate explicitly, including the bright/dark polarization selection.

Use the periodic N³ graph and [original Han–Liu (2.55)–(2.68)](https://arxiv.org/pdf/2101.07659v1). Keep fixed ℏ>0, β≠0, κ, scalar unit length and Gaussian width, with zero cosmological constant and massless scalar. Start with a single z-Wilson ring, all other spins zero, and product normalized Gaussian scalar. The initial family is compatible under the ordinary AL link subdivision and tensor-Gaussian embeddings of added scalar variables. The singlet ring is singular one-dimensional data, not a smooth 3D vacuum geometry. Use markers every D=32 sites along the ring, N a multiple of D. We take *one simultaneous limit* N→∞, τ=t/√N for the real unitary. The following two uniform comparison estimates are what avoids illicit interchange of small-time and graph limits.

## 1. A bounded proof comparison with vanishing error for the full unbounded unitary

On the true algebraic core write H=Σ_v H_v as the half-symmetrized local signed source. Its supports have endpoint radius ≤4; its single application shifts any edge spin by at most 9 and any site's scalar Hermite occupation by at most 2, using the oscillator convention in which the chosen Gaussian has occupation 0. These are [source-word bounds](hll-actual-finite-spin-computable-time-window.md), not ultraviolet assumptions. Include all gravity and scalar terms.

Fix the integer k=8. Choose fixed local caps J_c=1/2+9(k+1), n_c=2(k+1). Let C_v be the commuting diagonal spin/Hermite cap on the local edge/site factors of H_v, and put h_v=C_v H_v C_v. This is a bounded symmetric local matrix tensored with the outside identity. Its norm and the norm of one original H_v from the globally capped subspace into the full space are bounded by constants independent of N: the word count per local source is fixed, spin/Hermite ranges finite, and the local degree is fixed. H_c=Σh_v leaves the global finite-dimensional capped space invariant. Every vector there is in the algebraic domain of each chosen self-adjoint physical extension. This cutoff is only a proof comparison, not the claimed evolution.

Let B_v be the local bad projection that some affected edge spin is >J_c−9 or some affected scalar occupation is >n_c−2. On the globally capped space (H_v−h_v)(1−B_v)=0 and ||(H_v−h_v)z||≤C||B_v z||. Direct local degree counting gives B_v H_c^j Ψ_N=0 for j<k: one letter cannot exceed its stated shift. For each fixed q, ||ad_(H_c)^q B_v||≤C_q independently of N. Indeed each commutator can add only one overlapping bounded local letter, increasing the support by at most eight lattice steps, and the number and norm of terms at any fixed order are bounded independently of the total graph. In the Taylor expansion of ⟨Ψ_N,exp(iuH_c/ℏ)B_v exp(−iuH_c/ℏ)Ψ_N⟩ at zero, every coefficient of order <2k vanishes: in every split between the two sides at least one side has fewer than k letters. The integral remainder of the bounded Heisenberg Taylor formula is ≤C|u|^(2k) uniformly in N,v. Hence
```
||B_v exp(−iuH_c/ℏ)Ψ_N|| ≤ C |u|^k .
```
Duhamel on the invariant finite cap is legitimate for the original unbounded H because the whole comparison trajectory is in its domain and is continuously differentiable there. The triangle bound over all actual vertices, with no cancellation assumed outside the ring, yields
```
||(exp(−iτH/ℏ)−exp(−iτH_c/ℏ))Ψ_N|| ≤ C N³ |τ|^(k+1).
```
For τ=t/√N and k=8 this is O_t(N^(−3/2)). This is a full-vector estimate, independent of self-adjoint-extension ambiguities beyond the common core. In particular we have **not** presumed that empty transverse geometry is an exact zero of the Lorentzian adjoint ordering.

## 2. The actual loop readout only needs a fixed-width tube at these times

For each marker w take a bounded, norm-one phase W_w of the genuine volume readout, or the resolved Gauss-patch template in [the polarization construction](hll-actual-resolved-volume-polarization.md), adapted to a single vertical ring (the other three horizontal plaquette corners are now bivalent). Each W_w has endpoint support radius ≤10. Products W=∏_w W_w are the physical characteristic functions; their phases may depend on longitudinal material position. Define H_T=Σ_(transverse radius of v≤128) h_v, with transverse periodic distance to the ring; for N>2·140 this has a fixed cross-section.

For every omitted center v and every marker w, [h_v,ad_(H_T)^j W_w]=0 for 0≤j<10: the marker support has radius at most 10+8j and h_v has radius 4. The tenth nested commutator has a graph-size-independent norm for the same local reason. Thus ||[h_v,α_T^u(W_w)]||≤C|u|^10 by a finite bounded Heisenberg Taylor remainder, where α_T is the H_T evolution. Unitary product telescoping bounds the commutator with α_T^u(W) by the sum over O(N) markers. Even the crude count of all O(N³) external terms suffices. The ordinary bounded Duhamel comparison for the two Heisenberg evolutions gives
```
||α_(H_c)^τ(W)−α_T^τ(W)|| ≤ C N⁴ |τ|^11 = O_t(N^(−3/2)).
```
No long-time unbounded Lieb–Robinson assertion, infinite Taylor series, or full-torus vacuum cancellation enters. The large fixed tube and loose powers are sufficient constants, not estimates of a propagation speed.

## 3. One-dimensional marked-volume law of the true 3D source

The bounded tube source is an extensive sum of N layers, each of fixed transverse width and uniformly bounded local norm; supports overlap only at fixed longitudinal range. The reference spin-network tensors are vertex singlets on the one loop and trivial elsewhere and the scalar Gaussians are independent. Thus its exactly disjoint endpoint-cluster expectations factor as in [the finite-time volume-count proof](hll-actual-physical-volume-poisson.md). That finite-range centered-moment pairing argument, including the Gaussian L² passage to the actual finite-t characteristic, now applies with the *correct* normalization √N, not √(N³). Means or variances from other sites of the tube need not be zero: they cancel from the relative geometric characteristic, whose occupied one-action weights are the following actual quantities.

For the physical volume marker P_w=1_(V_w>0) define γ_ring=||P_w H Ψ_N||². Only centers within five steps of w can contribute, so for large N this equals one fixed finite-star contraction. The single action agrees exactly with H_c and H_T on all relevant initially low states. Earlier source coefficients give 4m²≤γ_ring≤(11³ b)², where b=B/N³ is the explicit local first-action bound. A single tube/physical source letter can occupy at most one of the separated marks. Consequently, in the true freely evolved state on the whole graph,
```
lim_N ⟨ ∏_(w on loop, w≡0 mod D) exp(iθ(w/N)P_w) ⟩_(τ=t/√N)
 = exp{ [γ_ring t²/(D ℏ²)] ∫_(S¹) (exp(iθ(x))−1) dx } .
```
The measure on S¹ is normalized to one. Continuous phase profiles and continuity-set partitions are both allowed. Counts in disjoint longitudinal arcs have the resulting independent Poisson limits. Constant phases imply tightness of total counts; on the compact circle this gives tightness of point measures, and the continuous characteristic functional identifies the stated Poisson random measure. In particular there is a strict nonzero finite-t probability of new nonzero volume on the **same fixed finite-area cylindrical test loop**.

For a resolved template b in the four-quadrant sector, choose boundary-spin patches as above with the correct single-ring exterior. Only a corner term touching the center can reach this local pattern and all possible extra flips would be visible inside the padded patch. Exact half-spin contraction and the four proper axis flips give
```
γ_ring,b = m² |∑_q conjugate(b_q)|²,
4m²=(3/8) r² |β|ℏ/κ,
r=(105·76^(1/4)/19−3·12^(1/4))/12.
```
Use this in place of γ_ring in the characteristic. The equal bright superposition has exact rate 4m² per marked-site density; the three orthogonal dark combinations have zero limiting counts. These are real spin-network/volume-bearing tests, not predictions of a lattice oscillator inserted in place of H.

This signed-H evolution has nonzero weak geometric response on the very vector where the [raw AL strong-generator images fail to be Cauchy](hll-actual-refinement-volume-birth.md). The two statements are compatible. The proper time still shrinks, and the regularized positive response is one of marked concentrated geometry, not finite-unscaled-time emergence of a smooth Einstein spacetime.

**Formal scope.** The companion core Lean target checks spin/occupation shift margins at arbitrary order, low derivatives vanishing on a split of <2k letters, the finite tube separation, and the two uniform-error exponents. The operator estimates, comparison on invariant finite caps and probabilistic limit are analytic.
