[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two genuine side measurements recover the actual geometric hinge area in the original all-area foam

At one internal tetrahedron measure BOTH AB²/T and n AC², with the same positive inverse-volume length ordering and squared-length flux units as before. On the actual boundary their respective target values are 1 and 1: AB=1 and AC=n^(−2) in original geometry, with spin scale T=n³. Use the finite positive effect P Q P (first the AB spectral window P, then the AC window Q). Finite quantum lengths need NOT commute. No area source and no explicit area filter are inserted.

With the two target windows [1−ε,1+ε], 0<ε<1, the leading ALL-h, all-shape (except the one stated effect), fully noncompact signed EPRL amplitude is nonzero and of order n^(−137/2)log⁴ n. The normalized absolute-amplitude distribution of x=h/n is now supported in [(1−ε)/2,(1+ε)/2] in the limit. Therefore taking n→∞ first and then ε→0 pins the true physical Regge area x=1/2. A SINGLE metric side did not pin it. In this two-step limit both sides and the area arise as measurements of the same genuine quantum tetrahedron, not an assumed identity between its areas and a background length. This does not establish such spontaneous localization in the unmeasured foam.

## Two operator local limits, not two independently sampled phases

Use the Δ=(J_A+J_h)−J coupled-spin label m of the preceding length local law (here the minus refers to the coupled *spin label*, not to subtracting two Lie-algebra vectors). Set ℓ=J+m, J=T/2, s/n→σ and h/n→x>0. In the real Jacobi gauge q=Q_raw/(Jsh) tends on each local magnetic lattice |m_n|=O(sqrt(n)) to multiplication by cos φ. We need the true numerator for the SHORT edge AC as well. Let K'=S·H. Recoupling a vector operator on either pair into the common spin ℓ and connecting the two pairs by their singlet gives its diagonal
    −[ℓ(ℓ+1)+h(h+1)−J(J+1)][ℓ(ℓ+1)+s(s+1)−J(J+1)]/[4ℓ(ℓ+1)].
The factor −ℓ(ℓ+1) here comes from the two opposite coupled generators on the singlet. Only ℓ and ℓ±1 can be connected. The Casimir commutator [(J_A+H)²,S·H]=±2i Q_raw fixes the off-diagonal magnitudes to the raw Q adjacent element divided by ℓ, and their phases are in quadrature with q. The sign depends on orientation and drops out. Thus K'/(hs) tends on the same lattice to ±sin φ, not ±cos φ: its diagonal tends to zero, its two normalized nearest-neighbor coefficients tend to ∓i/2 and ±i/2. The exact positive numerator X'/(h²s²)=[h(h+1)s(s+1)−K'²−K']/(h²s²) consequently tends to cos²φ. All its finite-band coefficients are smooth with k-th differences O_k(n^(−k)) on the same central |m|<c n interval; the formula for the off-diagonal and the diagonal rational function make this explicit. It is uniformly bounded globally.

Apply the previous polynomial genuine Jacobi inverse bound, high-commutator separation at near-zero q, and local graph-core argument to this C'=X'/(h²s²) instead of the long-edge diagonal C. The proof required only a scalar finite-band smooth central matrix: commutators improve one finite difference irrespective of its finite width, and the spectral cutoff test vectors are rapidly localized away from the two lattice endpoints. For compactly supported spectral functions away from zero, the two true inverses therefore yield C'/|cos φ|→|cos φ| on the local graph core. The limit is bounded in this case, but that alone would not control the large finite inverses; the core argument does. It follows that the joint LOCAL strong resolvent limits of the two normalized squared lengths, on the same translated lattice, are
    U=AB²/T → x/(σ z),     V=n AC² → 4σ x z,     z=|cos φ|.
In particular UV=4x² as limiting symbols. This is a statement about central magnetic states in the original plateau, not an exact finite operator ordering or a deterministic product rule for arbitrary tetrahedra. The phase φ is the SAME in both readings. Independent angular samples would give the wrong answer.

All finite positive interval endpoints are continuity points of both limit measures. Their individual spectral projectors converge strongly; boundedness gives strong convergence of their products in EITHER order and of the actual positive effects P Q P or Q P Q. They have the same limiting intersection indicator despite possible finite noncommutation. The density of z on (0,1) is 2/(π sqrt(1−z²)). With positive intervals [a,b] on U and [c,d] on V, set
    z_lo=max(x/(bσ), c/(4σx)),  z_hi=min(1,x/(aσ), d/(4σx)).
The limiting effect probability on a central coupled magnetic state is zero if z_lo≥z_hi, otherwise (2/π)(asin z_hi−asin z_lo). Denote this by p_2(x).

## Complete genuine Lorentzian contraction and narrow-window physical content

The same single-node bounded-effect trace argument gives
    Σ_h Z_n^(PQP)(h)
      ~ phase_n C(0)sqrt(π/Λ) n^(−137/2)log⁴n ∫_0^∞ 2xR(x) p_2(x) dx
whenever the integral is nonzero; the nonnegative sum of absolute fixed-h amplitudes has the same coefficient. The physical AB projector kills h≥Bn through T/16 exactly (either order of the outcome), while the very top is small in true vertex operator norm. The tiny-h trace ideal and the positive compact x full signed diagonal estimate apply unchanged. The support restriction follows from U V=4x²: sqrt(ac)/2 ≤ x ≤ sqrt(bd)/2. Thus the finite-width physical detector yields a sharply identified area interval in this entire fully integrated observable, although it ONLY reads the two sides.

At the common target U=V=1, z=1/(2σ) is strictly between zero and one at EACH of the four corners since y_i≠0. In variables U,V the absolutely continuous unnormalized limiting mass density is
    [2xR(x)] / [4πσ U sqrt(1−V/(4σ² U))],
    x=sqrt(UV)/2,     0<V<4σ²U.
Indeed the Jacobian |∂(x,z)/∂(U,V)| is 1/(8σU). For the symmetric ±ε window at both readings the integral I_2 thus satisfies
    I_2 / ε² → 2[2xR(x)]_(x=1/2)/(π |y_i|).
This is a strictly positive finite coefficient, not a formal zero-measure equality. In the normalized double-window limit the rescaled physical-area displacement 2(x−1/2)/ε has triangular density 1−|t| on [−1,1], since the local U,V density is smooth and nonzero and the first derivative of sqrt(UV)/2 at (1,1) gives the sum of the two scaled offsets divided by four. The ε shrinkage here is AFTER taking the n asymptotic, not a claim of uniformity in arbitrary simultaneous n-dependent resolution.

For the first shared tet at γ=4/3, ε=0.1 gives coefficient 0.00000629766041837, median x=0.498440 and 28.32% of the amplitude weight in [0.49,0.51]. At ε=0.02 the entire leading distribution is in [0.49,0.51]. Independent area- and angle-variable quadratures agree. Lean checks the scalar product and geometric target; it does not prove noncompact integration or unbounded spectral convergence.
