[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine cosmological confinement: all low-energy levels, one anomalous stationary universe, uniform dust-clock revival

**Physical step.** Add the actual positive linear-volume term B|x| (B>0) of the confining sign in [Husain–Pawłowski (11),(15)](https://arxiv.org/html/1108.1147v1) to the infinite reduced dust chain. There are **no box walls here**. For each strictly shifted sector there is one true stationary state whose positive energy and absolute volume collapse logarithmically; the rest of the true spectrum and arbitrarily prepared energy-cutoff clock dynamics converge uniformly to the continuum radial oscillator. The ground state's probability is spread uniformly over logarithmic volume scales, not over ordinary volume, and it carries asymptotically equal kinetic and potential energy. This is a positive spectral and time-evolution result for a nonzero cosmological term. It neither asserts a continuum limit for full LQG nor assumes exact periodicity on every offset.

## Scaling and full resolvent without a spectral ansatz

K_δ=(A/δ)√q(2−S−S*)√q+B δ q on ℓ²(ℤ), q_n=|n+s|, 0<s<1. Thus the original dimensionless elliptic parameter is a=2+(B/A)δ², strictly greater than two at every δ. The sign is specified by the actual coefficient B rather than resolving the separate Λ-sign notation of the paper. Scaling the area regulator at fixed ħ and fixed B is one interpretation. With fixed microscopic diffusion and area gap, observing x=V/R and t_micro=Rt instead requires B_micro=B/R² to keep the scaled B fixed. It would be incorrect to keep B_micro fixed simultaneously in that interpretation. This is not the preceding fixed-a, high-level, half-offset non-revival asymptotic.

Let η=√(B/A), 2(cosh γ−1)=η²δ², C_δ=δ/(2A sinh γ), c the lattice index closest to zero volume. In the coordinate g_n=√q_n u_n the energy form is (A/δ)Σ|Δg|²+BδΣ|g|², with no position-dependent coefficients. Inverting the ordinary massive discrete Laplacian gives the exact original-Hilbert-space inverse

    (K_δ⁻¹)_nm = C_δ exp(−γ|n−m|)/√(q_n q_m).

This is a genuine compact inverse: q^(-1/2) is bounded for fixed s and tends to zero at both infinities; the free massive convolution is bounded for fixed δ. Its positive real matrix is irreducible. The geometric kernel solves the homogeneous difference equation off the source; the source jump is 2 sinh γ. No finite lattice truncation or special boundary phase is used.

Pin g_c=0 for auxiliary comparison only. With v_n=exp(−γ|n−c|)/√q_n and Z=||v||², the exact split is

    K_δ⁻¹ = D_δ + C_δ |v><v|,

    (D_δ)_nm = C_δ [exp(−γ|n−m|)−exp(−γ(|n−c|+|m−c|))]/√(q_n q_m).

The center row and column of D_δ vanish; opposite arms cancel identically. This is just the Dirichlet Green image on both remaining arms and a zero extension at c. It is not a modified true Hamiltonian.

## Hilbert–Schmidt, not merely strong, convergence after extraction

Let J_δ be the physical-volume isometric cell embedding of the previous packet. The continuum operator K_B=−A√|x|(√|x| ·)''+B|x| has on each half-line the no-choice limit-point boundary. On a half-line its inverse has kernel

    [exp(−η|x−y|)−exp(−η(x+y))]/[2√(AB)√(xy)].

Opposite signs have zero kernel; take absolute coordinates on the negative half. It follows either by solving for g=√|x| f with Dirichlet Green for −A∂²+B, or by the oscillator basis below. The cell kernel of J_δ D_δ J_δ* converges pointwise to this one for x,y away from zero and their cell edges (the O(δ) center shift does not affect this statement for ANY offset sequence). Convergence is in Hilbert–Schmidt norm. To see the domination, for noncentral sites put p=δ|n−c|, q=δ|m−c| on one arm. Their physical center magnitudes are comparable with p,q up to uniform factors. The kernel is bounded by a constant times

    exp(−c₀|p−q|) min(1,p,q)/√(p q).

The two exponential terms produce the crucial factor 1−exp(−2γ min(p,q)/δ). Throughout the cell this is bounded further by C exp(−c₁|x−y|)/(1+min(|x|,|y|)), whose square is integrable by splitting according to which coordinate has smaller modulus. Opposite arms give zero. Constants may depend on A,B and an upper bound on small δ, not on s. Thus this conclusion includes s=s(δ).

Write θ_δ=v/√Z. Its J image is weakly zero: for each fixed positive radius the exterior squared norm of v is bounded uniformly in δ and s, while Z≥c log(1/δ). Inner compact support tests can then be approximated by tests away from zero. Since the limiting inverse is compact and J D_δ J* converges in norm, ||D_δ θ_δ||→0. Meanwhile C_δ→1/(2√AB) and Z→∞. The second eigenvalue of K_δ⁻¹ is at most ||D_δ|| by the min-max principle. The residual of θ_δ at eigenvalue C_δ Z is D_δ θ_δ=o(1), so the unique large eigenvalue is μ₀=C_δ Z+o(1). The projection of θ_δ orthogonal to its normalized positive eigenvector ψ₀ has norm at most ||D_δ θ_δ||/[C_δZ−||D_δ||]=o(1/Z). Phases can be aligned; in particular ||ψ₀−θ_δ||=o(1/Z), not merely o(1). Subtracting the TRUE ground projection therefore preserves the stronger limit

    || J_δ [K_δ⁻¹−μ₀ |ψ₀><ψ₀|] J_δ* − K_B⁻¹ ||_HS → 0.

The finite-rank replacement C_δZ|θ><θ|−μ₀|ψ₀><ψ₀| is o(1) in Hilbert–Schmidt norm by these bounds. This is the full line, not a compactified range in volume.

## Complete low spectrum and real-time, uniform energy-band recovery

The transformation r=2√|x| from the preceding theorem gives the ordinary half-line singular oscillator A[−∂r²+3/(4r²)]+B r²/4. In each sign a normalized basis in original volume is

    f_n(x)=2η √x exp(−ηx) L_n^(1)(2ηx)/√(n+1),   n=0,1,2,… .

The Laguerre equation gives energies ε_n=2√(AB)(n+1); standard Laguerre completeness for y exp(−y)dy gives no omitted modes. For the original strictly shifted true levels ordered from E₀ upward,

    E₀=1/(C_δ Z+o(1)),
    E_(2n+1), E_(2n+2) → 2√(AB)(n+1),   n≥0.

The convergence of each oscillator spectral cluster is in projection norm under J_δ, not just a convergence of eigenvalues. At half-offset the spaces split into even and odd; the lowest anomalous level is even and each later cluster supplies one state of each parity, by reflected projection convergence. At unshifted s=0, if one retains the isolated zero site, it already has exactly zero energy; remove it and the Dirichlet inverse theorem applies directly. If it is discarded only the two oscillator ladders remain. For a sequence approaching s=0 from inside the result about a single positive anomalous ground state remains true.

For any fixed M>0 off the continuum levels, letting Π^δ_M,Π^B_M denote the true [0,M] spectral projections, one obtains, uniformly on compact clock intervals,

    J_δ exp(−itK_δ/ħ) Π^δ_M J_δ*
      − exp(−itE₀/ħ)|J_δψ₀><J_δψ₀|
      − exp(−itK_B/ħ) Π^B_M → 0 IN OPERATOR NORM.

Indeed only finitely many isolated limit clusters occur, their projections converge in norm, and the eigenvalues within each cluster converge together. This is uniform over *all* cutoff states; leaving out the anomalous term gives a discrepancy with norm tending to one. In particular the true one-cycle defect ||(exp(−iT_B K_δ/ħ)−I)Π^δ_M||→0 at T_B=πħ/√(AB). This remains compatible with the strictly nonperiodic finite-offset spectra of the earlier fixed-lattice theorem: the cutoff and macroscopic limits here are essential.

## The actual lowest universe: energy, volume, and a logarithmic distribution

Set d=min(s,1−s) and use an arbitrary fixed reference length L₀ for bare logarithms of δ. Direct summation gives Z=1/d+2 log(1/γ)+O(1), uniformly in d. For every fixed strictly shifted s it gives the sharper result

    Z=2 log(1/(2γ))−ψ(s)−ψ(1−s)−2γ_E+o(1),

where ψ is the digamma. Indeed remove c from the two tails, combine 1/(k+d)+1/(k−d)−2/k (absolutely summable), and use Σ exp(−2γk)/k=−log(1−exp(−2γ)). At s=1/2 this simplifies to Z=2 log(2/γ)+o(1). Thus for fixed s, E₀ log(L₀/δ)→√(AB). Moreover as a function of physical B the true ground energy is a concave infimum of affine forms, with derivative equal to <|x|>₀ by simplicity and the common positive form domain. The rescaled functions log(L₀/δ)E₀(B) converge pointwise for every B>0 to √(AB); difference quotients bounding each concave derivative yield its limit without differentiating an asymptotic error. Therefore

    log(L₀/δ) <|x|>₀ → (1/2)√(A/B),
    log(L₀/δ) <H_δ>₀ → (1/2)√(AB).

The kinetic and cosmological pieces thus share the true small stationary energy equally to leading order. This is not extrapolated from the trial state. In fact the entire logarithmic volume distribution of the true ground state can be read off. For 0<a<b<1,

    Prob₀{ L₀ (δ/L₀)^b ≤ |x| ≤ L₀ (δ/L₀)^a } → b−a.

In that window the exponential cutoff of θ_δ is 1+o(1) uniformly and the two harmonic sums give 2(b−a)log(L₀/δ)+O(1)+o(log(L₀/δ)). The bounded measurement transfers to ψ₀ by their norm distance; the two orientations carry half the limiting weight at fixed s. Tightness on the logarithmic interval follows by sending a↓0,b↑1. Thus a fixed positive fraction of the states' volume statistics lives at each fixed fraction of the available logarithmic scales, despite the ordinary mean tending to zero. This statement is deliberately not uniform when s moves all the way onto the unshifted zero site.

**Verification boundary.** The companion Std Lean file checks the exact massive Green jump/recurrence, same/opposite-arm image, spacing and radial oscillator polynomial. The infinite Hilbert–Schmidt limit, spectral clusters, real-time norm convergence and true ground-state laws are analytic proofs. This is homogeneous reduced physical-clock dynamics of the specified printed ordering.
