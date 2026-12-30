[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Electric charge on a true separating link: a spectral measurement of two remote holonomies

## Exact projection and its physical meaning

Work in the ordinary compact SU(2) AL representation. Use an embedded analytic barbell (one genuine circle at either endpoint of a bridge), positive edge weights a_L,a_R,a_b, and the real, independently heated then gauge-projected Hall packet at time s. Set the bridge holonomy to the identity by a tree gauge; equivalently compare the right axis only **after parallel transport**. The separate circle holonomies have half-angles θ_i and axes u_i in that common frame. Here a bridge is a real link with a private transverse disk: J(J+1) is the spectrum of its measured area squared in area-gap units. It is not the spin of one of the loop links. For noncentral ends put z=u_L·u_R=cos γ. Then, exactly at every s>0,

    p_J/p_0 = (2J+1) exp[-2s a_b J(J+1)] c_(J,L)c_(J,R) P_J(z)^2,   J=0,1,2,…
    p_(J half-odd-integer)=0.

P_J is the ordinary Legendre polynomial and the positive c_(J,i) depend only on one real loop's θ_i and its own heat s a_i. There are no free reduced matrix elements. In fact c_(J,i)=B_(J,i)/B_(0,i), obtained directly from the single-loop axial spin-J charged evaluation kernel in all-graph-charged-hall-slice.md:

    B_(J,i)=Σ_(d≥J) e^[-s a_i d(d+2)/2] (sin θ_i)^(2J)
                [U_d^((J))(cos θ_i)]² / ∏_(k=0)^(J−1) (d−k)(d+k+2).

U_d^((J)) means the Jth derivative of the second-kind Chebyshev polynomial. The d=J term proves strict positivity at noncentral U_i, at all finite temperatures. B_0>0 always, c_0=1. At a central U_i the c_J for J>0 are exactly zero. One genuinely central end therefore turns off *all* bridge area even if neither lobe Hilbert space is trivial; the same holds for a general rooted component whose full residual holonomy tuple is central.

Derivation: put f_i(h)=k_(2s a_i)(h U_i h⁻¹ U_i⁻¹) and q_i=f_i/∫f_i. The exact Gauss coherent norm is ∫dh dk f_L(h) f_R(k) k_(2s a_b)(h k⁻¹). Keeping one bridge heat character in its Peter–Weyl series projects onto that physical edge Casimir. Each f_i is both left and right invariant under the centralizer of U_i. Thus its matrix Fourier coefficient vanishes in all half-odd irreps; for integer J it is c_(J,i) times the projection onto the unit axial magnetic-zero vector. The coefficient contracts against P_J(u_i·Ad_h u_i); it is nonnegative because f_i is the autocorrelation of the genuine ordinary single-link heat vector under conjugation. The relative axial line overlap is P_J(z), so contracting the two rank-one projections gives its **square**. This computation includes the bridge's own Haar and both physical Gauss projectors, not just a classical angular ansatz.

If the bridge is discarded, the coarse state on the two separate loops is not usually the closed singlet product. The exact nearest possible closed-state distance is 1−p_0. Its singlet component, when normalized, is precisely the product of the separately gauge-averaged coherent circle states. Closed old-graph tests alone do not determine the link: the two individual projected coherent states before gluing have no axis information at all. Yet J=1 measured against J=0 recovers |z|; all distributions are blind to z↔−z. At z=0 every odd J is strictly dark; at 3z²=1 the quadrupole is exactly dark. Genuine spin-two contraction of 3uuᵀ−1 and 3vvᵀ−1 gives 3(3z²−1), independently of a magnetic basis.

More generally delete a single non-loop edge from any finite graph, retaining its endpoint vertices, at an arbitrary real or complex coherent label and positive independent edge heats. Requiring the remaining state to be singlet at both endpoints picks precisely the removed edge's j=0 block. All other j are orthogonal by the actual endpoint Casimirs. The evaluation vector's j=0 component is the embedded coarser coherent vector since its basis functions are constant on the missing edge. Thus

    p_0 = B_(Γ−e)(labels restricted)/B_Γ(labels),
    τ_rest = p_0 |coarse coherent><coarse coherent| + (1−p_0) ρ_charged,

with orthogonal terms. The nearest trace distance follows by testing the coarse-singlet projection and using the normalized coarse coherent vector to saturate the bound. This need not hold for deleting a *self-loop*: nonzero loop spin can carry a conjugation-singlet at its one endpoint. For a nonseparating non-loop at real fixed U the norm asymptotics in all-graph-hall-area-law.md give p_0 asymptotic to a positive constant times s^((3+d_Γ−d_(Γ−e))/2). Here d=dimension of the actual stabilizer; exponent 1/2, 1 or 3/2 depending on the orbit type. For a separating link substitute the **sum** of the two stabilizer dimensions for d_(Γ−e). To see the exact central-component rule, first gauge-project its internal vertices. If every loop of that component is central in its root frame, the rooted heat vector is already invariant under the remaining root rotation, hence only the bridge singlet can be used. This is not an inference of exact behavior from a leading power.

## Sharp area-scale and interference measurements

Suppose both true ends are noncentral and set κ_i=4sin²θ_i, V=a_b+a_L/κ_L+a_R/κ_R. Write x=√s J. At fixed 0<γ<π,

    p_0 ∼ sinγ √(2π V s),      x has limiting density proportional to e^(−2Vx²), x≥0.

For aligned/opposed axes instead p_0∼2Vs and the limiting density is proportional to x e^(−2Vx²). Hence the separately reclosed class functions lose probability almost completely precisely at the rate given, even though a bridge disappears from the usual tree-gauge description of configuration space. The continuum area form agrees independently with the real Gauss kernel: P_b is in u_L-perp ∩ u_R-perp. Each circle contributes a least momentum cost |P_b|²/κ_i and an unconstrained axial momentum; the bridge contributes a_b|P_b|². Thus 4s J(J+1) tends to χ²_1/V or χ²_2/V respectively. EITHER end central gives exactly zero instead.

These continuum distributions hide spectral structure at the single-quantum scale. For a **fixed** interior rational angle γ=pπ/q in lowest terms, J modulo q has probabilities tending to

    (2/q) cos²[(r+1/2)γ−π/4],    r=0,…,q−1,

independently of the limiting x. If γ/π is irrational the angle phase φ_J=(J+1/2)γ−π/4 modulo π has limiting density (2/π)cos²φ, jointly independently of x. More strikingly, for γ_s=π/2+ξ√s+o(√s), the regular continuous area law is unchanged, but a real area measurement resolved into even and odd spin has

    Pr(J odd) → [1−exp(−ξ²/(2V))]/2.

At exact perpendicularity the result is zero for every s, not merely a limit. The angular displacement may have either sign; there is no sign measurement hidden in this probability. Conditional on a scaled value x the two limiting parity weights are cos²(ξ x) and sin²(ξ x) for even and odd. At the **other** singularity, γ_s=ξ√s, the limiting x density is instead proportional to x e^(−2Vx²) J_0(ξ x)² and p_0∼2sV exp(η)/I_0(η), η=ξ²/(4V).

Proof of these local laws: if β is the angle through which h moves the axis of a noncentral U_i, its group commutator has half trace 1−sin²θ_i(1−cosβ). Its Riemannian distance is √κ_i β+O(β³) for the physical generator normalization iσ/2. Haar pushes to sin β dβ/2. Thus q_i has in β/√s the radial Gaussian law proportional to r exp[−κ_i r²/(8a_i)]dr, with Gaussian domination on a fixed small cap and exponentially small tails. The zonal Mehler–Heine formula under this integral gives, uniformly for J√s in a fixed compact interval,

    c_(J,i)=exp[−2a_i (√s J)²/κ_i]+o(1).

Uniformity follows by the sequential compactness argument, including bounded J and J√s→0; |P_J|≤1 globally. In a compact subinterval of 0<γ<π the Legendre interior expansion supplies

    P_J(cos γ) = sqrt[2/(π(J+1/2)sin γ)] cos[(J+1/2)γ−π/4] + O((J+1)^(-3/2)).

After multiplying by 2J+1 the errors sum only logarithmically up to O(1/√s); large x is uniformly negligible by the independent bridge heat and the interior Legendre bound. The phase factors are summed as periodic Riemann sums or by irrational equidistribution with bounded continuous test functions; the mean of cos² is 1/2. The resulting normalization is 1/[sinγ √(2πVs)]. At the perpendicular crossover the same uniform expansion gives cos²(ξx) on even spins and sin²(ξx) on odd, whose difference integrates as the elementary Gaussian cosine transform exp[−ξ²/(2V)]. At the parallel crossover Mehler–Heine now also applies to the outer P_J; use |P_J|≤1 in the tail and the ordinary two-dimensional Gaussian Bessel-square integral. These estimates require positive fixed a_b, a_L, a_R, and fixed noncentral loop half-angles, not heat-dependent central or zero-length ends.

Native finite kernel LQG.Kinematics.ALBarbellBridgeCharge, SHA 4e983d282f0755e7fdd2903f3581fb66e324d0ececc4c919cfeafb397047ec57, proves the all-degree zonal parity and exact perpendicular recurrences, and the real traceless magnetic quadrupole contraction. The compact Hilbert-space trace, special-function summation and scaling laws above have analytical proofs, not Mathlib receipts. For foundational graph heat packets see [Bahr–Thiemann](https://arxiv.org/abs/0709.4636); for asymptotic formulas used with the explicit spin weight see [NIST DLMF §18.11(ii)](https://dlmf.nist.gov/18.11#ii) and [§18.15(iii)](https://dlmf.nist.gov/18.15#iii). These are kinematic AL measurements of a coherent state, not a dynamical gravity propagator.
