[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original full AWE Bianchi I/Bianchi II: extension-independent WDW and curvature-wall scalar-clock limits

This strengthens the earlier growing-volume-band results awe-wheeler-dewitt-clock-limit.md and awe-bianchi-ii-quantum-wall.md / awe-bianchi-ii-wall-scattering-packet.md. Primary sources: arXiv:0903.3397v1 Eqs.(3.20)–(3.37) and arXiv:0910.1278v1 Eqs.(3.16),(3.26)–(3.42). Here we use the canonical p_T²/2 source ordering convention described in awe-sharp-density-band.md, or any fixed positive overall constant if the displayed aggregate stencil convention is retained. **No essential self-adjointness of the full anisotropic constraints is asserted.** Instead, we prove their symmetric original sectors admit self-adjoint extensions, and that the physically relevant high-volume prepared limits are independent of which extension is used. This permits removal of the artificial volume edge from those convergence theorems.

## 1. Exact invariant sectors and densely defined symmetric operators

Take the positive orientation Bianchi I lattice v=2+4n and rational anisotropy orbit λ1,λ2∈Q_{>0}, with fixed initial origin one, and the positive orientation Bianchi II lattice v=2n, n≥1, with rational anisotropy orbit λ2,λ3∈Q_{>0}. All actual volume and angular source shifts preserve these countable sectors; the volume zero branch is exactly decoupled (for Bianchi I the n=0 backward coefficient contains v−2; for Bianchi II a link to v=0 has the original vanishing volume or d(0) factors). Positive orientation is the standard positive-octant representative of the source parity conditions; including normalized parity copies does not change the argument.

On each full sector let H be its ℓ² counting space and D0 the finite-support linear span of its volume/anisotropy coordinate kets. The exact original factor-ordered gravitational operators act by finite stencils on D0, taking D0→D0. Their closed symmetric property on D0 follows either from the actual factor ordering or directly by checking reverse row entries: angular ratios in a reverse link are inverses, and their volume coefficients agree. For Bianchi II the fourth term has imaginary antisigned reciprocal-edge entries, so it is also Hermitian; the fifth is real diagonal. These are closely the symmetric operators whose essential self-adjointness the sources explicitly assume. Denote their scalar-clock generators on D0 by Θ_I, Θ_II (i.e. the original −2Cgrav/ℏ² in the canonically normalized convention).

The domains are dense, and each symmetric operator is closable. We next prove *existence*, not uniqueness, of self-adjoint extensions of these full-sector operators.

## 2. Antiunitary symmetry and extension existence, without an ESA assumption

For Bianchi I every entry of the actual Θ_I matrix in this original orthonormal counting basis is real. Complex conjugation J is an antiunitary involution preserving D0 and commuting with Θ_I there. If T is a densely defined real symmetric operator of this type, J also commutes with its adjoint in the precise sense J D(T*)=D(T*) and T* J=J T*. This follows by testing the adjoint relation against D(T) and conjugating the scalar inner products. Hence J gives an antiunitary bijection

    ker(T*−i) → ker(T*+i).

The two deficiency indices are equal. Von Neumann's extension theorem then gives at least one self-adjoint extension of the closure, agreeing with the original graph on D0. If both indices vanish the extension is unique; no determination of their common dimension is needed here.

For the genuine curved Bianchi II sector, the same-daytime raw operator need not be real due to its first-neighbor curvature term. Nevertheless a volume-only diagonal unitary G fixes this issue. Let n=v/2 and set (Gf)(v,g,h)=i^n f(v,g,h). In the conjugated operator G⁻¹Θ_II G, each ±2 link is multiplied respectively by i or −i. The original curvature forward coefficient is +i times a real number and its reverse −i times the same number, so both conjugated coefficients are real. Each original ±4 coefficient is already real and gets multiplied by −1; same-volume real terms are unchanged. All actual anisotropy translations are real permutations, and there is no hidden multiplication by an angular phase. Thus the entire conjugated stencil is real symmetric on D0. Apply the same conjugation argument to it, and conjugate back. Equivalently GJG⁻¹ is an antiunitary symmetry of the original Bianchi II core operator. Again the full-sector symmetric operator has at least one self-adjoint extension. This establishes a missing **existence** step, not essential self-adjointness or a physically preferred boundary condition at infinity.

For either sector, we can therefore choose an arbitrary self-adjoint extension S and define the positive spectral Hilbert space 1_(0,∞)(S)H with scalar-frequency unitary exp(iT sqrt(S)) on that positive part. This is the source's deparametrized construction as an explicitly chosen extension, not a proof that all possible extensions give identical full-volume physics or a derivation of a universal physical rigging map.

## 3. Removal of the finite-volume compression from high-volume convergence

Recall the actual compact-envelope preparations P_N for the Bianchi I flat logarithmic limit and the Bianchi II curved scaling derived previously:
- Bianchi I: q=log(v/N), x,y the true anisotropy logs, Ψ=2Φ/√v; the exact stencil Taylor limit is Θ_W,I=−4πG(3∂q²+2∂q∂x+2∂q∂y+∂x∂y) in canonical scalar normalization.
- Bianchi II: q=log(v/N), x=log λ2−(1/4)log N, y=log λ3−(1/4)log N, Ψ=sqrt(2/v)Φ. Its exact gauge/coordinate transformed limit is the self-adjoint differential wall Θ_W,II'=4πG(k_xk_y−H_z), H_z=−∂z²+4β²γ² e^{4z}, z=−q+2x+2y, as proved in the previous packet.
- Both have the actual compensated rational-prime angular sampling on each growing high-volume range, with δ_N→0 and sufficiently large exponent boxes, maintaining genuine log-angle localization. For every fixed f∈C_c∞, the resulting P_N f has finite support in the **full** original H, regardless of the size of its finite support. Its volume support lies in the high-volume band with all finite-step neighbors interior for sufficiently large N.

The earlier graph consistency estimates were local tests on compact envelopes with no interaction with compression edges. Thus they apply literally on the original full operator graph, without any imposed boundary:
    
    ||P_N f||→||f||,
    ||Θ_j P_N f−P_N Θ_W,j f||→0,
    j=I,II.

For the curved model the rescaled fourth and fifth terms multiply by powers of the true angular product and shift only the volume; these are exactly evaluated on compact prepared supports, so dropping a volume compression does not introduce any extra stencil term. The geometry sampling identities likewise remain exact.

Let S_j be **any** chosen self-adjoint extension of the original full-sector Θ_j graph. Since P_N f∈D0, S_j P_N f=Θ_j P_N f. Therefore graph consistency above holds for S_j with *the same error independent of the extension*. We may even choose a different self-adjoint extension S_(j,N) for each N, provided it agrees with the original full sector graph. This is a statement about mathematical extension dependence, not a prescription for switching dynamics in a physical experiment.

## 4. Uniform resolvent and spectral matrix element convergence across extensions

Both limiting regular differential operators Θ_W,j are self-adjoint with compact smooth core (flat constant-coefficient Fourier multiplier; curved gauge-equivalent spectral sum with one-dimensional positive exponential wall and real tangential multiplier). Fix Im z0≠0. For any compact smooth h and f=(Θ_W,j−z0)h, the full-sector consistency gives

    ||(S_(j,N)−z0)^−1 P_N f−P_N h||→0

uniformly over self-adjoint extensions, because every such resolvent satisfies ||(S_(j,N)−z0)^−1||≤1/|Im z0|. The range of (Θ_W,j−z0) on the compact smooth differential core is dense. Approximate any fixed compact smooth f in L² by such range vectors; use the approximate sampling norm for each fixed difference and the same uniform bound, and test against P_N g. The result is

    <P_N g,(S_(j,N)−z0)^−1 P_N f>
         → <g,(Θ_W,j−z0)^−1 f>,

uniformly over all original full-sector self-adjoint extension choices. Polynomial approximations in the resolvent algebra, or the same C0 functional-calculus argument as before, yield this uniform matrix convergence for every fixed F∈C0(R), including norm expectations of |F|².

In particular for each fixed positive energy filter a supported away from zero and each fixed clock time T,

    F_T(E)=a(E)e^(iT sqrt(E)) on E>0, and 0 on E≤0,

we obtain convergence of the **actual full-sector** positive-frequency filtered states in the tested spectral amplitudes and norms. Bounded smooth geometric multiplications inserted between two such filtered states converge by the same approximation by compact smooth tests and exact sampling of geometry multiplication. This uniformity is possible because the original finite-support graph is the common part of every extension; it does not assert uniform high-volume convergence for arbitrary unprepared states or unfiltered spectral projectors.

## 5. Full original propagator joint scattering preparations for Bianchi II

Apply the preceding uniform statement to the compact smooth approximants of the normalized continuum positive-energy wall packet from awe-bianchi-ii-wall-scattering-packet.md. The continuum exact scattering phase is S(p)=Γ(ip/2)/Γ(−ip/2)(βγ/2)^(-ip) with unit modulus and normal momentum reversal. For any prescribed increasing T_j and decreasing tolerance choose original-coordinate compact smooth approximants f_j to the zero-time continuum packet and g_j^± to its free incoming/outgoing asymptotic target packets at ±T_j, with error→0. Choose one continuous positive energy filter a equal to one on the compact spectral support of the wall packet.

The uniform full-sector convergence for each fixed j allows selection of N_j so large that both filtered norm-to-target differences for F_{±T_j} and the initial normalization error are small **simultaneously for every original self-adjoint extension**. This is the same diagonal argument as the previous packet, but the operator is now the actual uncompressed full-sector extension:

    Ψ_(j,S)=a(S)P_(N_j) f_j/||a(S)P_(N_j)f_j||,
    ||e^(±iT_j sqrt(S)) Ψ_(j,S)−P_(N_j)g_j^±||→0

uniformly in S among all self-adjoint extensions of the original curved Bianchi II core. The source geometric states have the same exact full-volume dynamics under whichever extension is selected; only the initial positive spectral filter refers to that selected extension. The unfiltered finite-support preparation and both target samples are independent of the choice. The relative positive-frequency preparation tends to the desired continuum state uniformly as above.

This proves joint-schedule incoming and reflected preparations for the actual full original sector, and excludes an artificial finite-volume-edge reflection as the origin of that prepared limit. It is **not** a full fixed-state polymer scattering operator theorem: the states vary with N_j and times, there is no exchange of independent infinite limits, and the result does not settle uniqueness/essential self-adjointness or extension-sensitive physics at finite volumes. Nevertheless the extension problem by itself is no longer an obstruction to these controlled high-volume quantum physical limits.

## Lean boundary

AWEFullSectorExtensionLimit.lean checks exact Gaussian integer phase multiplication for the real Bianchi II gauge and identity on a shared graph. Symmetry/deficiency extension theory, local graph consistency from prior packets, uniform resolvent arguments, and full-sector positive scalar-frequency preparations are analytical. No full operator-domain Lean or ESA result is asserted.
