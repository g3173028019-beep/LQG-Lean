[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Single-snapshot geometric resource for distant signals under the original uncapped HLL clocks

**Physical question.** Did a signal that outruns the spin-J comparison dynamics require a measurable visit to large spins, or only a large *virtual matrix element* of the cutoff generator? For both graph clocks at fixed physical ħ, a two-run experiment answers this without continuously observing the clock. Prepare the same finite region with and without a cap-preserving pulse; in a fresh, otherwise undisturbed run read the edge Casimirs once at a random proper time between emission and detection. A remote response larger than the bounded-spin locality tail gives an explicit positive lower bound on the probability of detecting a spin above J on at least one arm. The bound is independent of ambient graph size, and its resource cost is polynomial for compact preparations on a three-dimensional cubic material graph.

## The physical operator and preparation

Use h_v=(T_v†T_v)^(1/4) from [Han, Li and Liu, Eqs. 30–36](https://arxiv.org/html/2005.00883v3#S2.SS2) with its original signed Euclidean, Lorentzian, vector and cosmological constituent words, followed by the full positive root; H is the positive sum of h_v. It may be a finite periodic graph or the infinite material graph with growing open *generator* supports (canonical-dust-infinite-proper-time.md). P=P_J is the joint true spin cap on all links; Q=I−P. On P the comparison generator K is the sum of the compressed original roots, NOT the root of a compressed word. Write U and U_J for the physical and comparison evolutions. Let b=b_J bound ||h_v P||, uniformly in v and box size. This norm is finite even though the fourth root can send a finite spin arbitrarily far out in spin. At Λ=0 canonical-dust-spin-causal-cost.md gives b≤C_β√ħ (1+J)^5. At fixed finite cosmological coupling λ=2Λ/κ add the volume word to the scalar: V preserves spins, grows as ħ^(3/2)(1+J)^(3/2), and all other constraint words and adjoints have fixed maximal spin shifts. Thus the signed T word on capped inputs has norm at most C[√ħ(1+J)^5+|λ|ħ^(3/2)(1+J)^(3/2)]². Cauchy–Schwarz for |T| bounds ||h_vP|| by its square root. The finite-J theorem below needs only the actual b.

Take a product reference over fixed-size material cells annihilated by every original h_v. Both the zero-spin Haar vacuum and the period-eight, three-direction area-density state of canonical-dust-filled-area-thermodynamics.md meet this, taking J≥1/2 in the latter case. Cells can be single links in the former, full period cells in the latter; finitely many cell types per cubic site only alter constants. Put n_c=I−|Ω_c><Ω_c|, N=Σ n_c. This counts changed cells, not active vertices, total area, or total mass. The local reference has support below J, so n_c commutes with P. For a finite collar D_v containing *all* h_v link factors, completed to full cells, put Π_v=I−∏_{c∈D_v}(1−n_c). The h_v kernel contains the entire local reference tensored with arbitrary exterior. Thus h_vΠ_v=h_v on its domain; the same holds on both sides after compression. Let s=max|D_v|, d=max_c #{v:c∈D_v}. Color collars with L colors, disjoint within each color. The finite-degree lattice permits fixed s,d,L independent of periodic size; use large enough periodic tori that the stencil does not self-wrap.

A normalized input ξ lies in P. Its companion is V_Xξ, with a norm-one local unitary on X commuting with P. O_Y=O_Y† is any norm-one local detector on disjoint Y commuting with P (e.g. a volume threshold, a shape projection, or a local geometric meter). For one input let

    p_ξ(u)=||Q U(u)ξ||²,      p̄_ξ=(1/t)∫₀ᵗ p_ξ(u)du,      t>0.

No cap or test is applied during physical evolution. This is an actual Born probability in an ordinary random-time snapshot, not a trajectory probability for an unmeasured path, nor an integral of generator norms. All edge Casimirs commute, so one can also approach the joint exceedance event by increasing finite readout sets on the infinite graph.

## Collar orthogonality and the weak comparison

For any capped η, Qh_vη is supported on spin configurations with at least one excessive link and all excessive links confined to D_v. Hence outputs are mutually orthogonal for disjoint D_v, even on an entangled input. Cauchy across the L colors, and the commuting-projector inequality Π_v≤Σ_{c∈D_v}n_c, give

    ||QH η||² ≤ L b² Σ_v||Π_vη||² ≤ L d b² <η,Nη>.                    (1)

Summing operator norms before using orthogonality would give a useless factor proportional to the box volume. Finite capped evolution has the auxiliary estimate

    |d <N>/du| ≤ (2bsd/ħ)<N>.

Indeed at v only N_{D_v} contributes to the commutator; both products are supported on Π_v and the commutator norm is ≤2bs. Set D=b√(Ld)/ħ, ω=bsd/ħ. For any test vector w_u following capped evolution on [0,t], differentiating <w_u,U(u)ξ> leaves only the pairing between QH w_u and QU(u)ξ. The key is to retain Q on the *physical* vector instead of taking its norm as one. The finite-volume calculation is justified in operator domains: every globally capped finite-volume vector belongs to Dom(H), and one may equivalently use a weak Duhamel integral. Domain control of H² on the remote detector is unnecessary.

Let η_t=U_J(t)ξ and e=U(t)ξ−η_t. The forward capped comparison gives

    ||e||² ≤ 2D∫₀ᵗ √<η_u,Nη_u> √p_ξ(u) du.

For v=O_Y η_t∈P and w_u=U_J(u−t)v, the same calculation backwards gives

    |<O_Yη_t,e>| ≤ D∫₀ᵗ √<w_u,Nw_u> √p_ξ(u) du.

Here w_0 is not equated to ξ; subtract the exactly constant overlap with U_J(u)ξ. Expanding the true expectation error as 2 Re<O_Yη_t,e>+<e,O_Y e> and using BOTH estimates preserves a square root of p̄ rather than a fourth root. If n₀=<ξ,Nξ> and y is the number of cells touched by Y, the forward Gronwall estimate gives N expectation ≤ n₀e^(2ωt), the detector adds at most y because it commutes with outside n_c and is a contraction, and backward evolution has the same Gronwall factor. We obtain

    |<O>_U^ξ−<O>_J^ξ| ≤ 2Dt e^(ωt) [√n₀+√(n₀e^(2ωt)+y)] √p̄_ξ.       (2)

Equation (2) requires a finite number expectation but does not require all initial defects to be in one local packet.

## Compact states: a polynomial cost, not an exponential in b_J

Suppose ξ can be prepared by a single contraction W_Z on a finite set Z of reference cells. No bound on the physical size or diameter of a connected reference component is needed if Z is not connected; only its cardinality enters. Any normalized pure state on Z with the remaining cells identical to the product reference is of this form, and for a capped target one can make the local preparation cap-preserving. Apply this to each arm with Z enlarged by X. In the capped model the reference is stationary. Thus η_u is a time-evolved local W acting on Ω, whereas w_u is a backward-evolved O multiplied by a forward-evolved W, acting on Ω. Since n_c Ω=0, their n_c norms are bounded by the corresponding one or two local commutators. Starting the bounded-interaction overlap-chain expansion at n_c, a path of m stencils cannot reach a set B at distance exceeding m times a fixed radius, and the number of such paths has bounded branching. Multiplication by 2^(mR−dist(c,B)) on reaching paths yields

    ||[n_c,A_B(u)]|| ≤ C exp(k b |u|/ħ) 2^(−dist∞(c,B)),  ||A_B||≤1.

The support-independent prefactor follows by starting at the single cell c and not summing over target cells; allowing a sum over z∈B of the distance profile is also a valid bound. Clip the site occupation at one. For the product of the two time-evolved contractions use the sum of their commutator bounds, and ||n_c w||²≤||n_c w||≤1. Thus the total is at most the sum over z in the one or two supports of a clipped exponential. With integer radius R=max(0,ceil(log₂ C+kbt/(ħ log 2))), a single profile contributes at most

    (2R+1)^3 + Σ_{j≥1} (24(R+j)^2+2)2^(−j) ≤ 147(R+1)^3.

This uses the actual three-dimensional material graph: an ℓ∞ shell at radius r≥1 has ≤24r²+2 cells per cell type, including on a torus. The weighted quadratic tail is R²+4R+6. Finite sums obey the same upper bound by a positive remainder. Constants absorb the finite cell types/collar sizes. Uniformly in u,

    <η_u,Nη_u> ≤ C |Z| (1+bt/ħ)^3,
    <w_u,Nw_u> ≤ C(|Z|+|Y|) (1+bt/ħ)^3.

For the true two-arm response S=|<O>_U^(V_Xξ)−<O>_U^ξ| and fixed finite support sizes let L_J(t,r)=C_Y exp(kbt/ħ−κr) be the bounded-spin response estimate, r=dist(X,Y). Enlarge Z to cover both preparations and set x=bt/ħ. Inserting the last two estimates in the weak comparisons gives

    S ≤ L_J(t,r) + C √(|Z|+|Y|) x(1+x)^(3/2) √(max_arms p̄).            (3)

Consequently a resolved excess S>L_J forces

    max_arms p̄ ≥ (S−L_J)^2 / [C² (|Z|+|Y|) x²(1+x)^3].

There is no state preparation, feedback, cap test or relay at intermediate times in this statement. Nor does it posit a universal nonzero speed. The comparison LR cone is only an upper bound; no equality for the unrestricted clock is implied.

**Resource scaling at fixed physical ħ, β, Λ and proper time.** For fixed support sizes choose the half-integer J of order c r^(1/5) with sufficiently small c; then the capped LR term decreases exponentially in r and x≤Cr. An order-one physical signal requires that the random-time probability of at least one j>J be at least c' r^(−5), uniformly in system size. Conversely if the two arms have uniformly bounded time-averaged m-th moment of the measured maximum spin for some m>25, then (3) bounds the response by C_t exp(−κ'r)+C'_t r^(-(m−25)/10). The moment is a stated physical condition, not inferred from finite total clock energy; the polynomial and the power 25 are sufficient, not asserted sharp. In particular, a mere large virtual generator entry no longer suffices as an operational exception to bounded-spin propagation.

## Geometric reading, and infinite-volume limits

Let A_v=(1/2)Σ_{e∋v}√[j_e(j_e+1)] in dimensionless spin units, and ν the positive AL volume normalization. On a high-spin link the two distinct endpoints each have A_v≥√[J(J+1)]/2. Unless at least one has a measured degenerate-shape ratio V_v/(ν A_v^(3/2))<η, their sum gives

    V_total ≥ 2νη (√[J(J+1)]/2)^(3/2).

The volume and spin meters used here commute; the lower probability thus also applies to the joint-measurable alternative of large physical volume OR existence of a high-spin link with a shape-degenerate endpoint. Finite volume by itself does not cap spins at trivalent or otherwise degenerate nodes. In the Haar representation, a gauge-invariant preparation supported on V_total≤V_max with every occupied vertex satisfying V_v≥νη A_v^(3/2) has at least four incident positive spins at each occupied vertex: lower invariant valences have zero AL volume. Then A_v≥√3, occupied vertices ≤V_max/(νη 3^(3/4)), and occupied edges ≤3 times that, by cubic degree. Using single-link cells for N bounds n₀ accordingly in (2), even for superpositions of occupied locations. Do not impose this noncollapse condition on the periodic filled-area background itself, whose unchanged cells can have zero volume.

All inequalities above pass to the open-generator infinite graph in both stated reference sectors. First use finitely many local generator terms with full unchanged collars; take compact capped initial changes and the bounded local preparation/detector, so both derivative calculations reduce to finitely many cells. The unclipped positive forms increase to the original self-adjoint sum, giving strong time evolution uniformly on compact intervals as proved in canonical-dust-infinite-proper-time.md. The compressed positive forms likewise yield strong convergence on the capped sector; the bounded-interaction support expansion on the stationary reference gives the same local estimates with constants uniform in generator set. The fixed global Q is bounded, hence the physical probabilities and their time averages pass to the limit. Approximate capped finite-N inputs by finite changed-cell states in the N form norm for (2). No claim on arbitrary periodic limits of the original uncapped operator, no continuum lattice refinement and no assumption of finite total volume density is needed.

**Proof status.** Lean checks the incompatible collar overflow supports, arbitrary finite-color variance identity and positivity, cubic shell and finite weighted-tail budget, and signed one-/two-arm error and endpoint-volume arithmetic. The unbounded-operator comparison, local evolution, probabilistic interpretation and infinite-volume argument are analytic. All test results above concern the original physical positive roots, not a replacement Hamiltonian.
