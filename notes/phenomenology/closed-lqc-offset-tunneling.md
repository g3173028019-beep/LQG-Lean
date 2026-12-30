[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original generic k=1 LQC: exponentially slow physical lattice-offset tunneling in true scalar-clock unitary evolution

CP13 original APSV k=1 model (arXiv:gr-qc/0612104v2 Eq. (2.31), parity/lattice construction in Sec. IV, numerical localization of eigenstates in Sec. V). Follows the rigorous physical turning exclusion in `closed-lqc-physical-turning-confinement.md`. This result concerns the actual nonlocal square-root Hamiltonian and a parity-consistent observable. It is not a statement of finite propagation for sqrt(Theta), a new quantization, or a semiclassical ansatz. Companion Lean checks finite compression and normalization algebra; the operator estimates are analytic.

## 1. Actual physical offset decomposition, not an unphysical orientation superselection

Recall their lattice L_{epsilon}={epsilon+4j:j integer}, and generic 0<epsilon<2 has distinct L_{epsilon},L_{-epsilon}, exchanged by triad parity. The physical parity-invariant Hilbert space on the union is unitarily equivalent to one representative full lattice L_{epsilon}, using the norm-preserving reflected copy. It is crucial not to call sign of v by itself a gauge-invariant observable on the symmetric space. Instead define the parity-invariant two alternatives:

    sector A = (v>0 in L_{epsilon}) union (v<0 in L_{-epsilon});
    sector B = (v<0 in L_{epsilon}) union (v>0 in L_{-epsilon}).

In the positive orientation these are the two different actual positive-volume offset lattices epsilon+4n versus (4-epsilon)+4n. A and B are well-defined multiplication projections Q_A,Q_B on the full parity-symmetric Hilbert space. In its representative L_{epsilon}, they are simply the two signs of the coordinate. The original second-order Θ couples the two by one finite off-diagonal term across the central v-link (or no coupling if its particular coefficient vanishes). All weights are the actual APSV B(v); after sqrt(B) conjugation we are on counting-measure ell². We restrict to generic epsilon: at epsilon=0,2 parity identifies the two tails differently and no independent offset observable of this kind is claimed.

Let Θ be the actual positive selfadjoint physical constraint in this representative. Define Θ_cut to be the direct sum of the two **compressions** to Q_A and Q_B, keeping exact diagonal entries (not a Laplacian with altered boundary row). Then

    Θ = Θ_cut + K,
    K = Q_A Θ Q_B + Q_B Θ Q_A.

K is a bounded finite-rank operator supported on the two joining sites (or a fixed finite central set if they are grouped). The compressions are nonnegative, since their forms are restrictions of the true positive form to the respective subspaces. They are selfadjoint by the closed form construction; Θ_cut=Θ−K on the same operator domain by bounded perturbation. The clock generators H=√Θ and H_cut=√Θ_cut are nonnegative. Unlike Θ, H_cut commutes with Q_A,Q_B exactly on its domain and in its unitary flow.

## 2. Exponential high-frequency decoupling of the true square root

Let P_w =1_{[w,infinity)}(H). The previous packet's genuine low-volume forbidden region proves that for the fixed central-support projection R of K,

    ||R P_w||≤ C exp(-c w)

for all sufficiently high w. This does not require any upper frequency cutoff; the proof used spectral powers Θ^k on finite support and a cut below the true bounce scale. Consequently the same bound holds with K in place of R, apart from a fixed factor.

The operator identity for nonnegative selfadjoint operators evaluated on the high-frequency range is

    (√Θ−√Θ_cut)P_w =
      (1/pi) ∫_0^∞ t^(1/2) (Θ_cut+t)^-1 K (Θ+t)^-1 P_w dt.

This follows from the scalar integral representation sqrt(x)=(1/pi)∫_0∞ t^-1/2 x/(x+t)dt and the resolvent identity; use truncated integrals on the common domain and the convergent bound below. For t>0,

    ||(Θ_cut+t)^-1|| ≤ 1/t,
    ||K(Θ+t)^-1 P_w||
       ≤ C exp(-c w)/(w²+t).

Indeed P_w commutes with the resolvent, and the central high-frequency support bound controls K P_w. Thus the integral is bounded in operator norm on P_w by

    (C exp(-c w)/pi) ∫_0∞ dt/[sqrt(t)(w²+t)]
      = (C/w) exp(-c w).

No analogous finite hopping claim about H itself is used. Even if Θ_cut had a zero eigenvalue, its 1/t estimate is integrable in this resolvent product. The high-frequency square-root bound is therefore an exact implication of the original local constraint and its positive physical clock, not an approximation to the symbol.

Let U(phi)=exp(iH phi), U_cut(phi)=exp(iH_cut phi). For an initially normalized physical state psi with frequency support ≥w and finite spectral band (then initially in both clock domains), Duhamel gives

    ||U(phi)psi - U_cut(phi)psi||
       ≤ C |phi| exp(-c w)/w.

To justify Duhamel, the form domains of Θ and Θ_cut agree under bounded perturbation, hence D(H)=D(H_cut); U(s)psi remains in the physical domain, and the difference on the preserved high-frequency range is bounded as above. Approximation by finite bands extends the norm inequality to the whole P_w subspace. This is uniform in all actual states of that range.

Therefore for any 0<c'<c, every such physical state evolves within exponentially small norm of the exactly offset-decoupled unitary for all |phi|≤exp(c' w); in particular

    ||Q_B U(phi)psi|| ≤ ||Q_B psi|| + C |phi| exp(-c w)/w,

and with A,B swapped as well. If initially concentrated in positive-volume offset A, it cannot develop appreciable amplitude in B until at least exponentially long scalar times within this bound. This is a precise physical transport limitation in the parity-invariant space; not a claim that orientation alone is observable or that the two offsets are exact superselection. The statement allows for eventual tunneling, spectral beats, or isolated coincidences.

## 3. Actual spectral branch approximation (without assumed gap spacing)

For every normalized eigenvector Θ u=w² u of high positive frequency w, the same central estimate gives

    ||(Θ_cut-w²)u||=||Ku||≤C exp(-c w).

Since Θ_cut is confining with discrete spectrum, there is an eigenvalue z² in its split spectrum satisfying |z²-w²|≤C exp(-c w). Nonnegative z and w>0 imply

    |z-w| ≤ (C/w) exp(-c w),

and for any tolerance d>0 the norm outside the split spectral projection |z²-w²|≤d is ≤C exp(-c w)/d. The converse follows equally: the split operator has the same bulk row structure, its own finite-power low-volume exclusion (no central joining edge is needed for that proof), and thus split high-frequency eigenstates have exponentially small residual under the exact joined constraint. Consequently the high-frequency spectra of the actual generic sector and the union of the two half-lattice offset branch spectra are mutually exponentially close as sets. This does **not** assert that a branch-specific eigenvalue is simple, that all levels can be bijectively paired without a gap estimate, or that the two offset branch spectra coincide. These distinctions matter since the source's numerical result shows different orientation-localized eigenfunctions at alternating levels.

The source's larger generic frequency density is thus physically interpreted: the integrated count indeed contains two actual tail branches; their coupling is exponentially suppressed on high-frequency states, not merely assumed absent in a continuum limit. Within each branch the classical-effective full scalar-clock period grows logarithmically from the earlier packet, so for high frequency the lower bound on the inter-branch transport time is parametrically much longer than one such cycle. This does not prove coherent-state tracking over that many cycles or no dispersion within one branch. It does show genuine physical offset retention for the exact quantum clock on those timescales, in the specified generic sector.

## Status

Finite Lean leaves verify compression cross terms and square-gap/parity normalization identities. The infinite-dimensional operator bounds rely on the already proved actual low-volume Jacobi estimate, bounded finite-rank compression difference, and positive selfadjoint functional calculus. No new physical assumptions about graph marks, dust clocks or the Planck-scale continuum have been added.
