[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

> **Resolution (independent audit PASS, 2026-12-31):** Finite-path exterior-vacuum example restored, conditional gradient/support and ESA assumptions unchanged. See [the verified vacuum-only repair](hll-actual-vacuum-outer-bridge.md). The following warning is retained as historical audit, not the final status.

> **Scope correction (CP18, 2026-12-31):** Finite-block Schur hierarchy and conditional domain result remain; any explicit uniform vacuum/low-patch trajectory relying on complete vacuum projection is PENDING. See [outer endpoint audit](cp18-outer-endpoint-correction.md).

# True two-layer geometric projection from the original scalar potential and momentum in HLL

The massless scalar momentum displacement projects onto the actual signed inverse-volume kernel, which we proved can contain **positive** ordinary volume. This packet develops the distinct matter-potential option already permitted by the original Han–Liu 2101.07659v1 Eq.(2.66): take U₂(φ)=g φ¹² with g>0 and U₁=0 (and zero cosmological term), then apply physical scalar coordinate and momentum Weyl displacements of different heights. This is not the massless model and does not assert equivalence to it. The hierarchy derives a genuine two-layer positive-volume and signed-inverse-volume projection from the exact fine source, rather than adding an artificial geometric penalty. It provides actual control of the exterior ordinary volume for arbitrary projected dynamics, while retaining the true zero-volume wire channel and a nonzero fixed-macroscopic-area/volume coarse initial code. The remaining projected area and long-time coarse curvature dynamics are explicitly not inferred just from this control.

## 1. Exact physical mixed displacement and scales

Fix original β,hbar and any finite fine graph. Let S_V be the exterior high-field sites; choose real profile f_v equal to 1 there and 0 on the retained low-anchor region and collar. Let S_D be the high-momentum sites, containing S_V and also *every vertex affected by a nonzero spatial difference Δf* (the adjacent low-side boundary), but disjoint from the interior low anchors. Choose real profile χ_v supported on S_D, with nonzero bounded positive squares chosen generically to avoid the countable finite-color eigenvalue cancellation hyperplanes of the different commuting vertex D_v. A symmetric choice of the **sets** S_V,S_D may be made for the reflection/extension argument; their generic weights need not be symmetric.

Use the genuine scalar Weyl displacement W_L with simultaneous shifts
    φ_v → φ_v + Φ_* L f_v,   π_v → π_v + Π_* L^5 χ_v,
with fixed nonzero field and momentum units and scalar L→∞. The Weyl order only changes a central scalar phase. W_L is a physical unitary preserving the true finite-spin/Schwartz core. Crucially the original unsign-weighted potential U₂ term in (2.66) multiplies the actual **positive ordinary** AL volume V_v. The displaced original Hamiltonian H_L=W_L† H_0 W_L therefore has on the exact original core
    H_L = F_L(φ)+H_0+L^5 L_χ+L² T₂+L T₁,
    F_L(φ)= g Σ_v V_v[(φ_v+Φ_* L f_v)^12−φ_v^12] + L^10 B,
    A= g Φ_*^12 Σ_v f_v^12 V_v ≥0,
    B= (Π_*²/2) Σ_v χ_v² D_v .
Here H_0 is the full **original nonzero U₂ source before displacement**, L_χ is the preceding linear momentum term with units, and T₂,T₁ are the exact gradient-square/linear cross terms from shifting the real scalar position in (2.66). T₂ is geometry-only and T₁ linear in the undisturbed scalar configuration. They are supported only at sites in S_D with a nonzero difference of f. H_0 and all these words preserve our finite physical core; H_L is its genuine conjugated self-adjoint realization, not a proposed replacement leading generator. The leading powers are L¹² A, L¹⁰ B and the *second-order* layer L⁸.

The geometric V_v and D_v in general do not commute at the same vertex (the just-proved positive-volume D-kernel already warns against conflating them). We use their exact finite-block operators, not their expectations.

## 2. Exact positive virtual layer in the finite-block complement

Work first on any finite set of fixed physical edge-color blocks, preserved by A,B. In the finite weighted Gauss intertwiner space let P₀=ker A, Q₀=1−P₀. Positivity of A gives
    P₀= common projector onto V_v=0 at every v in S_V.
Every lower shifted potential coefficient is a sum of the same positive volume operators times scalar functions, hence annihilates P₀ and acts only in Q₀. It is also block diagonal relative to P₀,Q₀; this is valid despite noncommutation with B. In a fixed finite block the positive restriction A_Q₀ has strictly positive smallest eigenvalue (unless Q₀ is empty).

Inside P₀ put B₀₀=P₀ B P₀ and P₁=ker B₀₀ (projector in P₀) and Q₁=P₀−P₁. Eliminate Q₀ by the actual finite-dimensional Schur complement of F_L, at a fixed scalar position φ with |φ_v|≤L^δ for some 0<δ<1; fixed constants/units may be absorbed. Its Q₀ block is
    Q₀ F_L Q₀ = L^12 [A_Q₀ + O(L^(-1+δ)) + L^-2 Q₀ B Q₀]
uniformly in that scalar region, invertible for large L. The off-diagonal block is exactly L¹⁰ Q₀ B P₀. The Schur on P₀ is therefore
    S_L = L^10 B₀₀ − L^8 C_L,
    C_L = P₀ B Q₀ [A_Q₀+o(1)]^-1 Q₀ B P₀
          → C₀:=P₀ B Q₀ A_Q₀^-1 Q₀ B P₀ ≥0.
The expansion retains the original volume and momentum source coefficients. It is an actual leading **negative semidefinite virtual self-energy** induced by the positive volume denominator, with real scale L⁸; no gap assumption on the signed B is needed beyond its finite block.

Now eliminate Q₁, whose leading L¹⁰ B₀₀|_Q₁ is invertible. On P₁ the resulting effective fast operator is
    −L^8 C + o(L^8),   C=P₁ C₀ P₁ ≥0,
where the correction caused by the Q₁ block is O(L⁶); possible lower-potential coefficient corrections are o(L⁸) uniformly on the chosen scalar region. Crucially its kernel is exact on the last intended projector:
    P_* = ker(C|_{P₁}) = ker A ∩ ker B.
Indeed for ψ∈P₁, P₀ B ψ=0 and
    ⟨ψ,C ψ⟩=|| A_Q₀^-1/2 Q₀ B ψ||²,
so C ψ=0 iff Q₀ B ψ=0 iff Bψ=0. Thus no commutation between D and V was assumed. The second virtual layer suppresses not only the projected signed D matrix but also **its transitions out of the ordinary AL zero-volume kernel**. This is precisely the missing positivity which the original massless signed inverse-volume projection alone lacked.

Because different D_v act on commuting endpoint factors, the chosen spectral nonresonant χ makes ker B the simultaneous kernel D_v=0 on S_D. Hence P_* imposes actual V_v=0 throughout the chosen exterior and actual D_v=0 throughout the exterior plus its inner boundary. This is a local physical spectral condition, not artificially replacing D by V. It survives the j=1 example of a nonzero ordinary volume in D's zero space: that state is now excluded from the high-field exterior by V's positive layer, which is a legitimate change of matter preparation and physical potential. The final P_* is an actual product of local common-kernel projectors vertexwise on each edge-color block.

On P_* every coefficient in the entire large shifted potential vanishes and B vanishes, so F_L P_*=0 **exactly** for every scalar position, not just asymptotically. Also L_χ P_*=0. Each G_v^{ij} of the true gradient is the symmetrized original signed inverse-volume word times its based symmetric flux-Gram coefficient; in either physical convention I_v of (2.65) is Hermitian after its stated signed alternating trace (reversing its order exactly reverses the sign and the factors supply i), thus the actual symmetric coefficient is Sym(D_v M_v^{ij}) times the fixed real units. When D_v annihilates both projected sides, its compression vanishes regardless its noncommutativity with M. By the choice S_D includes every shifted-gradient contributing center, hence
    P_* T₂ P_* = P_* T₁ P_*=0.
Thus the exact final **compressed source at all L** equals K₀=P_* H_0 P_* on its actual projected finite core. No momentum or gradient parameter remains in its within-kernel physical action.

## 3. Actual finite-core inverse, including lower potential coefficients and scalar derivatives

For the quantum scalar position variables one cannot simply use a fixed constant bulk denominator and drop lower high-potential powers: their size L¹¹ etc. may exceed the L⁸ virtual layer. The above block inverse includes their true dependence. On any fixed finite color space and |φ_v|≤L^δ, each leading positive A block gap and the nonzero gap of B₀₀, C on the corresponding complements are finite. The block inversions just proved imply that F_L has kernel P_* and inverse R_L on Q_*=1−P_* for sufficiently large L, with uniform estimates on the scalar cut region
    ||R_L||≤C L^-8,
    ||R_L Q₀||+||Q₀ R_L||≤C L^-10,
    ||Q₀ R_L Q₀||≤C L^-12 .
For the off-diagonal estimates use the Schur block formula: the Q₀-P₀ mixing carries L¹⁰ times the L^-12 A inverse, multiplying the L^-8 retained inverse; the Q₀-Q₀ correction has two such factors. These estimates also hold with absent blocks omitted. All constants may depend on the finite graph and chosen finite blocks, not on L. The derivatives of F_L with respect to the scalar coordinates are supported entirely between Q₀ factors, with first derivative O(L¹¹), second O(L¹⁰) on the scalar region. Thus ∂ R_L=−R_L(∂F_L)R_L gives O(L^-9) from the better Q₀ offdiagonal estimates, and second derivatives give O(L^-10) (for two first derivatives use the middle Q₀R_LQ₀ = O(L^-12)). This is essential for the actual scalar momentum derivative terms.

Choose smooth scalar cutoffs Ξ_L equal to one on |φ_v|≤L^δ/2 and zero outside |φ_v|≤L^δ, with bounded derivatives scaling accordingly. For any fixed physical Q_* finite-color/Schwartz core vector w let
    C_L w(φ)= R_L(φ) Ξ_L(φ) w(φ).
The corrected spin blocks are finite and all coefficient functions are smooth on the cut region, so C_L returns the genuine finite-spin Schwartz core. Bounds above, including derivatives, give O(L^-8) in each of the finitely many polynomial weighted scalar Sobolev norms needed by H_0 and the other words. F_L C_L w=Ξ_L w→w with any required polynomial tail improvement. The remainder H_L−F_L has largest growing order L^5 from first momentum derivatives; actual gradient cross terms are L²,L, and H_0, including the unshifted scalar polynomial potential, has finite norms on these inputs. Thus
    C_L w→0,   H_L C_L w→w .
There is no assumption that large scalar operators are globally bounded or that A has a global spin gap; only genuine finite-core approximants are used.

For a physical projected core vector ψ∈P_*D, F_L ψ=L_χ ψ=0. Set
    w_L = Q_* H_0 ψ + L² T₂ ψ + L T₁ ψ ∈ Q_* D,
    ψ_L = ψ − C_L w_L .
This correction has norm O(L^-6) and lies in the true full core. Its multiplication by the largest remaining L^5 momentum term is O(L^-1), tending to zero; the other residuals are smaller. The Schwartz cutoff error on w_L tends to zero even after its powers of L. It follows that
    ψ_L→ψ,    H_L ψ_L→P_* H_0 ψ.
This exhibits the actual two-layer projected domain graph, including the genuine virtual L⁸ positive operator, with no invented wall acting on angular momentum.

Exactly the dense-range strong-resolvent argument of [the momentum Zeno result](hll-actual-momentum-zeno-resolvent.md) now applies to these graph approximants if K=closure(K₀) is self-adjoint on P_* H. Complement test vectors use C_L w; P_* test vectors use ψ_L. One obtains the generalized strong resolvent onto P_*(K−z)^−1P_* and the uniform-in-fixed-proper-time strong unitary convergence on P_* initial data. On an arbitrary resolving graph N the finite spin gap constants may be as small as needed; choose L_N sufficiently large after that graph to make the desired finite-time error vanish. No graph-uniform spectral gap is assumed. For symmetric high field/momentum site sets, the original coordinate inversion and ordinary conjugation have the same sign action on the Λ=0 gravitational and signed scalar words, both preserving the real unsigned U₂ volume potential. Their antiunitary product commutes with H_0 and leaves the actual P_* vertex conditions invariant. The projected symmetric K₀ therefore has equal deficiency indices and some self-adjoint extensions. Essential self-adjointness or selection of a particular projected extension remains a separate condition. As in the preceding massless results, bounded controlled *finite-time core paths* in P_* can instead be implemented directly by the same time-dependent corrected-path Duhamel estimate without making that essential-self-adjointness assumption.

## 4. Actual fixed-area nonzero-volume initial geometry and true projected wire motion

Take a genuine fixed-size coarse spin network represented by actual fine chains (e.g. the two rectangular coarse Wilson contours intersecting at an anchor from the preceding positive-volume packet). Keep the finite nonzero-AL-volume anchors within the low interior f=χ=0. On the long exterior chains all vertices are initially bivalent with V=D=0. Thus the whole coarse geometry (also an arbitrary finite code superposition with these anchor locations) lies in P_* even if the anchor intertwiner is not a D eigenvector. The actual integrated transverse area Abar_N is fixed and nonzero by its uniform chain color and fixed material contour length; the true total positive volume lies initially in the finite anchor set with the selected nontrivial physical distribution. This is an actual fixed macroscopic geometry state in the two-layer physical source projection, not vacuum with an assigned coarse readout.

**Exterior physical volume control is now exact.** Every state in the genuine projected Hilbert has V_v=0 at every exterior vertex, even when the actual projected source changes its graph there, and even if those states would have been positive-volume D-kernel states in the massless momentum-only model. Thus any qualifying entire projected proper-time evolution keeps the absolute total volume supported on the retained low anchors/collar. If their total volume law is bounded on the finite interval, the physical projected total volume is bounded uniformly. The actual high-displacement original dynamics transfer these bounded volume probability laws via the strong unitary limit or controlled finite paths. As before rare unbounded tails of the full unprojected state require separate estimates; the probability of a positive exterior volume event tends to zero by norm comparison. This gives a genuine matter-dependent geometric protection mechanism not present in the pure massless D projection.

The earlier explicitly verified [zero-volume projected wire detour](hll-actual-projected-wire-detour.md) survives **unchanged** through this stronger projection: both bivalent configurations and its true trivalent intermediate have D=V=0 at every involved high site. The original gravitational Lorentzian and Euclidean matrix elements are still exactly present in K₀, while the new real potential Vφ¹² contributes zero on those high-site target words (its center features also cannot cancel their nonzero parity-changing elements). Hence genuine projected zero-volume area/connection motion is not artificially frozen. O(N) separated local wire detours still carry a uniformly bounded positive total area average, with exactly zero exterior volume throughout the selected configuration family. The actual coarse anchor's positive volume is left free by the low-site source. Physical relational coarse Wilson path readouts remain available from the original fine holonomy products and marker/dressed geometry structure already constructed; no T-dependent forced decoder is inserted in this two-layer mechanism.

This does not establish that the entire projected wire flow stays in that finite detour family or that its full noncontractible/coarse curvature dynamics have already converged. Area expectation or higher spin control needs an independent theorem for the actual volume-zero/inverse-volume-zero projected source; positive exterior volume is now removed exactly, but trivalent zero-volume spin labels can grow. Its local wire motion is genuine, not regularity assumed by changing H. Full reconstruction of a genuine fixed-material-torus macroscopic GR trajectory still needs that projected area/curvature/clock theory (and its projected boundary-domain choice), while finite controlled local/adaptive retained-regulator dynamics are already accessible. Unlike a formal penalty, the two-layer reduction and its operator scales are derived directly from the complete original permitted nonzero U₂ matter Hamiltonian, at unchanged ℏ and proper time. The massless branch cannot simply inherit the positive A layer by taking this matter coupling to zero; the new limit is singular in the choice and displacement of its physical potential.

**Verification.** The Lean leaf checks the exact hierarchy exponents, positive-kernel algebra and derivative margins. The block Schur, weighted spectral core inverse, actual shifted potential/momentum/gradient words, Weyl-domain estimates, strong-resolvent condition and physical projected volume law are analytic.
