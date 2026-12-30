[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual full HLL flat linearized constraint rank and common two-clock fluctuation rigging

On the original odd periodic cubic graph, the full Lorentzian Gaussian and Brown positive clocks have a well-defined common **linearized fluctuation** constraint theory at the regular flat homogeneous point. The exact Gauss-reduced rank is four independent scalar/vector constraints per nonzero lattice Fourier momentum, leaving two canonical physical degrees per such mode and six homogeneous metric degrees. The two genuine noncompact Gaussian-smoothed clock filters give a positive, renormalized and nontrivial simultaneous rigging at this fluctuation scale. It is a limit taken from the actual original operators and their positive adjoint products, not a linearized Hamiltonian substituted for a full operator. No full nonlinear first-class closure, propagator dispersion on this entire quotient, finite-volume normalizable point atom, or strict inverse-volume domain is claimed.

## 1. Full actual linearized rank, preserving Gauss and vector covariance

Fix odd periodic side n≥9, N_v=n³, 3N_v edges, Λ=0, β>0. On each oriented positive link put h=I and homogeneous nonsingular positive-oriented normalized flux P_i (any invertible material coframe, not necessarily orthogonal). The true Gauss law holds; every curvature plaquette vanishes, and the true K gradient Y=0 by the homogeneous discrete curl identity of canonical-dust-general-homogeneous-flat-kernel.md. Thus the full Lorentzian scalar F and vector D vanish; moreover their momentum differentials vanish at this point, as in the preceding flat metric moduli proof. The quadratic two-K Lorentz term has zero first differential there. All first derivatives of the actual F,D come from the original curvature clover.

At real Bloch covector k in dimensionless midpoint convention let s_i=sin k_i, C_ii=cos(k_i/2) and J_ij=epsilon_imj s_m. The true linearized clover formula previously derived from the four signed actual plaquettes is

    δB = (i/2) J C δa ,

with material rows and internal columns. Let E=√(|det P|) P^(-T) be the actual nonzero coframe, up to its fixed physical normalization. The original linearized scalar and vector are nonzero fixed multiples of

    L_C = sum_i δB_i · E_i,
    L_D = sum_i δB_i × E_i.

All quantities here are on the actual full graph, not a translation-fixed subspace of perturbations. The vector can be identified with material components by the same real invertible local momentum-frame dressing used in the earlier Gauss calculus. At the point D=0 the derivative of this dressing multiplies zero, so its rank and linear commutators are those of the bare covariant differential with the invertible frame.

Since n is odd, C is invertible at every Fourier mode and s=0 iff k=0. At k≠0 J has rank two and image s^perp in the complexified material space. Accordingly every 3×3 complex δB with s^T δB=0 is in the image of the true curvature differential. On this six-dimensional image the four scalar/vector linear constraints have rank exactly four. Indeed let α∈C and v∈C³ define a linear relation. Its coefficient rows are α E_i+E_i×v; annihilating every δB with s^TδB=0 forces the coefficient matrix to be s⊗u for some u, of rank ≤1. Invertible E reduces this to rank(α I+[v]_×)≤1. If α≠0, the symmetric part obtained by adding its transpose has rank three, whereas a sum of two rank-one matrices has rank ≤2: impossible. If α=0, a nonzero three-dimensional skew matrix has rank two also over C (a nonzero offdiagonal entry gives a nonzero 2×2 principal minor). Therefore α=0,v=0 and rank is four. This uses the actual invertible E, including all nonorthogonal moduli, not TT gauge imposed before differentiating. At k=0 the curvature differential and all four linearized constraints vanish exactly.

These ranks are unchanged by true Gauss reduction. At nonzero k the lattice Gauss variation in δP has the incidence coefficients 1−exp(−ik_i), at least one nonzero, so any δa can be completed by solving three linear Gauss equations for a corresponding δP_i. The additional connection terms in linearized Gauss are thereby exactly canceled. The pure vertex-gauge δa_i midpoint variations are proportional to sin(k_i/2) times the internal gauge amplitude, hence enter J C through J s=0. They are already in the constraint kernel and do not reduce its rank. At k=0 the linear Gauss δa part is a sum of P_i×δa_i terms, surjective because nonparallel row fluxes span space; gauge tangent δP is three-dimensional and the scalar/vector differential remains identically zero. The full phase-space stabilizer is the global center, as all nondegenerate local fluxes are fixed only by center rotations and the link graph is connected. Thus the exact reduced phase-space dimension is 2d=12N_v and the Gauss moment-map reduction is regular near this phase point even though its configuration coordinate orbit at h=I alone has a larger stabilizer.

There are r=4(N_v−1) independent REAL scalar/vector linear constraints: reality pairs opposite Fourier modes, and the real rank is the sum of the complex-character ranks on the complexified real field space. Their covectors form an isotropic subspace of the dual of the true reduced tangent symplectic space, because the original first differentials are entirely connection variations and true link configuration coordinates mutually Poisson commute. Gauge-invariant frame dressing of zero covariant D does not change these first brackets. This is genuine **linearized** first-class closure, independent of the nonzero full nested bracket already proved at the same phase point. Symplectic linear algebra gives canonical tangent coordinates (x,y; ξ,η) with x∈R^r and y∈R^(d−r), in which the entire constraint list consists of real linear forms ℓ_r(x), collectively injective as a map of x.

Consequently on each nonzero Fourier mode there are six Gauss-reduced canonical pairs and four independent commuting linearized constraint directions, leaving two canonical pairs on the linearized physical quotient. At zero momentum there are six and none of the four additional first-order constraints. The total physical configuration-polarization dimension is d−r=2N_v+4. This counts genuine physical tangent degrees on the native odd graph. It is not a proof of dynamical wave propagation or the exact dispersion of every finite-frequency mode. Even-size Nyquist/checkerboard degeneracies are not included in the rank assertion.

## 2. True fixed-action fluctuation operators and both positive roots

Set auxiliary action ratio t→0 at fixed microscopic ħ₀ and fixed graph. Use the exact momentum-frame gauge slice and invariant Fourier packet lift of the audited canonical-dust-essential-spectrum.md and canonical-dust-flat-metric-moduli-vacuum-representation.md, but now take the balanced t^(1/2) widths in all independent fluctuation coordinates. The phase-space slice is regular by its nonparallel flux frame, even at exactly identity connection. Let I_t be the resulting bounded identification from the tangent Schrödinger L²(R^d) into the genuine Gauss Hilbert space: local half-density coordinate/Fourier unitary dilation, smooth interior cutoff, exact invariant gauge lift and finally an exact broad finite spin projection. Choose the local chart fixed before t→0. On Schwartz tests it is asymptotically isometric, and its operator norms are uniformly bounded (local restriction/extension and cutoffs, then spin projection). The linear symplectic change that made the commuting covectors x coordinates is implemented by the usual tangent metaplectic unitary before this embedding. For the finite covariant vector output use the same momentum-frame identification of the actual auxiliary color fiber. These constructions are the original graph's Gauss-packet calculus, not a fictitious reduced graph.

On the balanced dilated Schwartz core the genuine auxiliary signed words have the expansion

    W_(r,t) I_t f = √t I_t ℓ_r f + O_f(t)

with the obvious frame bundle target identification for vector rows. Their true formal adjoints have the matching real linear leading operators. This uses the first nonzero Taylor derivatives from §1, all higher Taylor terms costing t, and the same exact localized volume spectral calculus and full finite-word tail controls as the earlier packet proofs. Errors remain O(√t) after dividing by √t, and the expansion is stable under each fixed complete signed-word composition on dilated Schwartz seminorms. Since the original physical W_(r,phys)=t^-1/2 W_(r,t) exactly at Λ=0, these are the literal fixed-Planck words, with no change of constraint ordering.

On each site let T_F denote its true closed signed radicand primitive, S_F=T_F^* T_F, and h_F=S_F^(1/4) for the original positive prescription. The complete physical signed-adjoint products on actual finite test vectors give

    S_(G,v) I_t f → I_t (ℓ_(C,v)^2)^2 f,
    S_(B,v) I_t f → I_t (ℓ_(C,v)^2−sum_a ℓ_(D,a,v)^2)^2 f

in difference norm, allowing the source's fixed vector normalization in ℓ_D. The convergence uses the actual full formal adjoint compositions on finite spin tests (true closure action there), not squaring a signed symbol in place of taking the original adjoint product. The limiting linear constraint operators commute strongly and are real multiplication in x, so their products have precisely the displayed scalar functions. This handles the original Gaussian and the actual Brown absolute-root prescription also near its zero; no positive ordinary timelike matter density assumption is needed at the tangent origin.

Here is the domain-safe strong intertwining argument. The limiting S operators are nonnegative multiplication by degree-four polynomials, with Schwartz core. For z nonreal and f in that core the actual resolvent identity yields

    (S_F−z)^(-1) I_t (S_lim−z)f − I_t f
       = (S_F−z)^(-1) [I_t S_lim f−S_F I_t f] →0.

As (S_lim−z) maps the core densely, the resolvent identification extends strongly to all tangent vectors using uniform boundedness of I_t. Bounded C_0 spectral functions intertwine by the resolvent algebra and uniform approximation. For the unbounded positive fourth-root action on a Schwartz f, the high spectral tail x>M has squared root action bounded by M^-3/2 times ||S_F I_t f||², uniformly bounded here; the same holds for the limiting polynomial. Thus compactly supported smooth approximations to x^(1/4) prove true root intertwining in norm on this core. Finite summation gives the literal closed-form-sum H_F action convergence on I_t f, since each finite-spin test lies in all local root operator domains and its genuine H_F action is their sum.

The resulting limiting total multiplication operators are

    H_G^lin(x)=sum_v |ℓ_(C,v)(x)|,
    H_B^lin(x)=sum_v sqrt(|ℓ_(C,v)(x)^2−sum_a ℓ_(D,a,v)(x)^2|).

Schwartz vectors are a core for these continuous at-most-linear-growth multiplication operators (truncate then smooth). Repeating the resolvent intertwining argument for the true total H_F and these limits therefore proves genuine strong intertwining of bounded C_0 physical spectral functions. In particular every finite-width Gaussian clock average below intertwines. For the actual unitary group on compact times one may similarly use the spectral-function approximation on finite energy strips, with tails controlled by the bounded genuine H_F action on core vectors, then density. No assumption that the original two whole Hilbert operators commute or share a signed product domain was made. They commute only in the displayed tangent limit.

## 3. Genuine simultaneous physical rigging of the two actual noncompact clocks

For each real width L>0 and F=G,B define the original positive clock filter by its genuine unitary average

    A_F(L)=∫_R exp(−T²/(2L²)) exp(−i T H_F/ħ₀) dT/(√(2π)L)
          =exp(−L²H_F²/(2ħ₀²)).

This is a bounded strong integral and exact spectral identity. Take the actual positive palindromic filter B_L=A_G(L) A_B(L) A_G(L); no joint two-parameter group of the original constraints is asserted. By the preceding strong intertwining, for each fixed L its matrix elements on the actual lifted tests converge to the tangent positive multiplication filter

    exp(−L² Q(x)),
    Q(x)=[2(H_G^lin(x))²+(H_B^lin(x))²]/(2ħ₀²).

The real homogeneous degree-two continuous Q obeys c|x|²≤Q(x)≤C|x|². Indeed H_G^lin=0 implies every scalar linear constraint zero, and then H_B^lin=0 forces every vector linear constraint zero. By the exact rank calculation their collective zero set in the x coordinate space is only x=0. Compactness of its unit sphere and linear growth give the bounds, including at the Brown absolute-root cusp. This argument uses both actual clocks' complete positive local sums, not an inference from either one's individual zero.

Set c_Q=∫_(R^r) exp(−Q(u))du∈(0,∞). For Schwartz f,g on the tangent Hilbert space, the positive renormalized true clock pairing obeys the ordered limit

    lim_(L→∞) (L^r/c_Q) lim_(t→0) <I_t f, B_L I_t g>
       = ∫_(R^(d−r)) conjugate(f(0,y)) g(0,y) dy.

After the fixed-L strong operator comparison, the rescaling u=Lx gives the result by dominated convergence with the actual Gaussian bound on Q and Schwartz decay in y. There is no simultaneous uncontrolled t,L limit. One may choose a diagonal on any fixed finite list of tests, choosing t sufficiently fine for each already specified L and its normalization. The normalization is the one required by the continuous constraint directions, not a claim that B_L itself converges to an original point atom with this normalization.

The limiting nonnegative form quotients precisely by the null evaluations f(0,y)=0 and its completion is L²(R^(2N_v+4)), since restrictions of Schwartz product tests are dense there. This is the **genuine linearized physical Hilbert** from the actual two real clock filters and the actual full independent scalar/vector linear constraints. Its standard residual tangent Weyl algebra acts on the unconstrained canonical pairs y,η: corresponding linear generators commute with the tangent constraints and preserve this evaluation rigging. They may also be read from actual regular-chart fluctuation probes: for a smooth compactly localized real gauge-invariant Darboux function b whose differential is the chosen residual linear form, the bounded self-adjoint localized semiclassical quantization of (b−b(center))/√t on the true momentum-frame chart converges on the embedded Schwartz tests to that tangent linear generator. The same core-resolvent argument gives its bounded Weyl exponentials in the limit. This recovers the ordinary tangent canonical algebra representation without declaring these localized probes to be exact global nonlinear Dirac observables.

The physical states in this result are distributional in the independent tangent constraint variables; no normalizable point zero in the original graph Hilbert space follows. The absolute physical geometry around which the fluctuations were defined grows with t^-3/2 volume under the true same-space fixed-Planck scaling. The original full nonlinear first-class algebra, true absolute strict-output common-domain near-zero construction, actual finite-volume point atom, nonlinear placement of physical degrees, and all unmeasured continuum dynamics are not proved by this fluctuation rigging.

Verification: Lean checks the exact dual linear rank algebra, finite degree/rank count and Gaussian scaling arithmetic. The actual discrete connection/Gauss derivative, true complete product and root convergence, and positive renormalized noncompact clock rigging are analytic.
