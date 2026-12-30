[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine periodic half-history trace Gram, mixed Schatten Cauchy, and scalar calibration summability

For the same original pointwise-reflected half decomposition of the ordinary EPRL band, all actual external puncture sectors are represented by their conserved half label indices i,j. The fixed-sector self-adjoint operators T_(ij), their physical phase rephase Phi_(ij), and their actual common shared-data half Kraus operators A_i(t,s,xi) are unchanged. This result concerns complete unmeasured periodic spin-foam histories of those original transfers, not a compression to a few geometric states. At every trace-class integer depth d>=10 the matrix of actual periodic traces is a genuine positive-semidefinite kernel in the half label index:

    Gamma_(ij)(d) = Tr(T_(ij)^d).                             (1)

Consequently for even integers d>=10 the mixed-sector true Schatten norms obey

    ||T_(ij)||_(S_d) <= sqrt(||T_(ii)||_(S_d) ||T_(jj)||_(S_d)), (2)

much stronger than only the previous full operator-norm half-pressure bound. Odd d>=11 has the corresponding absolute trace Cauchy inequality. This is a structural constraint on the actual all-spin periodic transfer across different conserved puncture sectors, without assuming any geometrical top-spectrum closure. It also yields useful exact global summability comparisons for CP-compatible scalar pressure calibrations, while preserving the distinction between normalization conventions and original model amplitudes.

## 1. A legitimate finite endpoint trace Gram, with ALL genuine internal histories retained

At fixed i,j the actual Hilbert space of the full band is direct_sum_s S_2(H_(j,s),H_(i,s)). The true shared seam and common radial/tag datum of one band produce its actual rectangular map X -> sum_(s,xi) A_i(t,s,xi) X_s A_j(t,s,xi)†. For d ordinary full successive bands, let pi label the full genuine path of shared data and shared seam changes at each integer depth, and write A_i(pi) for the product of those actual half operators. Each A_i already sums the genuine four internal radial labels and all their side tags and integrates their actual noncompact data; no splitting of that coherent sum has been performed. The d-step Kraus history representation is the actual unmeasured power, by the proven bounded/strong convergence of the genuine half Kraus maps. We can use the shared history universe for all i,j, with inadmissible combinations zero.

Take any FINITE family of half labels i. At each i choose finite-rank Q_(i,s) on finitely many real common seam blocks, and zero otherwise. In the Hilbert-Schmidt sector (i,j) let P_ij(X)_s=Q_(i,s) X_s Q_(j,s) be the genuine finite matrix-corner projection. Define half-path scalar amplitudes for each actual CLOSED seam path pi (its starting seam s equals its ending seam) by

    a_i(pi)=Tr(Q_(i,s) A_i(pi) Q_(i,s)).

These are finite endpoint matrix traces; no trace of an individual infinite half operator is assumed defined. Intermediate seam blocks and all half internal labels/shape directions are completely unrestricted in these products.

Each vector (a_i(pi)) over the common countable closed history index is square summable. Indeed in an orthonormal finite basis u_a of Q_(i,s), Cauchy-Schwarz gives

    |a_i(pi)|² <= rank(Q_(i,s)) sum_a |<u_a,A_i(pi) u_a>|².

The sum over all genuine closed paths of each displayed squared matrix element is exactly the complete d-step reflected rank-one pairing of the actual physical CP map Phi_ii^d on |u_a><u_a|, which is bounded by rho_i^d. This follows by the positive full Kraus expansion and its bounded strong limit already established, not by separately assuming all path amplitudes have absolutely summable phases. There are finitely many seam blocks and endpoint vectors, so their total is finite.

In the actual orthonormal finite rectangular matrix basis E_ab=|u_(i,a)><u_(j,b)| for P_ij, the Hilbert operator trace term for a path is

    <E_ab, A_i(pi) E_ab A_j(pi)†>_HS
       = <u_(i,a),A_i(pi) u_(i,a)> conjugate(<u_(j,b),A_j(pi) u_(j,b)>).

Summing this finite set of basis vectors gives precisely a_i(pi) conjugate(a_j(pi)); the starting and ending seams must coincide for the trace. The countable sum can be interchanged: at each finite (a,b) use Cauchy-Schwarz of the two square-summable true rank-one history amplitude sequences, then the finite trace sum. This proves the actual finite endpoint trace identity

    Tr(P_ij Phi_(ij)^d P_ij)
          = sum_(closed seam paths pi) a_i(pi) conjugate(a_j(pi)). (3)

In particular the matrix of these finite endpoint traces for arbitrary many chosen half labels is a Hermitian PSD Gram matrix. Importantly the projectors on the two ends of the displayed full operator trace were not insertions at intermediate periods. Thus (3) is about the actual full power Phi^d and cannot be confused with a trace of (P Phi P)^d. No virtual spin or interior Lorentz cutoff or truncated Kraus decomposition is being used. All constants/convergence of the genuine finite endpoint pairing follow from the ordinary map at the chosen fixed h labels.

## 2. Trace-class passage to the entire true physical cyclic sector

By the paired-color-shell-tail proof each actual fixed-h T_(ij) is S_p for p>9. Therefore its dth power for every integer d>=10 is trace class, with the actual physical periodic trace as established. Exhaust each finite-family half space and its genuine seam blocks by increasing finite Q_(i,s). Their corresponding actual rectangular Hilbert corner projections converge strongly to identity: approximate a HS matrix by finite rank vectors and a finite set of seam blocks, then use strong convergence of each underlying Q. For trace-class Phi_(ij)^d the compressed traces on the left side of (3) converge to its full trace by finite rank approximation in trace norm. Because physical rephase by the actual unitary seam phase preserves Hilbert trace, this limit is exactly (1).

Every finite matrix of complete traces Gamma_(ij)(d) is thus the entrywise limit of PSD Gram matrices and itself PSD. This is a true kernel on arbitrary countably many possible half labels (positivity tested on finite subsets, no need for a globally summable Gram trace). In particular

    Gamma_(ii)(d)>=0,
    |Gamma_(ij)(d)|² <= Gamma_(ii)(d) Gamma_(jj)(d).          (4)

No convergence of individual infinite half-history traces, or of the vectors a_i as Q grows, was required; it is the actual FULL trace limit that exists. The result includes all exterior h choices, not just a previously selected geometry ensemble. Its finite-family coherence Gram was extracted from the legitimate complete periodic traces. It proves positivity of the trace diagonal at odd d for the genuine reflected full sector, in agreement with cyclic-pressure-near-spectrum.md, and also a new mixed odd trace inequality.

For even d=2k>=10 all T_(ij) are self-adjoint on their actual physical cap spaces (the already established ordinary reversal), whether or not they individually define a CP map on diagonal half spaces. Hence Gamma_(ij)(d)=sum_lambda |lambda|^d=||T_(ij)||_(S_d)^d, nonnegative. Substituting into (4) yields (2), with all original physical shape and spin degrees retained. This asserts a true entire mixed singular-moment comparison, not equal pressure or principal overlap of those sectors. At odd d>=11 use (4) directly for the signed actual trace. Such full traces are not replaced by absolute weights of uncontracted individual amplitudes; positivity follows from the periodic half-history Gram structure. No assertion at noninteger d is needed for this comparison.

## 3. A summability criterion for CP-compatible half-pressure calibration

Keep the previous mathematical half-pressure normalization conventions explicit. For rho_i=||T_(ii)||>0 define the calibrated block S_(ij)=T_(ij)/sqrt(rho_i rho_j); zero-rho sectors have every true mixed amplitude zero and can be discarded. Let w_i be any bounded nonnegative desired diagonal pressure weights and set S_(ij)^(w)=sqrt(w_i w_j) S_(ij). This is the exact same scalar per-half CP-compatible convention analyzed in absolute-spin-pressure-calibration.md. It is not the original ordinary one-layer amplitude unless the weights undo its normalization appropriately.

For even d>=10 write
    q_i(d)=Tr |T_(ii)/rho_i|^d = ||S_(ii)||_(S_d)^d,
which is finite for each actual fixed h sector. From (2) the complete weighted mixed block satisfies

    ||S_(ij)^(w)||_(S_d)^d
      <= [w_i^(d/2) sqrt(q_i(d))] [w_j^(d/2) sqrt(q_j(d))].  (5)

Hence a genuine sufficient criterion for the whole all-label direct sum to lie in S_d (and thus for every ordinary integer-layer trace of power at least d in this calibration) is

    sum_i w_i^(d/2) sqrt(q_i(d)) < infinity.

The full Schatten d norm to the dth power is then bounded by the SQUARE of this sum. This uses (5) on the actual entire collection of conserved mixed sectors, with nonnegative true even spectral traces; no geometric trace multiplicity is substituted. A separate necessary condition is sum_i w_i^d q_i(d)<infinity, since these are its actual diagonal sectors' spectral d-moments. We do not identify those two conditions as equivalent. They distinguish whole trace summability from merely compactness (w_i tending to zero). For odd d>=11 the trace Gram (4) also bounds the sum of absolute signed individual sector traces by the analogous square if its diagonal trace-based half series converges, but that condition alone is NOT a Schatten trace-class assertion for the entire operator: odd sector traces may involve cancellations internally.

## 4. A rigorous quantitative raw-to-unit pressure comparison while retaining actual coherent mixed sectors

As a mathematical comparison (not a required physical renormalization of the original model), consider choosing w_i=rho_i^theta for some fixed 0<theta<=1 in the compatible half normalization. Then each actual conserved block is simply scaled by a scalar

    S_(ij)^(theta)= T_(ij) / R_(ij)^(1-theta),
      R_(ij)=sqrt(rho_i rho_j)>0.

Its complete ordinary mixed pressure norm obeys ||T_(ij)||<=R_(ij), so every actual singular value sigma in the original block satisfies 0<=sigma<=R_(ij). For any such sigma,

    sigma / R_(ij)^(1-theta) <= sigma^theta

(with zero handled as zero), by the monotonic positive real power 1-theta. The weighted singular values of that same block are exactly those scaled singular values. Across the whole genuine external-color direct sum the real trace of any positive singular power is the sum of those block singular powers, so for every p satisfying theta*p>12 the original raw all-h S_(theta*p) summability of all-puncture-pressure.md gives

    sum_(ij) ||S_(ij)^(theta)||_(S_p)^p
       <= sum_(ij) ||T_(ij)||_(S_(theta*p))^(theta*p) < infinity. (6)

This is a legitimate whole compact CP half-scalar calibration with global Schatten p>12/theta. In particular sufficient integer periodic trace degrees are d>12/theta, in the original raw counting normalization at theta=1 and in this label-scaled comparison for theta<1. It also supplies the explicit once-puncture-face-weighted analogue p>108/(7 theta) by repeating the same singular-value argument with the exact integer multiplicities of that previous weighted direct sum. No interpolation of noncompact group integrals or assumed smooth model with variable theta is used: (6) is just the scalar comparison on the exact same complete operators. When theta tends to zero this sufficient trace threshold diverges; at theta=0 the previously proven true infinite set of unit diagonal pressure eigenvalues makes the global map noncompact and its whole trace powers nongenuine trace-class objects. A bounded fixed nonzero theta still forces the external pressure weights to zero on large h, so the earlier compactness criterion remains satisfied.

This result quantitatively clarifies how far a purely scalar sector calibration can be taken while retaining the complete all-puncture global trace control. It does not choose the proper physical continuum normalization; it never claims the calibrated mixed phases or geometrical state occupation improve beyond the actual exact multiplication. Its raw starting point remains the complete ordinary T_h and its genuine mixed half history operators.

## 5. Verification and scope

PeriodicCrossTraceGram.lean proves the finite total trace bound from pairwise positive Gram limits and a simple squared special case of the scalar pressure interpolation. The finite complex Gram positivity and norm comparison are already available in PrincipalGramComplex/PrincipalSpectralFrame, and the genuine endpoint trace identity (3), countable path summability and trace-class corner passage are explicitly derived above. No periodic spin traces have been numerically summed, and no new physical geometry, noncompact approximation or corrected external paper is introduced. This is an additional actual global spectral/periodic-sewing constraint and a normalization comparison for the same original ordinary LQG spin-foam transfer.
