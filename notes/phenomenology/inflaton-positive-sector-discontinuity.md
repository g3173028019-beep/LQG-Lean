[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massive flat inflaton: maximal positive-slice projection discontinuity and absence of unrestricted bounded scalar Cauchy dynamics

CP13 original hybrid flat LQC [arXiv:1307.5222](https://arxiv.org/pdf/1307.5222), exact homogeneous source Eqs. (43)–(46), following `inflaton-instantaneous-clock-domain.md`. The actual original subcritical slice operator in the source densitized counting-measure space is

    J_g=J_0-g n²,
    (J_0 u)_n=2 n² u_n-a_n u_(n+1)-a_(n-1)u_(n-1),
    a_n=(n+1/2)sqrt(n(n+1)), a_0=0,
    g=g(phi)=16L²m²phi²/(12piG), 0<g<4.

Here every original finite-core row is exact, no new source. The true homogeneous equation is ∂_phi² u + a J_{g(phi)}u=0, a=12piG. The prior analysis established limit-circle slices, discrete spectrum upon choosing extension, no common self-adjoint domain, and non-Lipschitz instantaneous eigenvectors. The present two further results concern the **whole positive spectral sector** and a precisely defined unrestricted Hilbert Cauchy problem. They do not assert failure of the source volume recurrence or its perturbative clock ansatz. Companion Lean is finite algebra.

## 1. The positive-frequency slice projections differ in operator norm by exactly one

For any g,h with 0<g<h<4, take arbitrary actual self-adjoint extensions A_g and A_h of the original finite-support operators; denote P_g^+=1_{(0,infinity)}(A_g), P_h^+ similarly. Claim:

    ||P_g^+ - P_h^+||=1.

Proof does not rely on comparing eigenvalue labels across different extensions. Select one angle k∈(0,pi) with 4sin²(k/2)=(g+h)/2. Such exists in the subcritical interval. Use a normalized smooth compact-support packet of width sqrt(N), centered at large N, carrier exp(i k n):

    u_N,n = Z_N^-1 N^-1/4 chi((n-N)/sqrt(N)) exp(i k n).

Actual B-weight or densitized norm here is the source counting-measure physical initial-data space as in the previous packet. Every vector u_N is in the exact common finite-support domain of all extensions. The original coefficients a_n~n² and a_(n-1)~n² imply directly

    ||[A_g - (4sin²(k/2)-g) N²] u_N|| = O(N^(3/2)),
    ||[A_h - (4sin²(k/2)-h) N²] u_N|| = O(N^(3/2)).

Indeed the row coefficient variation across the packet costs O(N sqrt(N)); replacing adjacent envelopes by the carrier times the central envelope costs O(N²/sqrt(N)); the exact O(N) subleading coefficient is smaller. This is uniform for fixed g,h. The two reference squared energies are respectively +(h-g)N²/2 and -(h-g)N²/2. Spectral theorem hence gives

    ||(1-P_g^+) u_N|| ≤ C/[(h-g) sqrt(N)],
    ||P_h^+ u_N|| ≤ C/[(h-g) sqrt(N)],

with zero eigenvalues included appropriately in the complementary projections. Therefore ||(P_g^+-P_h^+)u_N||→1. Any two orthogonal projections satisfy norm of difference at most one, completing the exact norm identity.

In particular, for any nonzero subcritical scalar-field change that changes phi², the true instantaneous positive spectral subspace is maximally separated in operator-norm topology, irrespective of the unspecified boundary extension. The result applies for arbitrarily small change h-g by taking sufficiently large volume N≫(h-g)^-2. There is no norm-continuous family of these instantaneous projections over a scalar interval with varying potential. Nor can norm-continuous unitaries U(phi) exactly transport all of them by conjugation, since U P U* would be norm-continuous. A bounded-generator adiabatic intertwiner on the whole physical initial-data Hilbert space is therefore impossible. This does not rule out strong-operator continuous transport or evolution on restricted localized states with additional domain control; projection norm topology is explicitly the statement. It also does not assert that a state near a fixed observational bounce has order-one mixing for infinitesimal potential changes, because the constructed packets move to arbitrarily large volume.

This theorem concerns the actual positive-frequency sector itself, so the previous eigenvector non-differentiability cannot be solved merely by freely changing individual eigenvector phases or reordering levels.

## 2. Actual scalar differential-difference Cauchy equation is not well-posed as unrestricted bounded Hilbert evolution

The full original homogeneous constraint has a two-variable differential-difference equation, not simply the instantaneous eigenproblem. The following more limited theorem specifies a genuine obstruction to viewing **arbitrary** data on a scalar section as conventional bounded Hilbert Cauchy evolution.

Fix phi0 with g0=g(phi0)>0. Any finite p≥0 is allowed, and define a natural polynomially weighted energy-data space

    X_p = { (u,v): ||n^p u||² + ||n^(p-1) v||² < infinity },

where v=∂_phi u and indices begin at n=1, so negative power n^-1 is harmless. For a second-order spatial operator of growth n², this is the usual scaling of a one-derivative difference between configuration and clock velocity. We show no strongly continuous, locally uniformly bounded propagator for arbitrary data in X_p can both:
(a) solve the original homogeneous equation with the actual finite-support rows (whatever instantaneous self-adjoint extensions are attempted at infinity), and
(b) give the usual variation-of-constants formula for compactly supported inhomogeneous forcing with its X_p velocity component.

These two properties are a standard minimal meaning of bounded Cauchy well-posedness for this data scale. The proof derives a contradiction using only actual finite-support approximate solutions, so it is insensitive to any proposed extension boundary choices.

Take a smooth compact-support normalized real envelope centered N of width sqrt(N) with zero lattice momentum, and rescale its amplitude by N^-p so ||n^p u_N||→1. The true flat kinetic part is at essentially k=0, whereas the negative potential term dominates. Uniformly for small t=phi-phi0,

    || n^(p-1) [a J_{g(phi0+t)} + a g0 N²] u_N ||
       ≤ C (sqrt(N)+N |t|).

This follows by the exact same finite stencil/neighbor-envelope estimate above, now weighted by n^(p-1) on its finite support. In detail, aJ_g behaves at leading order as -a g N², its row/phase residual on the width-sqrt(N) packet is O(N^(3/2)) before multiplying the normalized amplitude N^-p and weight N^(p-1), and |g(phi0+t)-g0|≤C|t| accounts for the second term. The tails of the cutoff initial envelope have only the finite shift buffer; no continuum approximation.

Let kappa0=√(a g0)>0 and define the explicit compactly supported-in-n trajectory

    U_N(t)=exp(kappa0 N t) u_N.

Its physical-data initial pair (u_N,kappa0 N u_N) is uniformly bounded in X_p, while its configuration data norm at t grows like exp(kappa0 N t). The actual forced residual is

    F_N(t)= (∂_t²+a J_{g(phi0+t)}) U_N(t),

and the above estimate gives

    || (0,F_N(t)) ||_{X_p}
       ≤ C exp(kappa0 N t)(sqrt(N)+N|t|).

Choose t_N=d log N/N with any fixed d>0, so t_N→0 and exp(kappa0 N t_N)=N^(d kappa0)→∞. The integrated forcing size is

    ∫_0^{t_N} ||(0,F_N(t))||_{X_p} dt
      ≤ C exp(kappa0 N t_N) (N^-1/2+log(N)/N)
      = o(exp(kappa0 N t_N)).

Suppose a locally uniformly bounded propagator with the properties above existed. Its exact homogeneous solution from U_N's initial pair is uniformly bounded in X_p for these arbitrarily short intervals. By its variation-of-constants formula the actual explicit forced trajectory's phase-space distance to that homogeneous solution at t_N is at most a fixed constant times this forcing integral, hence o(exp(kappa0 N t_N)). But the actual explicit trajectory itself has X_p norm ≥c exp(kappa0 N t_N). This contradicts the triangle inequality. All U_N and F_N are finite lattice supports for each N; ordinary uniqueness of forced Cauchy evolution would have to include them.

Thus the actual original massive-inflaton homogeneous constraint cannot be treated as unrestricted bounded scalar-time Cauchy dynamics on any of these polynomial geometric-weight data spaces. This is the rigorous large-volume negative-frequency growth obstruction, rather than just a formal statement that instantaneous Theta can be negative.

Crucially the trial data here occupy the negative instantaneous slice branch. This theorem **does not** establish instability of all selected physical positive-frequency wavepackets, and no general claim about the full solution space of the Dirac constraint follows. What it does show, together with the maximal norm discontinuity of the positive slice projections in part 1, is why the familiar massless scalar-time unitary construction cannot be carried over naively to the original massive field on all physical initial data. A restricted time-dependent positive-frequency prescription needs explicit additional domain/selection estimates; the source's alternative lattice-volume initial-data characterization is not affected by the assertion.

## Scope

The source's actual massive homogeneous part and its original area/factor ordering are retained. No fabricated background matter, new clock strategy, or claim about the interacting perturbation Fock sectors is made. The finite algebra identity is separate from the spectral projection and Cauchy propagation arguments. Both obstructions are sharply scoped and do not infer a failure of the source's full two-variable Dirac constraint existence.
