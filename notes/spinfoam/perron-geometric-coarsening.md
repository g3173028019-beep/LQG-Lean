[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact full-Perron geometric coarse map, shape memory, and physical area-scale control

This develops the source-free positive FULL transfer of pointwise-mirror-full-transfer.md into an actual measurable geometry coarse map, not a new spectral-pressure estimate. Fix any reflection-symmetric h with a nonzero ordinary T_h, notably the genuine curved growing-h matched family, and fixed finite conventional real gamma. All true shared seam colors, other interior slice labels and full shape tags have been retained in the ordinary transfer. Its positive Perron equilibrium defines an honest reversible one-step conditional kernel for physical seam area readings. We identify exactly when iteration of this coarse kernel equals the true full unmeasured propagation, and quantify the positive hidden shape-memory defect when it does not. Genuine side Gauss constraints and the already proved full unbounded radial tail give a dimensionally correct upper on the low-frequency area Dirichlet form. This then controls actual normalized k-depth geometry correlations and their near-positive-spectrum support, and gives a sufficient regime where the classical coarse iteration approximates the full shape-dependent one on these specific smooth observables. The regime proven from the available tail power is deliberately conservative; we do not claim an O(J) physical-scale diffusion or that these observables have nonvanishing variance in a joint semiclassical limit.

## 1. Full equilibrium geometry subspace and its genuine coarse matrix

Use the actual phase-adjusted full transfer Phi=F T_h F on direct_sum_s S_2(H_s), and its positive unit HS Perron tuple Y, Phi(Y)=rho Y with rho=||T_h||>0. Let S=Phi/rho on this complete Hilbert space. It is compact self-adjoint, contractive and CP, not assumed positive semidefinite as a Hilbert operator. Write
    pi_s=||Y_s||_2²,     sum_s pi_s=1.
Blocks with pi_s=0 are omitted from the support label measure only for construction of the Perron equilibrium, not from the underlying unmeasured amplitude. Define the isometry of bounded and then square-integrable real or complex central label readings f:
    I(f)_s=f(s)Y_s,    I: ell²(pi) -> direct_sum_s S_2(H_s).
It is the genuine physical HS embedding of central observables in that Perron state (the earlier Gamma_Y map evaluated on scalar identities in each block). Let P=I I^dagger be its orthogonal projection. This subspace does NOT encompass all tag matrices; no physical step has been replaced by P.

In the full equilibrium define the actual one-step joint color and cut-datum weight
    p_(t,s,xi) = (1/rho) Tr[ Y_t A_(t,s,xi) Y_s A_(t,s,xi)^dagger ] >=0.
All four factors are the actual Perron operators and genuine half matrices of the pointwise mirror. The trace is legitimate: two HS positive operators have trace-class product, and the bounded half maps give the required HS factors. Strong CP sum convergence, nonnegative summands and Hilbert-Schmidt pairing justify the countable sum. Let p_(t,s)=sum_xi p_(t,s,xi). Its row marginal is pi_t from S(Y)=Y. Its symmetry p_(t,s)=p_(s,t) follows from the actual HS self-adjoint transfer (test S on the two positive tuples obtained by selecting Y at s and t respectively); hence its column marginal is pi_s. The total probability is one. This is the actual stationary joint weight, including all shared radial and side tag indices, not a bare per-history squared signed vertex coefficient.

The exact reversible one-step conditional kernel and the actual depth-k geometry operator are
    K(t,s)=p_(t,s)/pi_t,      K_1=K=I^dagger S I,
    K_k=I^dagger S^k I.                                      (1)
The orientation chooses the earlier label as s conditioned on the later t, which equals the time-reversed forward conditional by detailed balance. Thus K is a self-adjoint compact Markov contraction on ell²(pi), K(1)=1, with nonnegative entries. K_k has the analogous reversible Markov property because the full S^k is CP, S^k(Y)=Y, and its matrix entries on positive block components of Y are nonnegative. This recovers the actual measured seam multi-time law, without assuming independent shape memory between times.

In particular for two equilibrium readings f,g, the actual stationary depth-k correlation is <g,K_k f>_pi=<I(g),S^k I(f)>_2. Powers K^k would correspond to repeatedly forgetting the hidden tag state after each geometry reader. That is not in general the ordinary full amplitude.

## 2. Exact two-step shape memory and the full Markov-lumpability criterion

Define the actual hidden-shape excitation map B=(1-P) S I. The two-step identity is exact in the physical Hilbert space:
    K_2 = K^2 + B^dagger B.                                 (2)
Thus the deviation of the genuine two-band geometry operator from repeated one-step conditional coarse dynamics is always positive as a quadratic form. It measures the actual noncentral shape component made by a central seam-area input, not an arbitrary classical stochastic modeling error. The sign follows by inserting I I^dagger and its complement between the two full factors. For example its diagonal quadratic value on a centered geometry reading is ||B f||_2². This differs from the old cut-zero projection: P here retains the true equilibrium shape embedding of ALL supported seam colors, and the full unused complement consists of the actual conditional shape information, not simply nonzero-cut histories.

There is an exact criterion for no such memory. The following are equivalent:
  (i) B=0;
  (ii) K_2=K^2;
  (iii) S I(f)=I(K f) for all f in ell²(pi);
  (iv) the normalized full Heisenberg channel E of the actual Perron support satisfies
     E(P_s)_t = K(t,s) I_supp(Y_t) for every supported s,t,
where P_s is the scalar central block indicator. To see (iv), use the exact support conjugacy Gamma_Y(E X)=S(Gamma_Y X), and its injectivity on each support; Gamma_Y(P_s)=I(1_s). Conversely scalar-valued E(P_s)_t makes the entire central subspace invariant, first for finite combinations and then by the S contraction. In particular (iv) is the concrete half-operator criterion
    sum_xi C_(t,s,xi) C_(t,s,xi)^dagger = K(t,s) I_supp(Y_t),
with the actual bounded transformed Kraus maps C of the full Perron construction. It demands that the conditional geometric labels do not resolve hidden shape effects within the actual Perron supports, not any assumption of trace preservation before Perron normalization.

Under these equivalent conditions K_k=K^k for all depth k and the stationary observed label process itself is Markov, because E maps the central algebra into itself and central readers multiply as their indicator functions. Conversely if the actual stationary label process is Markov with its one-step conditional matrix K, its genuine two-step correlations imply K_2=K^2, so (ii) must hold. Nothing here shows this closure for the physical full transfer; the exact criterion makes its content testable. If one groups several physical seam areas into coarse bins, replace I by its restriction to functions constant on the actual chosen bins, i.e. use the equilibrium-weighted bin inputs. Equations (1)-(2) and the same closure criterion for the bin algebra remain true without changing any original gluing or vertex.

For a useful norm comparison let the actual Dirichlet value of a central reading be
    Ecal(f)=<I f,(1-S)I f>_2=<f,(1-K) f>_pi
           = (1/2) sum_(t,s,xi) p_(t,s,xi) |f(t)-f(s)|².     (3)
The last equality uses the two marginals and symmetry, and holds for all f in ell²(pi) by monotone convergence of the nonnegative summands and the bounded Markov form. From (2) and contraction,
    ||B f||²=||S I f||²-||K f||²
           <= ||f||²-||K f||² <= 2 Ecal(f).
Thus a low-Dirichlet geometry reading has small actual hidden-shape excitation, although potentially faster shape-sensitive observables may retain substantial memory. Equation (3) expresses the genuine complete noncompact half-amplitude geometry transport weight, not a kinetic energy chosen to fit a diffusion.

## 3. Physical area scales: exact jump from the true Gauss law

At the six actual cut edges let a_e(s)=sqrt(s_e(s_e+1)) in spin units. To restore physical area use alpha=8 pi |gamma| ell_P², so A_e=alpha*a_e. This has the units of area; a geometric observation scale L² below has the SAME area units. For gamma=0 the physical area in this convention vanishes, so use dimensionless spin units if desired; the ordinary fixed physical gamma case has alpha>0.

For adjacent half-integer labels the square-root area difference is bounded by sqrt(3)/2. Indeed set n=2j, so 2a(j)=sqrt[n(n+2)]. For n>=0,
    (n+1)(n+3)=n(n+2)+2n+3,
    n²<=3n(n+2).
Therefore sqrt[(n+1)(n+3)] <= sqrt[n(n+2)] +sqrt(3), by squaring nonnegative sides; the cross term dominates 2n by the second inequality. Telescoping gives for any two actual half-integers
    |a(j)-a(j')|<=sqrt(3)|j-j'|.
The actual shared side Gauss condition for its four legs (s_e,t_e,r_x,r_y) implies |s_e-t_e|<=r_x+r_y; this is the necessary SU2 polygon inequality, not an approximation to geometric lengths. On the real pointwise fixed six-cycle each radial seam vertex belongs to exactly two seam edges. Consequently on every actual nonzero half datum xi,
    sum_(e in C) |A_e(t)-A_e(s)|
      <= 2 sqrt(3) alpha sum_(x in B) r_x
      <= 6 sqrt(3) alpha R_xi,                              (4)
where R_xi=max_(x in B) (2r_x+1)>=1 is a dimensionless genuine shared radial dimension. The bound concerns actual realized radial data even though they have been summed out in the full area observable. There is no erroneous L versus L² identification: if L is a length, L² is the physical area resolution and alpha carries length squared.

## 4. Actual unmeasured radial tail and a coarse low-frequency upper

The previously proved complete uncut arbitrary-depth operator estimate, at each fixed exterior h with finite dimension bound, gives the norm of the positive-entry absolute-after-fixed-radial-tag-contraction majorant restricted to any radial dimension>K as <= C_h K^(-1/400), uniformly in real gamma. This was the ordinary entire slice operator compactness estimate, not a finite projection of a particular color band. Restricting only the SIX genuine shared radial dimensions to R_xi>K further restricts that same physical sum. Crucially in the pointwise-mirror decomposition it is an exact partial KRAUS sum, because xi fixes those shared labels before the other interior sums. Hence its actual phase-adjusted full operator is Phi_tail^K>=_CP 0 (positive as a map, not asserted PSD as a Hilbert operator), with
    ||Phi_tail^K|| <= C_h K^(-1/400).
All other internal radial colors and tags remain completely included. Evaluating it on the true Perron positive tuple gives the nonnegative joint probability
    Pr(R_xi>K)=sum_(t,s,xi:R_xi>K) p_(t,s,xi)
             = <Y,Phi_tail^K(Y)>_2/rho
             <= (C_h/rho) K^(-delta),  delta=1/400.           (5)
This is a bound on the ACTUAL equilibrium sewn amplitude data. It is not an ad hoc probability weighting of individual signed Lorentz histories; its nonnegativity and normalization come from the established full source-free CP half pairing on the genuine mirror seam. In particular it gives finite stationary moments of every shared radial power p<1/400 at each fixed h. This bound is conservative and does not imply a finite second moment.

Now choose any bounded Lipschitz function F of the six-dimensional dimensionless area vector, with Lipschitz constant in the l1 metric and finite supremum. For physical area resolution L² let
    f_L(s)=F( A_1(s)/L²,...,A_6(s)/L²).
By (4) its transition difference in the actual Dirichlet average is bounded by
    |f_L(t)-f_L(s)| <= min(2||F||_infty, Lip(F) 6 sqrt(3) alpha R_xi/L²).
Use (5) with M=L²/alpha>=1. For any nonnegative R>=1,
    E[min(1,(R/M)²)] = integral_0^1 Pr(R > M sqrt(u)) du.
Split at u=M^-2. Its low piece is <=M^-2; the rest is <=(C_h/rho) M^-delta integral_(M^-2)^1 u^(-delta/2)du <= (C_h/rho) M^-delta /(1-delta/2). Therefore the actual full source-free Dirichlet upper is
    Ecal(f_L) <= C_F [1+C_h/rho] (alpha/L²)^delta, delta=1/400. (6)
It controls any bounded Lipschitz joint area reading, not only an isolated spin or the count of available labels. The constants C_F depend on the actual observable and the six-edge incidence, not on a hidden virtual-spin regulator. L²>=alpha is the stated coarse scale, and the right side is dimensionless as required for a normalized transfer form. A sharper radial tail would immediately sharpen the exponent by exactly the same calculation. We have used the established general fixed-h full cutoff to obtain (6), not the later separated-h stronger pressure certificate whose assumptions fail for the matched-equal family.

## 5. Quantitative true spectral support and actual k-depth coarse accuracy

Let g=f_L-mean_pi(f_L), and v_L=||g||²_pi. The constant mode is fixed, so Ecal(g)=Ecal(f_L). For its actual full equilibrium state I(g) the spectral measure of S has
    ||1_(S≤1-eps) I(g)||² <= Ecal(f_L)/eps,  0<eps<=2.       (7)
This is the direct spectral form of (3) for the TRUE full source-free normalized operator, not a near-mode count of the measured cut-zero channel. If v_L>0 divide by v_L for the normalized state. Thus a nonconstant coarse area observable with variance bounded away from zero and Ecal tending to zero necessarily has genuine near-positive-maximum spectral weight. We do not assume v_L remains nonzero as L increases. A very coarse bounded reading may become constant in the equilibrium and then (7) is vacuous as a nontrivial geometry claim.

For lambda in [-1,1] and integer k>=1,
    0<=1-lambda^k <= k(1-lambda),   (1-lambda^k)² <=2k(1-lambda).
This holds also for negative eigenvalues by the elementary geometric sum and |lambda^k|<=1. Hence at any actual unmeasured k-depth:
    ||S^k I(g)-I(g)||² <= 2k Ecal(f_L).
The physical stationary measurement's mean square area-reading difference is also
    E_stationary[ |f_L(t_k)-f_L(t_0)|² ]
          = 2 <I(g),(1-S^k)I(g)> <= 2 k Ecal(f_L),
using the true reversible two-time law K_k and stationary marginals. These are actual geometry estimates at true band depth; no time continuum, no external area source and no intermediate projection appears in the propagation on the left.

We can even compare evolution under the one-step coarse matrix K to the true projected endpoint geometry at k depths, without assuming B=0. Apply the same spectral contraction inequality to K (which has exact one-step Dirichlet (3)) and combine via the triangle inequality with the actual S estimate:
    ||K_k f_L-K^k f_L||_pi <= 2 sqrt[2k Ecal(f_L)].             (8)
Thus on sufficiently smooth or widely coarse-scaled area readings, the actual hidden-shape geometry history is quantitatively close in this L2 sense to the simple reversible coarse iteration, while unrestricted shape-sensitive observables need not be close. This is a real sufficient criterion for a controlled geometry coarse map; it does not manufacture a Markov law for all spin histories. The exact two-step memory defect (2) and approximate upper (8) are complementary.

For the genuine growing-h matched curved family, rho_h>=c_gamma J^-48, and C_h is finite for each puncture choice by the earlier actual cutoff theorem. Put Xi_h=1+C_h/rho_h; the proven sufficient joint coarse regime for a fixed bounded-Lipschitz F is k Xi_h (alpha/L²)^delta ->0. In this regime the actual normalized multi-band area-reading changes and coarse-map error vanish; if its variance is nontrivial one additionally gets (7) approaching the full positive top. The estimate is sparse-scale and may require L² much larger than the classical O(alpha J) area; we explicitly have NO bound here establishing that favorable variance or scale at L² proportional to J. Constants may grow with h, and the unknown true full pressure/area tail must be sharpened to derive physical continuum transport. Nevertheless (3)-(8) are positive exact and quantitative source-free geometry relations, with explicit physical dimensions and actual full-radial probability, for this genuinely curved EPRL model. No new phenomenological coarse Hamiltonian, stochastic proper-time interpretation or diffusion coefficient was postulated.

Verification: PerronGeometricCoarsening.lean checks actual two-incidences of the six seam vertices, cleared exact half-integer area increment inequalities, and the algebraic telescoping power identity. perron-geometric-coarsening-replay.py independently replays these finite geometry and arithmetic data. The full-sector normalized CP matrix relations, actual radial tail application, Dirichlet bounds and spectral/geometry coarse estimates are analytic with explicit infinite-space domains.
