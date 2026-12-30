[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original closed connection LQC: exact leading alternating-cycle timing difference, with opposite scalar and proper clock signs

CP13 established Corichi–Karami [arXiv:1105.3724](https://arxiv.org/pdf/1105.3724), source effective Hamiltonian Eq. (45), true expansion Eq. (46), two bounce densities (53),(55),(57),(58) and source statement that recollapse periods differ. Follows the original actual quantum two-bounce preparation/dynamics packet `closed-connection-physical-two-bounces.md`. This new result is about the source's **effective full cycles**, not a claim of controlled full quantum cycle tracking. It computes the first asymptotic nonzero difference that resolves the two periods, and shows that its sign reverses depending on which physical clock measures it. Finite Lean leaves certify algebra/signs; endpoint integrals are analytic.

## 1. Actual source effective Hamiltonian and two cycle-arm intervals

Use the source's positive physical volume V=2L n, d=lambda sigma and D=d V^-1/3=D0 n^-1/3. For the actual matching physical convention B~1/V, a=4*(2rho_c L²)>0, b=a gamma² D0². (If the previous spectral analysis used an explicitly symbolic B_0, matching B_0=1/L is the source's classical inverse-volume normalization when comparing to its Eq. 45.) The canonical angle k has sine s(k), and the original effective massless-clocking constraint is

    omega²=a n²[(sin k-D)^2+gamma² D²].

Here omega=p_phi>0 is conserved and the lapse-one clock rate is dphi/dtau=omega/V. Set

    N=omega/√a,  epsilon0=D0 N^-1/3 (positive small),
    x=n/N,  w(x)=sqrt(x^-2-gamma² epsilon0² x^-2/3),
    D(x)=epsilon0 x^-1/3,
    x_r=(gamma epsilon0)^-3/2.

The two effective branches have sin k=D±w; their bounce is the corresponding endpoint D+w=1 or D-w=-1, and each recollapse occurs at w=0 (x=x_r) with sin k=D. For high N, D<1 throughout the allowed range; both bounce roots x_b^±→1, the plus branch having the larger volume. Their existence and turning nature follow from the actual source Hamiltonian; the large-scale regime matches their Sec. IV-C assumption. Along either half-cycle arm, the absolute true velocity is

    |dx/dphi|=√a x² w sqrt(1-(D±w)^2).

At fixed omega let T_phi^± be its duration from the respective bounce to the recollapse (the contraction arm has identical duration because the sign of cos k changes but its absolute value does not). Let T_tau^± be the proper-time arm duration. Then

    T_phi^±=(1/√a)∫_{x_b^±}^{x_r}
                         dx/[x² w sqrt(1-(w±D)^2)],
    T_tau^±=(2L/a)∫_{x_b^±}^{x_r}
                         dx/[x w sqrt(1-(w±D)^2)].

There is a periodic alternation of recollapse-to-recollapse intervals 2T^+ and 2T^- in this original effective model. We compute their difference exactly at leading order in epsilon0, rather than merely expanding the bounce densities.

## 2. Uniform treatment of the moving bounce endpoint and common upper tail

Use y=1/x; write l=1/X with X large fixed, then take epsilon0→0 first. The common far portion x≥X of the signed time difference has rigorous small bound. For such x, |w±D|≤1/2 for all sufficiently small epsilon0. The difference of square terms is exactly (w+D)^2-(w-D)^2=4wD. On this compact interval the map t↦1/√(1-t) is Lipschitz. Thus the difference of the two inverse-square-root factors is bounded by C D w, even at the recollapse w=0. Its contribution to the scalar-time difference is bounded by

    C epsilon0 ∫_X^∞ x^-7/3 dx = O(epsilon0 X^-4/3),

and to the proper-time difference by

    C epsilon0 ∫_X^∞ x^-4/3 dx = O(epsilon0 X^-1/3).

The w denominator cancels in these difference bounds, so even the moving common singular recollapse endpoint does not cause an uncontrolled error. This makes both limits dependent only on an explicitly evaluable near-bounce finite part.

On the remaining y≥l fixed, the actual w(y)=sqrt(y²-gamma² epsilon0² y^(2/3))=y+O_l(epsilon0²), with uniform derivatives. Straighten the moving bounce root by u_±=w(y)±epsilon0 y^(1/3); u_±=1 exactly at the respective physical bounce. On this fixed-y interval the derivative is positive for small epsilon0 and inversion gives

    y=u∓epsilon0 u^(1/3)+O_l(epsilon0²),
    dy/du=1∓(epsilon0/3)u^-2/3+O_l(epsilon0²).

For the scalar-time integrand after y=1/x, its prefactor becomes

    (dy/du)/w(y)=u^-1 ±(2/3)epsilon0 u^-5/3+O_l(epsilon0²),

whereas for proper time it becomes

    (dy/du)/(y w(y))=u^-2 ±(5/3)epsilon0 u^-8/3+O_l(epsilon0²).

The common remaining factor is 1/√(1-u²), integrable at the fixed u=1 endpoint, so these expansions can be integrated termwise for fixed l. The lower limit in u differs by its exact first shift ±epsilon0 l^(1/3). Including that boundary contribution yields the following two finite parts of the difference:

    (T_phi^+-T_phi^-)/(2epsilon0/√a)
      → (2/3)∫_l^1 u^-5/3/√(1-u²)du
                         -l^-2/3/√(1-l²),

    (T_tau^+-T_tau^-)/(4L epsilon0/a)
      → (5/3)∫_l^1 u^-8/3/√(1-u²)du
                         -l^-5/3/√(1-l²),

up to errors from the common far portion bounded by C X^-4/3 and C X^-1/3 respectively. A direct formal expansion before straightening the bounce root would have produced non-integrable derivatives and missed this endpoint term. Here all Taylor remainders are integrable at fixed l, and the far-part bounds permit the sequential l→0 limit.

## 3. Evaluate the finite parts without analytic continuation and obtain opposite signs

For 0<alpha<2 the real elementary identity

    alpha u^(-alpha-1)/√(1-u²)
      = -d/du[u^-alpha √(1-u²)]
        +(alpha-1)u^(1-alpha)/√(1-u²)

gives

    lim_{l↓0} [alpha ∫_l^1 u^(-alpha-1)/√(1-u²)du
               -l^-alpha/√(1-l²)]
       = ((alpha-1)/2) B(1-alpha/2,1/2).

Indeed the boundary difference l^-alpha[√(1-l²)-1/√(1-l²)] tends to zero precisely for alpha<2. This is a real positive-beta integral and no formal analytic continuation at a singular endpoint is needed. With alpha=2/3 the finite part is -B(2/3,1/2)/6<0; with alpha=5/3 it is B(1/6,1/2)/3>0.

Thus the exact leading arm differences are

    T_phi^+-T_phi^- =
       -epsilon0/(3√a) B(2/3,1/2)+o(epsilon0),

    T_tau^+-T_tau^- =
       +(4L epsilon0/(3a)) B(1/6,1/2)+o(epsilon0).

For the actual recollapse-to-recollapse periods multiply by 2. Since epsilon0=D0 N^-1/3, the alternating difference scales as p_phi^-1/3 in either clock, but with strictly **opposite signs**. The lower-density, larger-volume bounce (+, sin k=+1) yields a shorter matter scalar-clock interval but a longer lapse-one proper-time interval than the other bounce. This is a genuine relational timing distinction in the original effective quantization, not an artifact of numerical step size. Both total intervals tend toward the common macroscopic limit, with the effect subleading but its sign and coefficient nonzero.

This derivation also explains why the proper-time comparison cannot simply be inferred by looking at the scalar clock: the actual factor V/p_phi weights the common large-volume part differently, and the moving-bounce finite-part normalization changes sign between the two integrands.

## Scope

These are exact asymptotic results for the published effective connection prescription (large-volume, inverse-volume corrections neglected as in its Eq. 45). They do not claim a physical quantum wavepacket follows the entire alternating cycle for arbitrary scalar time. The prior true quantum packet establishes precisely the two local bounce trajectories at the scale resolving their asymmetry; longer-time quantum propagation through recollapse remains to be established. No alternative matter sector, new quantization or arbitrary clock redefinition is imposed.
