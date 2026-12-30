[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine integer-spin Creutz force of the original signed Han amplitude

Previously the unrenormalized half-integer Wilson loops were shown to vanish on large contours. This does not determine a physical string tension. There is, however, an explicit, positive *force difference* in a different center-neutral channel, from actual compressed Lorentz matrix words (not a replacement of the ensemble by a Yang--Mills action). Its ultraviolet coefficient, including the angular dependence on rectangular aspect ratio, is determined here.

## True loop loss

Use the same signed normalized Han integral [2612.40411v1](https://arxiv.org/abs/2612.40411v1), narrow fugacity band, real fixed gamma, A=3m+1 and growing even physical tori as continuum-han-full-compact-gaussian.md. For any fixed positive INTEGER j, let W_j(R,T) be the original normalized expectation of the real normalized trace, in this spin j, of the compressed SL(2,C) wedge matrices around a simple axis-aligned rectangle with R,T>=1. We do not take the modulus of the ensemble or the individual loop. The central signs act trivially precisely because j is integer; in fixed patches W_j tends to one and the positive real logarithm is legitimate for sufficiently large m.

For the oriented contour current J_C (unit edge flow), P=2(R+T), and scalar infinite-lattice massless Green G_4=(-Delta)^(-1), the result at each fixed R,T is
  E_j(R,T):=lim_m [-m log W_j(R,T)]
    = 2 j(j+1) <J_C,G_4 J_C> + (j+1)(P/3-1/6).
Here the Green acts separately on each of the four edge directions. To derive this, use the original spin-j corner differentiation in continuum-han-true-spin-row-readout.md: after exact Haar-preserving compact-link dressing every residual corner has zero linear derivative and its real normalized trace loss is (j+1)(1+gamma^2)|delta y|^2/(6m). The compact trace loss of the net ordered word is j(j+1)|sum F|^2/(6m). For a fixed loop, the tree-transported nonabelian Stokes product first adds the m^(-1/2) face logs over any spanning lattice surface S. The omitted commutators in its log affect its normalized trace only beyond this order. Transport by different fixed internal tree paths changes the limiting center-removed tangent only by o(1), as in the joint compact-limit proof. The word expansions have uniformly integrable fixed-patch remainders under that signed pushforward; polynomial tails are controlled before removing the cutoff. No estimate uniform in the loop's growing number of sides is used here.

With three independent colors and covariance 4 P_curl, the compact mean is proportional to 12<S,P_curl S>. Since J_C=d* S and the 1-form Hodge Laplacian is componentwise the scalar lattice Laplacian (or directly by its Fourier symbols), this equals 12<J_C,G_4 J_C> before the spin trace prefactor. Surface-independence follows. Each actual pinned eight-slot boost Gaussian has covariance 2(1+gamma^2)^(-1) times the inverse of the reduced K_(2,2,2,2) Laplacian in each of the three colors. Effective resistance between the two opposite halfslots of a straight passage is 1/3; for a right-angle turn it is 7/24. These follow also by solving the finite original dipoles as in the Lean leaf. There are P-4 straight sites and four corners. This proves the stated perimeter and corner cost, including cancellation of gamma in its expectation. For instance the actual spin-one elementary loop gives E_1(1,1)=13/3, consistent with the independent true row. One must not drop this term when quoting the static line energy; it is eliminated by the force ratio.

## Static force and arbitrary finite aspect

Define c_j(R,T) as the lim_m of the actual scaled Creutz ratio
 -m log[W_j(R+1,T+1)W_j(R,T)/(W_j(R+1,T)W_j(R,T+1))].
It is the two forward differences of E_j; every perimeter, corner and static self-energy cancels. Set C_j=j(j+1). Opposite parallel segments of the conserved unit current have opposite orientation; orthogonal components have no Green contraction. Direct summation gives
 c_j(R,T)=4 C_j {
   sum_(n=-T)^T [G_4(R,n)-G_4(R+1,n)]
 + sum_(n=-R)^R [G_4(T,n)-G_4(T+1,n)] },
with the other two sites' coordinates zero. Both sums are strictly positive at EVERY finite positive R,T. For example split the heat kernel into four one-dimensional continuous-time lattice kernels p_k(s); let d_n=p_n-p_(n+1). On n>=1 it obeys d'_n=d_(n-1)-2d_n+d_(n+1), and d'_0=-3d_0+d_1. Start at d_0=1 and other entries zero: the series of exp(s[A+3I]) is entrywise positive between any sites for s>0. Hence every Green difference is strictly positive. For each fixed rectangle the actual force ratio has that sign for all sufficiently large m; no claim of positivity for arbitrary cutoff/dimensions was needed.

Taking T->infinity AFTER this cutoff limit, the linear one-step static energy and its force are
  V_j(R)=lim_T [E_j(R,T+1)-E_j(R,T)]
     =2(j+1)/3 + 4 C_j [G_3(0)-G_3(R e_1)],
  F_j(R)=lim_T c_j(R,T)=4 C_j [G_3(R e_1)-G_3((R+1)e_1)].
Here sum_n G_4(R,n)=G_3(R), by positive heat kernels or zero temporal momentum. Spatial end caps drop out of the temporal increment. In particular the lattice Green equation at the origin yields V_j(1)=2(j+1)^2/3, including the straight boost self-energy. For all R>=1 the force is a positive mixture of R-th powers of numbers in (0,1). Integrating the third spatial momentum gives
  F_j(R)/(4 C_j)=integral_(BZ2) exp(-R omega)/(1+exp(omega)) dk/(2pi)^2,
  cosh(omega)=1+(hat k_2^2+hat k_3^2)/2.
Thus successive finite differences alternate sign, and the ultraviolet Coulomb law is
  lim_R R^2 F_j(R) = C_j/pi.
This is an explicitly Casimir-scaled response of the original spin-one (adjoint) and higher integer compressed rows. The numerical quadrature in the attached script is a check only; the coefficient follows from omega=|k|+O(|k|^3) and radial dominated convergence.

Taking rectangles to infinity at a fixed positive finite aspect T/R->a gives a different coefficient. With f(a)=atan(a)+a/(1+a^2),
  lim_(R,T) R^2 c_j(R,T) = (2 C_j/pi^2) [f(a)+a^(-2) f(1/a)].
Indeed G_4(x)=1/(4 pi^2 |x|^2)+O(|x|^-4); in each difference above its two errors sum to O(R^-3) at fixed aspect after summing the line. The leading Riemann integral is integral_-a^a (1+t^2)^(-2)dt=f(a). For the free lattice asymptotic see [Lüscher and Weisz](https://arxiv.org/abs/hep-lat/9502017). In particular a square gives C_j(2+pi)/pi^2, **not** the long-time static coefficient C_j/pi. The same rectangle response can be measured at nonzero finite cutoff on some sufficiently slowly enlarging microscopic contours: diagonalize the already established finite list of fixed-contour limits for each increasing size and require a_m max(R,T)->0. This existence statement supplies no usable uniform scale or rate at prescribed m.

The order of limits matters: this is an ultraviolet force of true signed integer-spin probes, not a proof of nonconfinement, confinement, or a Coulomb potential at fixed nonzero physical separation. It does not give an unsquared fundamental Wilson force, infrared adjoint string breaking, a continuum mass gap, or an assumption about a *pointwise* positive signed measure. The stock kernel checks the complete original boost dipoles, line and corner factors; the signed ultraviolet limit, free Green contractions and scaled asymptotics are analytical.