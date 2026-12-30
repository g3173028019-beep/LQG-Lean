[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The circumference can converge even though the marked metric does not: a balanced ultraviolet wave

This qualifies the positive high-frequency Regge/GR agreement in
continuum-regge-gowdy-highfrequency.md. Use exactly its input: a real
standing gravitational wave at zero lower contrast and unit proper
conformal starting velocity on the original curved, compact vacuum
length-Regge branch. There is no unbalanced incoming travel. Take
m,n -> infinity, k_hat=2n sin(pi m/n), m/n -> rho_q in [0,1/2], with
non-self-conjugate spatial modes and strict causal and CFL margins.
The spatially averaged **independent oblique-link shear** G in the
marked grid is different from the upper quotient circumference U.
Even when m/n -> 0 so that U2/U tends to the correct continuum
value, the true second-order G generally has size k_hat^2, not O(1).
The sign for this geometric shift reverses upon reflecting the marked
triangulation (using the opposite spacetime diagonal); this is a
regulator/marking effect, not nonzero momentum or instability of the
smooth Gowdy spacetime. A charge-balanced standing wave of *fixed* m
has no n divergence in this observable, as proved previously.

## Physical normalization and local remainder

Write C_r=n Delta T_r for the *proper* rescaled height, c=C_r/X the
optical Courant ratio, s=sin(pi rho_q), R(eta)=sqrt(1-s^2 c^2).
Use rho_x=-dot X/dot S and G=y/(2 l C), with the same original
squared-edge departure y and normalized mean width l as before.
In the rotated real, actual standing oscillator, uniformly in the layer,
 |u|<=constant/k_hat,   |Delta u|<=constant/n.
The physical complex input F,G1 on the two slices differs by the
homogeneous Jacobi ratio 1+O(n^-2) and by an inclined-link phase
increment O(n^-2 |sin q|); the latter implies
   |sin(q) Im(G1 conj F)| <= constant n^-4
uniformly, regardless of the accumulated time rotation, since
|sin q|<=k_hat/n. Thus the oriented charge term of the exact principal
oblique identity in continuum-regge-gowdy-shiftcharge.md is subleading.

Put d=1/n. Expanding *only the smoothly varying background factors*
in that identity gives
 f_y = (S^2/(8 C l)) lambda |Delta u|^2 + O((1+k_hat)d^4),
 lambda=k_hat^2 d^2.
Indeed S_-/L-S_+/U=O(d), so replacing the area-weighted contrast
difference by (S/l)Delta u costs O(d/k_hat) inside a difference
of size O(d). The resulting error after squaring and multiplying by
lambda is O(k_hat d^4). The actual angular mixed remainders do not
require bounded second derivatives of arbitrarily high-frequency
inputs: each individual raw cell contributes O(d^3) on bounded
physical first gradients. In the inverted neighboring triangles the
gradient projections, after flipping normals, differ by
O(d(1+k_hat)) rather than the O(d) of the fixed-mode proof. Spatial
gradient increments obey this from |exp(iq)-1|=k_hat d; temporal
increments follow from p'−p=−lambda beta u, 1/n-rescaled velocities,
and slowly varying actual alpha,beta. The y-derivatives of normalized
shapes still differ from a central pair by O(d). Thus odd central
pairing of the mixed-wall remainder and its shear and contrast
derivatives gives O((1+k_hat)d^4), including when k_hat d is not small.
The base-triangle remainder is smaller. No growth of a discarded
second spatial derivative has been hidden in a fixed-mode estimate.

The genuine soft row gives K=−rho_x d^4 dot(S)^4/(16 S C)+o(d^4)
and G2=−f_y/(2 l C K). Consequently, in the limit (a layerwise o(1)
error in this expression, including the O(k_hat^-1) source remainder),
 G2/k_hat^2 = [S^3/(rho_x X^2 C dot(S)^4)] |n Delta u|^2 + o(1).
The positive term is the diagonal triangulation's accumulated
time-versus-space chord effect, not a leaked total momentum. It
vanishes at any one step with vanishing wave velocity, so a lower
bound cannot be asserted separately at every time.

## Actually measured finite-time weak response

The exact normal-variable averaging of the preceding high-frequency
note gives the weak proper-time value of |n Delta u|^2 as
 c^2 S0^2/[2 S^2 R(eta0)R(eta)].
For every smooth fixed temporal weight w(T), with the true central
time measure in the Riemann sum, this yields
 lim sum Delta T_r w(T_r) G2_r/k_hat^2
   = integral w(T) S S0^2 C(T) /
       [2 rho_x X^4 dot(S)^4 R(eta0)R(eta)] dT.
For w>=0 nonzero the limit is strictly positive. Thus the supremum
of the magnitude of this marked second variation must grow at least
as a constant times k_hat^2, even on a resolved high-frequency band.
This is much weaker than saying a fixed nonzero-amplitude nonlinear
spacetime cannot be evolved: the expansion may fail to be uniform in
amplitude and the marking may be changed.

For the fixed experiment X=2 T^(-1/3), S=T^(2/3), 1<=T<=3/2,
n/M->2, one has C(T)=2 T log(3/2). At rho_q=0 and w=1 the limit is
 81 log(3/2)/256 * (3/19)[(3/2)^(19/3)-1] = 0.2438692227131... .
This nonzero integrated shear after k_hat^2 rescaling coexists with
the correct relative upper circumference coefficient 0.0504190802693
in the very same physical experiment. Reflecting x changes which
diagonal measures positive g_tx while leaving both the circumference
and the real standing input unchanged. No assertion that every
triangulation has this shift or that a diffeomorphism-invariant
curvature scalar diverges follows.

Independent directed finite original-curvature check: on the exact
curved one-slab data T=1, C=3/4 of the preceding note, give the lower
boundary zero contrast and the upper a physically calibrated initial
slope cos(qi)C/(2n). Direct outward Taylor enclosure of all original
angles, not the affine-area asymptote, gives at n=513,m=128
 0.2376514535861 < G2/k_hat^2 < 0.2376514535862.
For this single initial layer the unaveraged theoretical limit is
243/1024=0.2373046875 (the initial velocity is fixed, not yet
time-phase averaged). These initial-slab numbers must not be confused
with the full-window 0.243869... . Files continuum-regge-gowdy-standing-
shear.py and stock Lean ReggeGowdyStandingShear source
70a4451b470c8e46de2d23fb129cc243ae90a050ccc678499d5308e578d7ef35
check an independent raw enclosure and the complex chord/normalization
algebra; the weak-time asymptotics remain an analytic proof.
