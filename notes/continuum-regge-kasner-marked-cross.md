[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two exact compact Regge preparations for the cross polarization at nonzero Kasner shear
**The entire homogeneous (k=0) cross-polarization transfer, v≠0 and
locally curved vacuum.** This is not obtained by calling the earlier
plus-polarized wave a cross. Start from the independently stationary
rectangular 4D length-Regge Kasner background on its spatial universal
cover. Change the *actual transverse-period subgroup*, not the local
equations, wound test labels on the same fixed torus, or an inserted
perturbative matter model. There are two inequivalent one-parameter
families of compact shear experiments. Every physical quotient obeys
every original finite edge equation nonlinearly. The two measured
responses converge to t^v and t^(−v), with the full two-slice
symplectic transfer; one is a conserved Q-shift and the other carries
nonzero Q momentum. Transverse winding moduli are homogeneous: this
result does not by itself establish a finite-k cross oscillator on
the SAME fixed nonlinear triangulation.

Let the transverse Kasner circumferences be Y,Z. Along the propagation
axis the scale factor is W. On each spatial slice the 3D intrinsic
geometry is an exactly flat rectangular lattice, independently of its
nonzero four-dimensional Riemann curvature. Let the two cell widths
be Y/N and Z/N. The previous actual uniform Regge solution, computed
on the entire universal cover, is invariant under all integer grid
translations; it is *not* assumed continuously translation invariant.
For any integer m (e.g. m=1) choose alpha=m/N. Replace the winding
generators Ne_y,Ne_z by either (Ne_y, m e_y+Ne_z) or
(Ne_y+m e_z, Ne_z), without changing the propagation-axis generator.
Both subgroups have index N² and are lattice isometry groups of the
true Regge solution through its entire clock evolution. For N large
every local interior edge star is literally unchanged. Hence quotienting
respects all full nonlinear Regge equations, including time struts,
not just a symmetry-restricted variational equation. For 0<|m|<N
these are NOT changes of basis by SL(2,Z) in the old fixed period
subgroup. The two experiments may be distinguished by their marked
cycle metric; a sign reversal alone need not distinguish an unmarked
torus. The number of transverse mesh cells and their intrinsic areas
are unchanged. Rational products of shear matrices (choose N clearing
all denominators) similarly realize nearby general unimodular periods.

Read G_12 nonlocally through primitive winding geodesic lengths:
4G_12 = length(e1+e2)²−length(e1−e2)². These are distances in the
specified marked homotopy classes on the actual piecewise-flat slice;
the path need NOT be forced to zigzag along lattice edges. Its Gram is
computed exactly on the flat slice's universal cover. In the upper
experiment G_11=Y², G_22=Z²+alpha²Y², G_12=alpha Y²; in the lower
one G_11=Y²+alpha²Z², G_22=Z², G_12=alpha Z². The actual transverse
area t=sqrt(det G)=YZ is unchanged. Therefore the measured (odd
two-experiment or one-sided against zero) response q=G_12/(alpha t)
in the two preparations is EXACTLY R=Y/Z and R⁻¹ on every time slice.
This quotient does not introduce a freely chosen continuous shear
parameter at fixed finite integer N: the measured divided differences
are exact for m/N, and the true tangent is realized in refinement.
No assumption of continuous momenta conjugate to discrete deck groups.

For proper Kasner time T, Y∝T^p_y,Z∝T^p_z,t∝T^(1−p_w) so
 v=(p_y−p_z)/(1−p_w), R=C t^v. The prior uniform actual-clock result
bounds each Y,Z by O(N^-2+h²) on any compact nonsingular time interval,
with h∼1/N; the same holds for R or R⁻¹ and t. Rate may be measured
without any independent differentiability claim by the two-slice
difference divided by Delta log t; its error is O(1/N) by this uniform
bound and positive lower bound on expansion. Thus q=A t^v+B t^(−v),
p=dq/dlog t=v(A t^v−B t^(−v)) independently for the two columns.
With L=log(t_f/t_i), the whole measured (q,p) transfer tends to
    [ cosh(v L), sinh(v L)/v; v sinh(v L), cosh(v L) ].
Its determinant is 1; the two nondegenerate columns determine arbitrary
linear combinations. This is a transfer obtained by comparing actual
moduli families, not a finite-k global instability criterion.

Standard areal Gowdy convention g_fibre=t[e^P(dy+Q dz)²+e^(−P)dz²].
Here q=e^P δQ and P=log R. The momentum for normalized q is
p−v q=t q'−v q. The canonical momentum for the physical coordinate Q
itself has the additional e^P: Pi_Q=t e^(2P) δQ'=e^P(p−v q), constant
when k=0. For the upper branch this vanishes; for the lower nonzero
branch q=R⁻¹, it equals −2v. Dropping this distinction would incorrectly
report a time-dependent charge in the lower experiment.

In particular take (p_y,p_z,p_w)=(−1/3,2/3,2/3). This is not a Milne
coordinate effect: the Kret​schmann scalar is 64/(27 T⁴). Here
t=T^(1/3), v=−3, R=t^(−3). From T=1 to 8 (areal time 1 to 2),
the independent limiting clock-response matrix is
             (1/16) [65,21;189,65].
Its two entries 1/8 and 8 on the R,R^-1 modes are physically different.

Independent primary comparator: [Kofman, Uzan & Pitrou, arXiv:1102.3071v2,
§ IV.B.1, Eqs. (4.21)-(4.26)](https://arxiv.org/pdf/1102.3071#page=7).
They give zero Bessel order for plus and 3Δ_I/[2(1−Q_I)] for cross,
which equals |v| since Δ_I=|p_y−p_z| and Q_I=(3p_w−1)/2. Their
conformal clock is not the same as Gowdy's areal coordinate: with a
unit proper-time normalization, physical argument for integer coordinate
K is |K| T^(1−p_w)/(1−p_w). Directly the areal Gowdy shape action has
linearized (t e^(2P)Q')'−t e^(2P) Q_ww=0 in conformal-areal units.
For q=e^P δQ this gives q''+q'/t+(k²−v²/t²)q=0: the nonzero k target
is J_|v|,Y_|v| and the zero modes measured above are its exact power-law
solutions. The paper's analysis of nonzero axis-aligned wavevectors is
an independent comparator, not a finite-mesh proof or a citation for the
specific torus period-quotient construction here.

ReggeKasnerMarkedCross.lean f9de1c6b811a0dc7701e71756d25676729cc755f711f64cca13303505ea5ee3d
checks the winding/Gram identities, two-mode transfer, Q charge and
the v=−3 determinant. Quotient geometry and analytic limits are
independent deductions from the prior full original-edge Kasner branch.
