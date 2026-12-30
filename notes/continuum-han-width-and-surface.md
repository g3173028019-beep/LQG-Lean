[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual microscopic Wilson observable and subextensive pressure

Use the original signed model, conventions and assumptions of
continuum-han-log-pressure.md. In particular Lmax→∞ jointly with m,
as on the actual fixed physical box. The matched log coefficient
is not used here as though it determined an O(1) amplitude.

## Shrinking width in the genuine signed marginal

Let B be any fixed patch in lattice units. For bounded local tests
|F|≤1 on B sampling a specified complete face p or site v, set
w_p=1−|τ_p|, where τ_p is the actual fundamental compressed row,
and D_v=max pair rapidity on the eight half-slots. Uniformly in these
tests, for any fixed a>0,

 sup_F |I(F w_p^a)|       ≤ m^(−a+o(1)),
 sup_F |I(F min(D_v,1)^a)| ≤ m^(−a/2+o(1)).

These are bounds on total variation of the *weighted local marginal*;
not upper bounds on the full microscopic total variation. Rates with
o(1) mean for every ε>0 an eventual bound O_ε(m^(exponent+ε)).
This is more than discarding a fixed-size off-peak neighborhood.

**Proof and constants.** Replicate the patch with OS into M disjoint
copies, V/M bounded by 16|B| on arbitrary even periods as in
HanChessboardGeometry. Choose a small fixed fraction of every
face exponent for the angular-pivot upper bound and another for
the all-boost radial upper bound of continuum-han-log-pressure.md.
Together these always cost ≤(C m^[−15+9/(2Lmax)])^V even when the
fractions are tiny (C may depend on them). Leave a fraction η<1
arbitrarily near one for any designated marks. The retained inequalities
for a genuine face can be multiplied at these complementary powers;
the extra feature marks do not remove the mandatory reserved Haar
envelope. The spectral seed lower bound is Z≥(c_ε m^(−15−ε))^V.
Taking the M-th root shows all unmarked costs are only m^o(1) on
the fixed patch, even for the entire signed local norm. This argument
is volume-uniform after choosing the seed for ε. No claim of a
uniformly finite positive local total mass in the m→∞ limit.

If F vanishes unless w_p≥κ log(m)/m, its additional angular cost per
copy is max(50/51,1−κ log(m)/m)^(ηm)≤m^(−η κ) for large m.
The disjoint faces can be reflected or reversed; the modulus of the
true trace is invariant. Thus the local variation on this threshold
set is ≤m^(−κ+o(1)), for every κ>0. The same proof works with
enlarged continuous test thresholds and dominated convergence/regularity
on each finite box. On the complement w_p^a ≤ (κ log(m)/m)^a;
choosing κ>a proves the first weighted estimate above.

For the intrinsic site diameter, the per-site radial mark is
Q=∏_{24 physical edges} max(249/250,1−(2/3)tanh²(r_e/2)).
As D↓0, the negative log is at least
(1/6−o(1)) Σ r_e² ≥ (1/2−o(1))D². For opposite diameter endpoints,
use six edge-disjoint 2-hop paths, each supplying ≥D²/2 in summed
squares. For adjacent endpoints take the direct edge plus four
disjoint 2-hop paths. It is the actual link K₂,₂,₂,₂, not a guessed
radial mass dimension. The coefficient 3 in Σr_e²≥3D² is attained
for opposite endpoints by putting all six other points on the common
geodesic midpoint. Outside a small radius for the edges Q is uniformly
below one. An intrinsic D≥κ sqrt(log(m)/m) tag therefore has local
variation ≤m^(−κ²/2+o(1)); the second estimate follows by splitting
at a sufficiently large fixed κ. No lower fluctuation bound or
Gaussian limit law is being inferred.

## Compact-link Wilson measurement, rather than only a spin-row proxy

Let U_p be the ordered fundamental product of the **actual SU₂ gauge
links**. If the four incident site diameters are small, their bare
boosts are within those diameters of the pinned vacuum. In the polar
model the actual compressed spin-½ word A is obtained by inserting
the four boosted corner matrices between the compact rotations.
Smoothness of this fixed finite-dimensional compressed matrix near I,
unitarity of the other factors and contraction give
||A−U_p||_HS≤C Σ_{v in p}D_v (uniform in the compact link rotations).
Everywhere the squared distance is bounded, so one can use
C Σ min(D_v,1)² instead on the right of the squared estimate.
Choose σ=sign(Re tr A/2), arbitrary for zero. Then

 ||σI−A||²_HS=2+||A||²_HS−4σ τ_p ≤4(1−|τ_p|);
 4[1−σ Re tr(U_p)/2]=||σI−U_p||²_HS
     ≤2||σI−A||²_HS+2||A−U_p||²_HS.

This squared-distance inequality is important: the naive linear
operator error alone would lose a square root. Consequently the
weighted local signed norm of 1−|tr U_p/2|² is O_ε(m^(−1+ε)).
For any FIXED contractible, tiled rectangular contour C, write its
boundary holonomy as the product of conjugated interior plaquette
holonomies (internal oriented links cancel, with their actual order).
Choosing their nearest centers and using unitary invariance gives
dist(U_C,{±I})²≤area(C) Σ_p dist(U_p,{±I})². The support is still
a fixed patch. Therefore its actual normalized SU₂ adjoint Wilson loop

                  I(χ_adj(U_C)/3) = 1+O_ε(m^(−1+ε)),

because χ_adj(U)=(tr U)²−1 and I(1)=1 for the signed theory.
The estimate even allows multiplying the difference by arbitrary
bounded fixed-patch tests. It is NOT a macroscopic physical-area
Wilson law, does not determine which fundamental center sign occurs,
and does not turn the full measure positive.

## The two-box physical quantity: logarithmic surface coefficient vanishes

At a cut with transverse volume S and clock length L, write ρ for
the true transfer spectral radius. The one-period nuclear estimate
bounds ||T||₁ by the original absolute one-clock integral. Sweep
an axis among the transverse periods of length K=max transverse L_i
as in the angular bound. It still works with the clock periodic at
ONE: an angular row involving the collapsed direction contains one
loop U_clock(x+1) as its pivot; a repeated SWEEP link is held fixed,
not integrated as pivot. Thus per transverse site,

    (log ||T||₁)/S ≤ (−15+9/(2K)) log m +O(1).

The long-seed lower bound, taking an even clock N→∞ at fixed m,S,
gives (log ρ)/S≥−(15+ε)log m−O_ε(1). The difference
E_cut=(1/S)log(||T||₁/ρ) is ≥0. Uniformly when K→∞ it is o(log m).
Since ρ^L≤Z_L≤ρ^(L−1)||T||₁, growing that axis to ANY even length
lowers the old log density by at most E_cut/L. Apply this along four
axes taking larger rectangles, then the thermodynamic limit at FIXED
cutoff. For boxes with all L_i→∞ (in particular fixed physical size),

  0≤G(B)=log Z_m(B)−Vp_m ≤ o(log m) V Σ_i 1/L_i.
  0≤−log R_B(2B) ≤16G(B)=o(log m) V Σ_i 1/L_i.

The little-o is uniform in larger geometric comparison boxes, because
their transverse period maxima never fall below the initial minimum.
This replaces the earlier o(m) area coefficient. It still permits
an exponentially small double ratio and is NOT a proof of noncollapse.

Finally the new lower pressure bound sharpens the genuinely compact
rapidity approximation: on log V=O(m) take
R=(log V)/4+6 log m and s=4−1/m. In the one-star tail estimate
T=3−s/4=2+1/(4m), so M_s≤Cm⁷. Then V M_s exp(−sR)Z^(−1/V)
=O_ε(m^(−2+ε)) and (1+x)^V−1 gives the same vanishing relative
error for Z at this cutoff. For 2B increase R according to the
actual doubled V or use the larger cutoff on both boxes. No claim
that this is optimal for the signed model.

**Verification:** HanSignedMicroscopicWidth a019f651 checks the true
compact/compressed Hilbert–Schmidt squared-distance link, actual SS
incidence routes, and squared energy. HanLogSurfaceEntropy c21fba48
checks the spectral cut/area telescoping and cutoff budget. Analytic
Haar/OS joins and the claimed asymptotic limits are explained above
and are not a present fully kernel-checked theorem.
