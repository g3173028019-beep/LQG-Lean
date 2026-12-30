[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Direct microscopic readout from the original compressed Han spin rows

Same physical signed vacuum, gamma convention and band as continuum-han-
full-compact-gaussian.md. No independence of the underlying faces
before taking the limit. Here the measured quantities are the original
one-face compressed spin rows, not only dressed link coordinates.
Fix one elementary square p. Put n=2j>=1, let sigma be its nearest
compact center, and write
  U_j^(m)=m [1-sigma^(2j) z_(j,p)],
where z is the real identity-normalized readSpin in the genuine stack.
The undressed/dressed definitions of the nearest center agree with
probability tending to one. The conclusion concerns arbitrary FINITE
collections of fixed spins, not spins growing with m.

In the actual joint limit there are just TWO nonnegative random
quantities on this square:
 A=|F_p|²  ~ 2 chi²_3,
 B=(1+gamma²)sum_(four corners)|y_(v,out)-y_(v,in)|² ~ (7/12) chi²_12.
They are independent; the same two variables serve all j. The four
corners in B are at different sites and join different half-axes.
The actual independent Gaussian stars give variance 7/[12(1+gamma²)]
per color per such contrast; F_p has covariance 2I and is independent
of the stars. Then precisely
  6 U_j/(j+1) = j A + B .
In particular the two original rows, spin one-half and spin one,
reconstruct A=6U_1-8U_(1/2) and B=8U_(1/2)-3U_1. The recovered
variables have the indicated nondegenerate independent distributions;
the nonnegative two-dimensional cone is a result, not a condition on
the measurements. All other fixed-spin losses are predicted from
those two rows. The actual fundamental loss is
  U_(1/2) ~ (1/4)chi²_3 +(7/48)chi²_12
with independent summands, mean 5/2. Summing six face orientations
at a site gives the previously obtained total energy 15.

**Obtain the coefficient from the actual beta row.** For a small
physical rapidity b, the axial variable in the actual symmetric
magnetic kernel is r=b/2. At label k=0,...,n the magnetic number is
j-k and (1+u)/2 is beta(n-k+1,k+1) in the forward convention. The
first-order phase is [(n+2)gamma u/2] b and its coherent compact
rotation is gamma(j-k)b. Subtract that rotation exactly as in the
previous phase-dressed proof. The residual response has zero
conditional mean and variance gamma²(k+1)(n-k+1)/(n+3) in each
magnetic eigenstate. Averaging over the n+1 normalized row states
gives gamma²(n+2)/6, since sum_(k=0)^n(k+1)(n-k+1)=(n+1)(n+2)(n+3)/6.
The real attenuation also contains
 (n+2)(1-u²)b²/8 from the modulus of the beta kernel:
the equal-weight mixture of these beta laws is uniform on u∈[-1,1]
by the binomial theorem, hence E(1-u²)=2/3. In total the real
trace loss of a dressed corner at second order is
 (j+1)(1+gamma²)b²/6. The unitary compact trace in spin j gives
 j(j+1)|F|²/6 by the second moment of the magnetic numbers. The
residual corner matrix has zero first derivative, so no extra
cross term survives in the cyclic four-corner trace. Fixed-spin
C³ remainder times m tends to zero on the same local shrinking
chart; center flips supply exactly sigma^(2j). This identifies both
coefficients without extrapolating from the fundamental row.

For example, in the normalized occupation face W_p itself the earlier
true central-height ratio and depleted-tail estimate give
 |W_p| -> q^{1_(sigma negative)} exp(-U_(1/2)).
Hence for s>=0 its true local signed moment has limit
 [1-r(q)+r(q) q^s] (1+s/2)^(-3/2) (1+7s/24)^(-6),
where r(q) is the actual Z2 negative face density, not its truncated
series. Center/boost/compact leading fluctuations were proved mutually
independent. For the signed *face* rather than its absolute magnitude
one must keep the parity in the true chi_m=(-1)^m eta(t), even
though the full torus vacuum here is the original signed law throughout.

**Undressed original compact Wilson angle and the sign of gamma.**
In one common tree frame let D_p=sum_(v in p)(y_(v,out)-y_(v,in)),
including the cyclic traversal convention. Expansion of the exact
physical link dressing U'_e=K_(v,e) U_e K_(w,bar e)^(-1),
K_a=exp(i gamma b_a·sigma/2), gives
 F_bare,p=F_p-gamma D_p.
Replacing the dressed tree transport by the bare one changes the
center-removed scaled log only by o_P(1) on fixed paths. D_p is
centered Gaussian independent of F_p, with per-color variance
7/[3(1+gamma²)]. Thus the direct original bare square-angle
covariance per color is
 2+7 gamma²/[3(1+gamma²)].
Unlike this even one-point number, a joint measurement has
  E(F_bare,p · D_p) / E |D_p|² = -gamma.
The dot product is invariant under a common compact root rotation;
the sign uses the indicated forward choice of boost generator and
loop traversal. Reversing orientation on BOTH observables does not
change the ratio. No sign parameter of a universal IR theory is
being extracted from a macroscopic experiment.

Core HanSpinRowTomography 86bfe00e independently sums the actual
magnetic-channel variance and checks the two physical rows and
cross-response. The chart Taylor estimates and the full distributional
identification are analytic joins to signed limiting laws already
proved in the adjacent notes.
