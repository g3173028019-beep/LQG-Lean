[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Measured positive proper duration on the ordinary QSD scalar physical band

The scalar parameter previously gave true finite-displacement histories on the selected positive-frequency branch, but parameter duration is not automatically proper duration for an evolving total volume. Here the scalar's actual physical momentum and inverse-volume rate are used to define a positive operator-valued duration and a normalized joint time/geometry measurement. The construction retains the two different volume wings; it does not substitute an expectation value into the lapse. Original Euclidean and Lorentzian QSD I words are unchanged. The homogeneous free massless scalar and its lapse ordering remain the expressly selected matter sector, not a local matter completion of QSD.

## Exact positive inverse rate and monotonicity on the true finite chart

Let P denote a strictly positive physical frequency band K=sqrt(Theta) in [a,b], 0<a<=b<infty, in an actual finite angular/radial chart (all labels of each retained history, not a selected angular-mode projection). Raw Theta=−2 sqrt(V) H sqrt(V) factorizes; the zero-total-volume kernel is orthogonal to P. On Q={V>0}, A=V^−1/2 is defined spectrally and finite positive. Write A_P=P A P on P. If the nonzero-spectrum physical volume lies in [v_min,v_max], then v_max^−1/2 P <= A_P <= v_min^−1/2 P. In particular it is invertible on P. The inverse proper rate for the negative scalar momentum branch, with the same symmetric current choice as the unit-lapse locality construction, is

    L_P=A_P K A_P,   Omega_P=−L_P,
    R_P=L_P^−1=A_P^−1 K^−1 A_P^−1.

The two-sided exact inverse is the Lean ring identity. The same physical-volume sandwiches occur in the undensitized shell's derivative; P here specifies a measurement protocol restricted to a physical energy band. No equality between K and the volume operators is invoked. A sign-consistent fixed negative-frequency scalar evolution can be followed in either orientation of its parameter; the duration below is magnitude along the selected orientation.

For every vector x in P,

    ||A_P^−1 x||² / b <= <x,R_P x> <= ||A_P^−1 x||² / a.

The volume spectral bounds give

    (v_min/b) P <= R_P <= (v_max/a) P.

Set the positive elapsed-parameter variable s>=0 and evolve using the chosen actual K generator with its prescribed orientation. Define

    R(s)=U_s^* R_P U_s,
    D(t)=integral_0^t R(s) ds.

Each D(t) is positive self-adjoint, and for t2>t1

    (t2−t1) v_min/b P <= D(t2)−D(t1) <= (t2−t1) v_max/a P.

Thus any state has strictly increasing proper duration expectation and the duration difference is spectrally bounded away from zero. This is an operator inequality, not a claim that sharp spectral projectors at different times commute, or that D(t) is a self-adjoint canonical conjugate to semibounded K. Unitary conjugation cannot change these bounds even when all live angular degrees and arc history change. Fixed-chart microscopic v_min may scale with eta; its strict positivity alone does not yield a macroscopic lower bound through arbitrary refinement.

## A positive normalized joint geometric measurement

For fixed T>0 define Q_T=D(T); it is invertible on P. For any Borel interval B subset [0,T], set

    E(B)=Q_T^−1/2 [integral_B R(s) ds] Q_T^−1/2.

This is an exact countably additive positive-operator-valued measure with E([0,T])=P. A state may be used directly with this operator-normalized protocol; its law is NOT generally the scalar state-dependent ratio <R(s)>/<Q_T>. Each bin effect follows the elapsed proper-rate weighting without a fictitious predetermined sharp classical duration.

Let 0<=X<=P be an actual bounded physical geometric effect, e.g. the compressed spectral detector for a genuine flux-Gram, area or independent closed-loop observable. A joint two-outcome measurement in the bin B is

    E_X(B)=Q_T^−1/2 integral_B R(s)^1/2 U_s^* X U_s R(s)^1/2 ds Q_T^−1/2,
    E_(P−X)(B)=E(B)−E_X(B).

Both effects are positive and sum exactly to E(B). The finite algebra includes the complement identity, not an illicit commuting product of rate and geometry. It yields a joint rate-weighted time-bin/geometric detector with real complete-observable transport of the actual QSD field geometry. It does not assert simultaneous exact measurements of arbitrary noncommuting local geometric quantities.

## Macroscopic nonzero elapsed interval on the moving regular sector

On the preceding regular comparison chart the physical total volume is bounded in a fixed [v_min,v_max] independent of the mesh: V=ell^3 sum_i v_i and the fixed-volume spatial domain has O(ell^−3) actual cells, each regular local normalized volume lying in a fixed positive compact sector. Smooth clamp completion gives the same uniform bounds globally on the comparison graph-history Hilbert space, while agreeing with the ordinary AL volume on good histories. On a fixed compact positive physical-frequency band [a,b], the exact duration thus remains between nonzero macroscopic constants times field duration, uniformly through refinement. There is no small microscopic eta in this comparison; R has physical volume per scalar momentum units.

For raw infinite true frequency extensions V need not have a uniform upper bound. A bounded smooth regular physical rate detector is used rather than silently treating its exact unbounded inverse as bounded. With h a smooth energy collar identically one at the occupied positive band and supported away from zero, the positive completed sandwich on the full space may be taken as

    A_eff=h(Theta) A_reg h(Theta)+a0(1−h(Theta)^2),

where A_reg is the positive bounded reciprocal sqrt of the same physical regular volume and a0>0 is a fixed collar completion. Complete the positive sqrt-frequency outside the band with a strictly positive smooth function K_eff having fixed bounds. The completed inverse rate A_eff^−1 K_eff^−1 A_eff^−1 is uniformly bounded above and bounded below, and commutes with all class permutations of the actual original H/V construction. No hard spectral projector continuity is needed. True and comparison positive propagators, and smooth energy functions on bounded readout states, agree by the previous direct physical-path guard criterion. For these regular detector functions one uses the product telescoping and inverse identity on both wings: if positive bounded S and S' have common lower c>0, S^−1−S'^−1=S^−1(S'−S)S'^−1, so state convergence on the finitely many inverted comparison wings suffices. In the fixed-mesh j→∞ limit those wings can be included in the same actual physical leakage hypotheses. The joint geometric effects can alternatively be completed with bounded actual flux/old-loop detectors and compared in the same state-dependent norms. This gives finite physical nonzero proper-duration measurement conditional on actual path regularity, not a proof of that guard criterion. The exact finite ordinary-chart operator result above needs no such guard or approximation.

## Regional synchronization measured against positive proper duration

The moving total-flux Euler rate C_N^geo previously used the actual local Hamiltonian residual and measured volume fraction. On its regular positive-frequency band, C_N^geo−r_N has small norm on the required energy wings in the conical all-mode and smooth warped transverse-mode families. Add a bounded regular duration rate R before Heisenberg transport. At each fixed physical mesh the genuine original commutator expansion for regularized finite words gives [C_N,R]=O_mesh(j^−1) and [f_N,R]=O_mesh(j^−1): [H_N,V] is a fixed-length magnetic derivative and [H_N,H] vanishes on the independent old-color local factors; the fixed mesh smooth collar functions and uniformly invertible rate walls transmit their commutator bound via the divided differences and inverse identity. The elliptic Sylvester integral uses the positive energy gap. The approximation is sequential: choose j large enough for these actual fixed-mesh derivative constants along all wings before reducing ell. Exact class permutation symmetry is retained by the common volume/energy detector. Therefore the prior centered fraction estimates also apply on R-weighted physical inputs, and the same residual estimates remain valid up to those controllable commutators.

Use the Hermitian duration-weighted accumulated regional response

    D_N(T)=integral_0^T U_s^* {R,C_N^geo}/2 U_s ds.

The difference from r_N D(T) is bounded by half the sum of the errors R(C_N^geo−r_N) and (C_N^geo−r_N)R on the evolving state. The preceding norm estimates on both required wings imply convergence to zero at fixed T in those symmetry-protected spatial modes, while D(T) has a uniform positive lower spectral bound. This is synchronization for a measurable proper duration rather than only a formal field increment. Nonuniform geometry and genuine graph-history evolution are kept. A strict lower bound on the measured duration says nothing by itself about GR-correct local metric motion; the independent longitudinal dynamical limit and proof of sufficient actual regularity remain open.

Lean checks the exact noncommutative ordered inversion, derivative, bin normalization, effect complement and finite positive interval algebra. Spectral inequalities, continuous measure/instrument, fixed-mesh commutator estimates and their conditional physical-path transfer are analytical.

