[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# In the balanced fixed-volume curved sector, raw local geometric clocks synchronize in state norm down to shrinking physical regions

The cut insertion in the exact regional identity generally cannot be discarded. The connected opposite-tick example used extensive gravity energy and did not work in the physically fixed-volume refinement. On the smooth-lapse-balanced curved CMC states we can now control the *actual uncorrected* regional clock: for every bounded smooth material weighting, and even for a positive bump with slowly shrinking physical support, its calibrated scalar-time rate agrees with its physical volume fraction in state norm. This is a positive initial dynamical result. It is not true of every globally positive state and does not give a mesh-independent duration.

## The crucial small *mean* and variance of a smooth interface

Use the warped CMC data, slope controls, inverse-j imaginary second-jet tuning if desired, real limiting block filters, and the ordinary original E/T source/one operators of the preceding packets. At each fixed n take the cutoff hierarchy before the next n. Write ell=Theta(n^-25), q=Theta(n^75), E_* = sum alpha_i=Theta(q ell²)=Theta(n^25)>0, v=sum v_i=Theta(q), and k_*²=2v E_*. Let A_tot=−S; on the true positive input A_tot/E_* stays in a compact interval bounded away from zero and one may center at 1. Set r_N=v_N/v using the measured reference volume. At the limiting chart the discrepancy of the true squared-clock rate from the desired 2 r_N K² is

    E_N= −v(S_N−r_N S)+I_N,          K²=−2vS.

The fine weighted Hamiltonian constraint estimate gives ||(S_N−r_N S)psi||/E_* <= C n^-1 ||N||_(C51) (plus the smaller normalized total-window contribution, already included). This term commutes with S. The point needing proof is I_N/k_*²: the crude bound from the regional operator norm is not small at fixed physical volume even for a smooth boundary.

For a smooth N, each undirected edge weight w_e=(N_v+N_w)/2 satisfies |w_e−N_v|<=C ell ||grad N||. Group its true endpoint terms by star. The bare volume part of I_N/(v E_*) is a sum of bounded scalar d_ve multiplied by S on the input band; its state norm is at most C ell ||grad N|| since v=Theta(q). The potentially large term, up to a fixed constant, is

    Y=1/E_* sum_(v,e) (w_e−N_v) h_ve .

Each h_ve is the genuine local gravity derivative of the single-edge gauge-invariant B_e. On the full regular angular chart these are real bounded Hermitian first currents: they are real linear contractions of the previously established full relative magnetic/true inner-frame moment rows and the radial energy row. Reversal of the old link changes the shared axis and variation together; it does not introduce an imaginary commutator into this first-current basis.

A mere O(ell) mean per normalized h_ve would not suffice. In the chosen warped CMC preparation the physically specified endpoint connection velocity in the symmetric material gauge is z_ve=D(c_v)(x_b−c_v)=O(ell). So too is the local polar-frame angular velocity at v. Indeed normalized face momenta have proper rate (theta I−K)f_e+O(ell) by the differentiable geodesic-length simplex construction. Written as the matrix multiplying its own initial face frame, theta I−K is symmetric. At the identity the polar factor's derivative is just the skew part, which vanishes; the residual polar-frame velocity is O(ell) uniformly over the reference compact shape neighborhood. Only the relative z_ve−lambda_v is needed, invariant under common local gauge rotations. Its contribution to ell J_prop(B_e) at v is O(ell²). The density correction (S/v)d_ve to this *dimensionless* endpoint current has mean O(ell²) as well. The 18-moment fit after the energy filters has mean error O(n^-54)=o(ell²); its finite linear combinations determine that same endpoint contraction (one may add the radial sum at v if using only relative derivatives). Therefore |<h_ve>|<=C ell² for all endpoints of the selected states. This uses the actual fitted moving frames, not just smallness of the closed regional Hamiltonian residual.

Consequently |<Y>|<=C ell ||grad N||. The HILBERT SPACE norm about this mean is small too. Divide the weights by ell ||grad N||, group the four bounded endpoint contractions into one real Hermitian star current, and apply the earlier conditional two-site real-current estimate on every block. In a block the rms of its weighted average is O(q_b^-1/2+w^-2)=O(n^-36), with no independence assumption *after* filtering. Triangle over the block contributions suffices and does not add a factor n³ after volume averaging. Since q ell/E_*=Theta(1/ell),

    ||Y psi|| <= C (ell+n^-11) ||grad N||.

The same result applies in the real limit of the finite second-jet preparations since their imaginary imbalances vanish at each fixed mesh before further refining. The conclusion is not an assertion for the instantaneous jump of an arbitrarily sharp characteristic function.

## Noncommuting inverse-frequency wings: a second commutator is essential

Small norm of E_N psi alone does not imply small calibrated current. A naive multiplication by the unrestricted norm of Y (as large as O(ell^-1)||grad N||) would destroy the estimate. Normalize energy by L=A_tot/E_*. For each v, i[h_v,A_v] is purely imaginary Hermitian. Its real-state mean vanishes exactly after the real spectral filters; the previous double-Fourier two-site estimate without the real sum-frequency gain gives rms O(q_b^-1/2+w^-1)=O(n^-18) for a weighted average of these insertions. The fixed-density normalization q ell/E_*²=O(1) implies

    ||[Y,L] psi|| <= C n^-18 ||grad N|| .
    
Moreover ||ad_L²(Y)|| <= C(q ell/E_*³)||grad N|| = O(ell)||grad N|| in unrestricted operator norm on the bounded limiting angular Hilbert space: only same-site nested commutators survive; different site energies and endpoint actions commute. The bounds remain valid for either sign convention for the commutator. A standard Fourier Duhamel expansion with one additional commutator therefore implies, for a smooth compact scalar g,

    ||[Y,g(L)] psi|| <= C_g (n^-18+ell) ||grad N|| .

For example move the once-commuted [Y,L] through one exponential by a second Duhamel integral; the constants require only the first two absolute Fourier moments of g. For normalized Sylvester wings g_s(L)=h(L) exp(−s sqrt(L)), h a smooth compact collar identically one on the incoming energy band, C_g<=C(1+s)^M exp(−c s) for fixed M,c>0. The incoming state itself is unchanged by h. Reciprocal wings with smooth bounded extensions on the same positive normalized band obey identical integrable estimates.

Combining these controls, on any incoming damped wing E_N/k_*² has norm bounded by an integrable s weight times
    
    e_n(N)=C [n^-1 ||N||_(C51) + (n^-11+n^-18+ell)||grad N||].

The positive-band equation {K/k_*, C_phi(B_w)/k_*−r_N K/k_*}=E_N/k_*², with two physical energy legs, and its convergent positive Sylvester inverse now give the strong small normalized RAW-rate discrepancy. The same bound applied to both smooth reciprocal wings gives

    ||(C_phi(T_N)−r_N) psi||<=C e_n(N)+o(1),
    T_N={K^-1,B_w^phys}/2 .

For definiteness use detector output energy collar with normalized L, for example [1/3,3], extending its reciprocal smoothly outside while remaining the true reciprocal in a smaller collar. A one-site h shifts A_tot spectral support by at most twice its uniform one-site energy norm (all other A commute with the insertion), so its output from the true incoming shell stays in the chosen collar for all large n. S and volume terms preserve that support. This identifies the limiting full positive derivative of the detector on these states with the two-band-leg calculation, without a claim about the root at zero. At each fixed n actual spin approximants may equally use a smooth explicit physical two-leg envelope for the diagnostic rate; their inserted moments converge by the fixed finite-graph transfer. For the actual raw B_w the only smooth weighting is the spatial edge weight, not subtraction of a separately measured interface. No interchange of the high-spin and fine-mesh limits or of unbounded raw generator norms has been used.

## From one global tick to regional synchronization

A smooth fixed test N therefore gives an uncorrected gravitational time-reading rate equal in probability to the measured reference volume share r_N. More locally take a fixed nonnegative nonzero smooth bump at a material point and radius L_n=n^(-1/120), zero outside a ball of order L_n, amplitude fixed. Its C^51 norm is O(L_n^-51), gradient O(L_n^-1), and the genuine Regge volume fraction r_N=Theta(L_n³): the mesh ell and block size n^-1 are far smaller than this radius, with uniformly smooth positive volume density. Then e_n(N)/r_N tends to zero, since 120>51+3 and 11*120>1+3. Thus the *per-volume* scalar reading C_phi(T_N)/r_N tends to 1 in state norm in a genuinely shrinking spatial detector. Two such separated material windows on the same normalized positive scalar state have a negligible difference of their per-volume rate operators on that state, without first inserting local gravity energies into their definitions. Simultaneous comparisons at fixed finite confidence can use the same soft projections as previously.

This uses the proper first-jet/near-zero polar rotation feature of the specified curved CMC preparations; neither arbitrary local states nor their individual four-valent microscopic velocity need be sharp. A hard unsmoothed cut may retain a boundary noise floor. The result is at the relational clock event, not a positive-duration synchronization theorem uniform in these shrinking windows. The earlier unequal or opposite rates on globally allowed but locally unbalanced extensive data do not contradict it. The Lean leaf checks the Euler discrepancy, same-star nesting, polar-skew identity and exact scale inequalities; the noncommuting two-wing concentration and physical refinement are analytical.
