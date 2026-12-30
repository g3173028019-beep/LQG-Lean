[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical SIGNED partition with actual fundamental-row sources for both curvature energy and center flux

The absolute numerator in the full-shell bound is no longer needed for
these source choices. Let τ_p be the actual real, identity-normalized
Lorentzian compressed spin-half trace (−1≤τ_p≤1), not a Poisson- or
heat-kernel replacement. On the original physical even tori define
 D=(m/2)Σ_p(1−τ_p²),   J=(1/2)Σ_p(1−τ_p).
Use B, the clipped seven-boost site action, from continuum-han-global-
shells.md. D is center-even, J distinguishes signed fundamental rows;
these are smooth actual observables even at a trace zero. For fixed
u,h≥0 and real s in a sufficiently small fixed neighborhood of zero,

 (1/V)log [∫ W exp(−uD+sB−hJ) / ∫W]
 → −(9/2)log(1+u)−(21/2)log(1+u−s)+P(q exp(−h))−P(q).

BOTH integrals here retain every original microscopic sign. Their
finite-box even partition positivity is established; no unsigned
surrogate appears in the claimed transform. For example h alone is
a physical lattice source that continuously depletes the true center
surface activity, not a reset of the model to an independent Ising
ensemble. D alone has signed pressure shift −15log(1+u), independent
of the actual finite gamma and fixed q in the controlled band.

## A face tilt with positive coefficients on the true seam, not just positive values

On a time-crossing face the genuine unstacked spin-half row is the
normalized Hilbert–Schmidt Gram of the true two-wedge side matrices
(HanCrossingGram.matrix_gram at spin label n=1). On a spatial face it
is pointwise real and invariant under the clock mirror, as for the
original traced word. These properties hold in each of the four cuts
after proper reanchoring. This distinguishes D,J from the nonsmooth
absolute-row energy on which no such signed-source claim was made.

At fixed m and finite volume take k so large that a=um/(2k)≤1 and
b=h/(2k)≤1/2. Multiply each true face factor by
 [(1−a)+a τ_p²]^k  [(1−b)+b τ_p]^k.
These are finite polynomials with nonnegative coefficients in the
actual fundamental GRAM under reflection. The constant, sums, tensor
products and integer powers of positive semidefinite feature kernels
remain finite Grams. Their values on the physical configurations
ALSO lie in [0,1]; the latter alone would not prove reflection
positivity or Hermiticity of the transferred lattice. Repinning and
axis rotation preserve the transported fundamental statistic. The
remaining positive, fully reflection-invariant exp(s B_v) multiplies
spatial vertex weights and does not intervene in a crossing seam.
Each approximant consequently has a genuine finite Hermitian transfer
in any direction; do not assume it has no negative eigenvalues.
The polynomial tends pointwise to exp(−u D_p−h J_p).

For an enlargement from even L≥4 to even N, the finite spectral
comparison with two-clock Hilbert–Schmidt bound is
 Z_k(N)≥[Z_k(L)/Z_k(2)]^(N/(L−2))
whenever Z_k(L)>0: sum of Nth eigenvalue powers ≥rho^N, sum of Lth
powers ≤rho^(L−2) sum of squares. The two-clock absolute upper ≤C^(2S)
(S transverse sites) is uniform in k,m because both face tilt factors
are ≤1 and the small intrinsic boost source is paid by the true radial
cap. At EACH fixed m and finite lattice, dominated convergence, using
that same integrable cap, lets k→∞ in the actual transfer comparison.
There is no unlicensed infinite-dimensional feature-rank interchange,
nor a requirement that k be bounded independently of m or V.

On an even L~(log m)^2 seed all bad charts cost exp(−c(log m)^10)
against exp(O(L⁴+L³log m)) in the relative bound, using the absolute
upper and the true positive good seed. Finite u,h only alter its
O(L⁴) constant. The sign on the good seed is still positive since
all new weights are real and nonnegative; the lower partition's rate
matches the tilted open/relative Gaussian. Indeed if x=m(1−|τ|)
then m(1−τ²)/2=x−x²/(2m) exactly. Similarly J_p differs from its
0/1 central branch by ≤x/(2m). Thus the real u source scales all 9
compact and 21 boost Gaussian directions by 1+u before sB adjusts
the latter to 1+u−s. The h source changes the true local minus branch
q→q exp(−h), still in the convergent center expansion. This gives the
stated finite intensive shift. The physical-box absolute upper works
on every open partition with the same cutout/crossing estimates as in
the global-shell proof. The four signed two-clock enlargements supply
the matching lower, losing only O(log m/L) in per-site log. This also
proves the claim for arbitrarily large FIXED u,h (not scaling either
of them faster than the cutoff). All sources and the final shape
compensation use exactly the same face normalization as the original.

Under each tilted signed vacuum the *entire absolute variation*
outside an epsilon-window of
 D/V= (9/2)/(1+u)+(21/2)/(1+u−s),
 B/V= (21/2)/(1+u−s),  J/V=6r(q exp(−h))
is exponentially negligible relative to the true tilted partition.
This part follows from the absolute local-source comparison in a
small two-sided neighborhood of the tilt (absolute integrals need
no feature positivity), differentiability of P, and Markov. It does
not use signed Jensen or finite-size derivative exchange. In
particular the genuinely controllable signed source has separated
angular, boost and center responses. No finite-sphere physical mass
gap, physical-volume Gaussian fluctuations, or absolute O(1) box
free energy follows from these intensive responses.

Stock 2bc470b3 verifies the finite polynomial coefficient/pointwise
bounds and exact quadratic action conversion. Finite Gram positivity
uses the existing true crossing-row lemma; the full physical transfer
and asymptotic assembly is an analytic join, not a new core receipt.
