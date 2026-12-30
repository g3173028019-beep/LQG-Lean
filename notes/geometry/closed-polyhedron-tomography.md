[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exactly complete finite-valence tomography with *closed* shape probes

Let H=Inv_SU2(⊗ᵢ Sym^{m_i} C²), D=dim H, fixed doubled spins with H≠0.
The following uses the real physical Haar projector P, not a formal symbol
algebra, and is a finite-spin statement. There is a FINITE set of normalized
projected spin coherent states with exact classical closure Σᵢm_i n_i=0
whose rank-one projectors span EVERY Hermitian operator on H. One may
select exactly D² independent projectors; no large-spin limit or weak
readout of noncommuting pairs is needed. Classical closure of the chosen
labels does not imply that an unknown state is a classical polyhedron.

Proof and a constructive grid:
1. Extend any operator A on H to PAP on the product (P acts as identity on
H). In the unnormalized magnetic coherent chart |1,z>^{⊗m}, its diagonal
coherent expectation is a polynomial in each z_i and w_i=conj(z_i) of
bidegree (m_i,m_i). Its coefficient at ∏z_i^{k_i}w_i^{l_i} is exactly
the product-basis matrix entry times positive square roots of binomial
weights (and possibly transpose from bra-first notation). Thus if this
polynomial vanishes identically as an abstract polynomial, A=0.
The physical normalized projected reading is this polynomial divided
by ||P ⊗ (1,z_i)^m_i||², a positive, exactly determined magnetic
hafnian on stable points. Knowledge of the preparation spinors fixes
this norm, so no state-dependent normalization is being assumed.

2. For each spin m choose m+1 strict positive squared radii t_0,...,t_m
all distinct. On circle |z|²=t_j use 2(m−j)+1 distinct phases, e.g.
rational phases by stereographic parametrization of the phase circle.
The number of local points is exactly (m+1)², the dimension of the
complex operator space of one spin. The tensor product of the local
grids determines every product-operator polynomial by applying unisolvence
to one variable at a time and then separating the remaining coefficients.

Here is the local algebra. If a polynomial of bidegree (m,m) vanishes
at 2m+1 distinct z on XY=t₀, multiply P(z,t₀/z) by z^m to obtain an
ordinary degree≤2m polynomial; it vanishes identically. Reduce each
monomial modulo XY−t₀ by removing equal powers of X,Y. The remainder
is a constant plus powers X^d or Y^d. On the circle they have distinct
Laurent modes, with nonzero t₀^d factors for the negative modes, so every
remainder coefficient is zero. It follows that P=(XY−t₀)Q with bidegree
(Q)≤(m−1,m−1); indeed the elementary identity
 (XY)^b−t₀^b=(XY−t₀) Σ_{v<b} (XY)^v t₀^{b-1-v}
gives this factorization term by term. On the other circles the factor
is a known nonzero constant. Induction proves unisolvence down to degree
0. Equivalent Newton basis at stage j consists of ∏_{p<j}(XY−t_p)
times 1,X,...,X^{m−j},Y,...,Y^{m−j}; its diagonal evaluation block,
after row scaling z^{m−j}, is an ordinary Vandermonde with nonzero column
factors. This construction is exact, not numerical tomography or a mere
dimension count for a family of states that might miss whole coherences.

3. Give DIFFERENT faces disjoint radial annuli. Consequently in every
tensor-grid tuple, all projective spinor rays are pairwise distinct even
if particular phases agree, and no pole at z=0 occurs. If
2 max_i m_i < Σ_i m_i, each tuple is strictly stable. The established
coercive balancing proof in coherent-boost-and-saddle.md supplies one
common positive SL2(C) boost per tuple that makes Σ m_i n_i exactly
zero. ComplexFrameProjection shows applying that boost only to the kets
does not change ANY gauge-projected component before renormalizing
individual legs. Normalization of the legs multiplies the projected
state by a single nonzero scalar; therefore the normalized projected
ray and its projector are literally unchanged. Every grid point is
nonzero by HermitianSpinorCriterion. Thus we may *prepare and measure
only normalized classically closed quantum polyhedra* and the grid
still separates all matrices in H, including imaginary coherences.
Closed representative uniqueness is only up to a rigid rotation, which
cannot change the singlet reading. Angle-only real projections do not
contradict this result: reflected shape probes need not be the same
complex ray.

4. Finite-dimensional real duality now says the finite projector list
spans Herm(H). Discarding dependent rows by exact Gaussian elimination
in the raw polynomial coordinates gives exactly D² independent normalized
projectors (D²−1 independent traceless unknowns if the trace is fixed).
The pre-boost raw Gram is algebraic for rational/radical input and is
sufficient for pivoting, so no exact numerical boost solver is required
to *identify* which ray projectors suffice. This is a constructive
upper grid for bounded spins, not an assertion of good conditioning.
If a face saturates twice its weight = total, the only possible singlet
is the maximal-coupling singlet, D=1: the exact half-saturated projection
law, or the one-dimensional maximal tensor channel, gives this. Closed
collinear antiparallel representatives suffice. Spin-zero legs may be
removed, the empty/singlet-only problem is trivial, and no H exists
when parity/triangle conditions exclude it.
