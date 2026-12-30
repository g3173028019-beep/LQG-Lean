[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Four-face flux-exchange response of exact screened ALM vacua

The preceding common-vacuum construction gives on-shell, noncoplanar genuine four-ray stars with exactly zero Ashtekar–Lewandowski volume. Is that zero merely a trivial inactive vertex? There is a sharp test with the ordinary face fluxes themselves. For four ordinary fundamental edges two gauge-invariant, area-preserving face-pair exchanges give a nonzero-volume reading with probability exactly **1/4** and value **nu 48^(1/4)**. Any gauge-invariant operation touching at most three ray groups gives zero. With large equal old spins k the two swaps give volume of order k with a k-independent positive probability, though the entire old-face reduced density stays unchanged. This is source AL quantum-geometry response of an initial physical state, not a claim that a flux pulse is a scalar-constraint-preserving time evolution or that its nonzero-volume output is another symmetric vacuum.

## 1. Only all four directions can produce nonzero volume

Use the geometry and the true normalized all-lapse common solutions in `alm2015-common-screened-vacua.md`, for the same original operator and [ALM 2015, Eq. IV.6](https://arxiv.org/html/1506.00299v1). At the selected noncoplanar star write A,B,C,D henceforth for the four TRUE total-ray generators including new special-loop endpoints. Initially A²=B²=C²=D²=0 on the state. For gauge-invariant vectors the signed cubic in the fixed tetrahedral orientation reduces to Q=4q, q=A·(B×C), as in the CP13 exact operator reduction. V=nu sqrt(|Q|), with the original constant nu. The factor four matters for the spectrum.

A gauge-invariant operator that touches no more than three ray groups (it may act on the old indices and even the loop indices of those groups) leaves the fourth a singlet and preserves the full Gauss condition. Three active effective spins in their invariant subspace have identically zero oriented volume: in a cubic A·(B×C) substitute C=−A−B on an invariant vector after moving C right. The commutator from the repeated A cancels that from the repeated B. If there are fewer than three active groups the result is immediate from the signed triples. This is an exact, representation-independent obstruction to exciting volume with fewer than four rays. A single source pulse on two old faces cannot do it.

Take all four ordinary old edges to carry genuine spin k. The unitary old-index exchange F_AB interchanges the two equal-spin magnetic index factors of the old A and B edges at this vertex, with remote endpoints untouched. It is a true gauge-invariant function of the ordinary pair flux Casimir: it has eigenvalue (−1)^(2k−j) in each old AB spin-j sector. Thus it preserves the old graph and four individual areas and is available in the algebra of ordinary gauge-invariant face fluxes; it is not a spatial diffeomorphism exchanging the labeled rays. Use F_CD analogously. No change is made to the constraint prescription.

Every ray spin-zero subspace is one canonical singlet between its old spin k and a loop aggregate spin k, tensored with unconstrained multiplicity factors. This follows from the unique invariant contraction V_k tensor V_k → C. Possible entanglement in those multiplicity factors and superposition of authenticated graph histories do not alter the following ray response. Before and after the pair pulses the ordinary old-face density is exactly the normalized identity: tracing the loop partners before gives a completely mixed old state, and conjugating it by any old-index unitary leaves it unchanged. Consequently the change in the actual joint-geometry volume is invisible to the *old-only reduced state*. It resides in the correlations of ordinary faces with the true loop endpoints.

## 2. Four fundamental faces: full two-point response law

For k=1/2 use the unitary pulses exp(i alpha F_AB) exp(i beta F_CD). As an identity in the true old pair algebra F_AB = 1/2 + 2 J_old,A·J_old,B. The ordinary bilinear inserts one vector operator into each of two independent aggregate singlets, so it maps them to two aggregate spins 1 coupled to their singlet. Its norm squared is (3/4)^2/3=3/16 since the old single-face spin covariance is delta_ij*(3/4)/3 on every ray singlet. Thus a partial swap takes that pair to aggregate (1,1) with probability (3/4) sin²(alpha) and otherwise (0,0). The second pair has the same independent law. Four ray Casimirs commute with the true AL volume. All sectors except (1,1,1,1) have an inactive direction and thus V=0. In the surviving sector the normalized effective state is the singlet in AB times the singlet in CD, with each individual group spin 1.

In the total gauge-invariant space of four spin-1 groups the internal pair spin h of AB and CD is 0,1,2. The input is h=0. Up to basis phases q is the three-channel Jacobi matrix with zero diagonal, an off-diagonal modulus sqrt(4/3) between 0 and 1, and sqrt(5/3) between 1 and 2. The next section derives both moduli without a numerical spectrum. Hence q³=3q, the nonzero Q² eigenvalue is 16*3=48, and its spectral probability on h=0 is (4/3)/3=4/9. Including the two independent pulse channels gives the closed exact probability law
      Pr[V=nu 48^(1/4)] = (1/4) sin²(alpha) sin²(beta),
      Pr[V=0] = 1−(1/4) sin²(alpha) sin²(beta).
Choosing full swaps (alpha=beta=pi/2, irrelevant phases) produces the promised probability 1/4. The initial and perturbed states have the same fixed individual ordinary puncture areas and exactly the same old-face density. The nonzero-volume probability starts at mixed fourth order for small pulses; one half of the process cannot be counted twice.

## 3. First two exact reduced transitions at arbitrary intermediate spin

For two full swaps at arbitrary fixed old k, crossing the two original old–loop singlets in each pair leaves the aggregate spins A,B equal to an integer ell=0,...,2k and coupled to their singlet. To derive its probability, trace out the complementary pair: the two magnetic factors now lying in ray A were drawn from separate previously uncorrelated spin-k singlets, so their density is I/(2k+1)^2. The aggregate-spin-ell projector has rank 2ell+1. Therefore
      Pr(ell)=(2ell+1)/(2k+1)^2 .
The CD pair gives an independent s with the same distribution. Q commutes with all four group Casimirs, so these are actual *conditional* sectors in a volume experiment, not a replacement by a classical mixture.

Set u=ell(ell+1), v=s(s+1), and denote the angular-momentum triple q=A·(B×C); no factor of 4 is absorbed in q. On the invariant coupled h basis, with T=A+B, the commutator [T²,A·C]=2i q fixes the off-diagonal matrix q. The individual vector A has h→h, h±1 coupling and only the adjacent terms survive the commutator. For the equal constituent pair ell,ell set M=A−B; M has no same-h component by interchange parity, and its total squared strength is 4u−h(h+1). At h=0 all 4u goes upward. Reversing the block by the trace over spin-1's three magnetic indices gives downward strength 4u/3 per input at h=1. Thus M's h=1→2 strength is (8u−6)/3. Since A=(T+M)/2, the corresponding adjacent strengths of A from 0 or 1 are g_0(u)=u and g_1(u)=(4u−3)/6 when ell≥1. The same formula with v applies on the CD side.

For clarity, the reduced singlet matrix of A·C from h to h+1 has modulus squared
      [(2h+1)/(2h+3)] g_h(u) g_h(v).
Indeed the vector blocks between irreducible spins h and h+1 are unique up to their reduced scalar. In the normalized invariant pairing of the two spin-h factors (normalized vectorization of the invariant identity, after dual identification), the dot contracts the corresponding three intertwiners by their Hilbert–Schmidt product. The sum of their squared norms on each side equals (2h+1)g_h. Dividing its geometric mean by sqrt[(2h+1)(2h+3)] gives exactly the displayed modulus before squaring; phases have no effect. The q commutator multiplies this matrix element by a number of modulus h+1. Thus
      |q_10|² = uv/3 =: A0,
      |q_21|² = (4u−3)(4v−3)/15 =: A1.
The second formula applies when both ell,s≥1; when either is zero, q is zero and the formulas below still hold because A0=0. Since q² acting on h=0 reaches only h=0 and h=2, the exact spectral moments there are
      <q²>=A0,     <q⁴>= A0²+A0 A1.
Thus no information on inaccessible higher h is needed to bound how often a positive geometry occurs.

## 4. Large old spin: a volume response of order k, not a rare-event moment

Put x=k(k+1). From the normalized trace on two independent spin-k factors, with u=(J+J')² and <(J·J')²>=x²/3, one gets E[u]=2x and E[u²]=16x²/3; use an independent copy for v. Averaging the previous identities gives
     E[q²]=4x²/3,
     E[q⁴]=(16x²/3)²/9 + (64x²/3−6x)²/45 .
For k≥1/2 the ratio E[q⁴]/E[q²]² is bounded above by 112/15; at k=1/2 it is exactly 4, consistent with the two-point law. Applying the elementary Paley–Zygmund bound to q², with threshold half its mean, now gives
     Pr[ V ≥ nu (32/3)^(1/4) sqrt(k(k+1)) ] ≥ 15/448 .
This is a fixed probability lower bound at the stated increasing scale, not just an unbounded moment from a diminishing tail. Conversely E[V⁴]=(64/3)nu^4 x², giving a uniform upper tail after dividing V by nu sqrt(x). The scales are consequently controlled without claiming a sharp single-star volume distribution or a regular classical tetrahedral shape. The pulse acts within fixed nonzero old-face area sectors and is independent of hidden multiplicity vectors; Q, V and the ordered quantum fluxes here are the actual AL expressions.

This response is an experiment on an initial **exact all-prescription on-shell state** in the kinematical/vertex algebra. Raw local volume and the pairing pulse are not shown to be Dirac observables, and the post-pulse state is not asserted to solve the Hamiltonian equations. An all-lapse positive-volume symmetric vacuum or physical-clock nondegenerate four-dimensional propagation remains open. The result identifies what internal geometric data respond and what ordinary face data provably fail to notice.

`LQG/Geometry/ALM2015ScreenedFourFaceResponse.lean` checks the finite adjacent strengths, three-channel polynomial, fundamental probability and eigenvalue, arbitrary-spin moment factorizations, exact kurtosis defect/bound and independent half-spin moment replay. Lean 4.37.1 was run on this isolated leaf. The normalized magnetic Clebsch pairing, true operator interpretation, Schur reduction and spectral probability consequences are derived here analytically.
