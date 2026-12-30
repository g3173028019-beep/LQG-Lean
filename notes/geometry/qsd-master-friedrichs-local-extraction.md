[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Constructive local Friedrichs extraction of the actual finite geometric point channel

The gaplessness and forward-column identities do not give the matrix of the full point projector on a finite geometrical preparation. This note gives a rigorous local finite-system route to that matrix, using only the actual form (2.27) and finite orbit supports of the published graph-changing [QSD VIII Theorem 3.2](https://arxiv.org/html/gr-qc/0510011). It also distinguishes two potentially different infinite-dimensional closures that must not be silently identified when solving the local weak equations.

## A countable reducible support from real graph adjacency

Let M be that positive Friedrichs operator on H_diff. In the actual normalized orbit basis its finite-span matrix has finite rows/columns: two orbit states can couple only when both arise from the same true C_v† forward source column. Fix as a concrete finite preparation J the all-two-scalar-arc geometry of the previous genuine closed five-star point packet. Its dimension is 4⁵; J has finite magnetic/orbit support. Let S₀ contain this support (and if desired the support of the known exact finite retuned solution F with J*F=I). Define S_(n+1) from S_n by adjoining every orbit state with nonzero actual Master matrix element to a state already in S_n. Each finite neighborhood is finite by the genuine parent/descendant theorem, and the union S has at most countable size. No cutoff on magnetic intertwiner multiplicity at a visited graph is substituted for the true finite basis. This is a mathematically specified enumeration, not a claim that every enormous finite matrix has already been constructed.

The projection onto ℓ²(S) genuinely reduces the Friedrichs operator: on the initial finite form core the form has zero cross terms between S and its complement, by construction and symmetry. That projection is a contraction in the closed form norm by positivity, extends to the closed form domain, and the usual form-operator representation implies the two Hilbert components reduce M. The finite span of S remains a form core for the restricted operator. Thus this extraction can take place in a separable true graph-induced subspace even if H_diff as a whole has uncountable moduli. No unsupported assumption that old-color sectors survive graph-changing erasures at infinite depth is used.

## Finite resolvent approximation with a rigorous certificate

Let E_n be the projection onto the finite span of S_n and M_n=E_n M E_n there. This is exactly the positive finite compression of the real Master matrix. For t>0 write R_t=(I+tM)^(-1), R_(n,t)=(I+t M_n)^(-1) E_n. For every x in the finite J range put z_n=R_(n,t)x. The strictly positive form a_t(u,u)=||u||²+t Q̄(u,u) has the complete-square characterization
     <x,R_t x> = sup_(u∈Dom Q̄) [2 Re<x,u>−a_t(u,u)] .
The finite optimum over E_n is z_n and its value <x,z_n>. Since the union of E_n is a form core, these optima increase monotonically to <x,R_t x> for fixed t, and the form distance a_t(z_n−R_t x,z_n−R_t x) tends to zero. This is actual Friedrichs resolvent approximation, not an inversion of a formal infinite matrix or an uncontrolled graph-boundary condition. In particular it gives strong convergence, and for our finite rank preparation J convergence is in operator norm on its source data.

There is an *a posteriori* upper certificate computable with one extra genuine graph neighborhood. Define r_n=x−(I+t M) z_n. Though the true inverse is unknown, r_n has finite support because M maps the finite orbit span into itself. Its components in E_n vanish by the finite linear system; every remaining component lies in the next Master adjacency neighborhood. Since z_n is in Dom(M),
     R_t x−z_n=R_t r_n ,
     <x,R_t x>−<x,z_n>=<r_n,R_t r_n> ≤ ||r_n||².
The equality follows by expanding the exact variational error, or using E_n r_n=0 and symmetry. Thus the same graph-finite calculation yields both a lower bound and a certified upper bound on the full true resolvent, and ||R_t x−z_n||≤||r_n||. No unproved finite-span OPERATOR-core property of M is required for the certificate, and we do not claim ||r_n|| necessarily tends to zero for an arbitrary exhaustion: form convergence alone is enough for the exact limit, but need not force the unweighted outside residual to converge.

## Extracting the physically calibrated geometry

Let P be the true Master atomic projector (not the additional joint-H weak-kernel projection). Its matrix in the actual finite preparation obeys
     K=J*PJ = inf_(t→∞) J*R_t J = inf_(t→∞) sup_n J*R_(n,t) J
in the monotone finite-dimensional quadratic-form sense. The order matters: taking t→∞ first at each finite matrix finds its exact finite-support point solutions and does not by itself exhaust the true Friedrichs point kernel. No uniform rate of increasing t follows from the earlier high-spin near-zero packets.

For the specific actual retuned F packet, G=F*F>0 and PF=F,J*F=I give a nontrivial known lower bound K≥G^(-1). If additional exact finite point waves are found, their physical Gram projection yields a stronger lower bound; it remains a genuine bound even if invisible solutions exist. Define Z_(n,t)=R_(n,t)J, X_(n,t)=J*Z_(n,t), and E_(n,t)=J−(I+t M)Z_(n,t) as finite matrices. The previous resolvent certificate, applied to every source vector, gives the Loewner sandwich
     G^(-1) ≤ K ≤ X_(n,t)+E_(n,t)* E_(n,t).
The upper bound is therefore directly and rigorously computable at finite depth. If the bounds become close, numerical physical geometry extraction can stop with a certificate instead of assuming graph cutoffs are physically exact. For example since (R_t−P)²≤R_t−P,
     ||R_t J − P J||²
        ≤ ||J*(R_t−P)J||
        ≤ ||X_(n,t)+E_(n,t)*E_(n,t)−G^(-1)|| .
Combine this with ||Z_(n,t)−R_tJ||≤||E_(n,t)|| for a bound on the actual preparation-vector projection error. It is useful even when G^(-1) is not the final K; if it fails to tighten, the test is inconclusive, not evidence of a contradiction. In particular no universal quantitative error from only a small uncalibrated local constraint residual is used.

On the finite source of J, K is strictly positive by the known F. R_tJ converges in operator norm to PJ as t→∞, because this is strong convergence on a finite rank domain. Its positive Gram (R_tJ)*R_tJ converges to K, remains strictly positive eventually, and the polar isometry
     U_t=R_tJ[(R_tJ)*R_tJ]^(-1/2)
converges in operator norm to the actual U=PJ K^(-1/2). The finite R_(n,t)J approximants give the same at fixed t for sufficiently large n; choose n after t rather than exchanging the limits without justification. The exact finite geometry algebra U O U* thus has a constructive local resolvent limit, respecting the actual point inner product. This is not a theorem about extracting a continuum zero-energy fiber or the whole uncountable kernel.

## Finite constraint tests versus closure

One subtle but important boundary is now explicit. The form row map B on D has closure b; the true M=b*b and forward map C=b*. Finite forward columns C|_(finite sources) certainly suffice to state all algebraic local weak tests. However we have NOT proved that finite source vectors form an operator core for C=b*, i.e. that the adjoint's closure agrees with the minimal local column operator. In general local finiteness of rows/columns alone does not settle this unbounded graph-domain question. Thus a putative normalizable vector satisfying all algebraic finite forward tests still needs membership in Dom(b), or a separate maximal/minimal-domain theorem, before concluding it is a Friedrichs point state. Every finite exact retuned point wave used in the project has that membership automatically, so the actual finite point constructions and their closures remain valid. The spectral column identities for Cχ also hold for every χ in Dom(C), and C's entire range is dense in (ker M)^⊥; only density of the finite-source subrange is left unasserted. The Friedrichs form-resolvent scheme above avoids this ambiguity without making a new completeness claim for finite weak solutions.

These results are functional analysis applied to the precise published graph-local matrix and the already verified finite physical channel. They supply an exact extraction scheme and finite residual bounds, not a claimed execution of a whole Master matrix inversion. No extra Lean leaf is padded here: the rectangular and safe-depth finite algebra has the existing QSDMasterSpectralColumns receipt; the resolvent variational and domain arguments are analytic.
