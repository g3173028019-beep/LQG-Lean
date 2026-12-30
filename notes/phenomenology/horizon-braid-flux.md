[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Local area-preserving pure braids see signed tetrahedral flux and macroscopic horizon rotation

Use the same real-gamma integrable SU(2)_k conformal blocks and marked-puncture model as [the Wilson readout](horizon-wilson-readout.md); the braid acting as physical boundary symmetry, and coherent comparison of two CS operations, are explicit model/instrument assumptions. The source context for this action on an isolated horizon is [Pithis & Ruiz, arXiv:1402.2274](https://arxiv.org/abs/1402.2274). We derive here the actual three-puncture interference, its area/charge counting weights, and the operational bulk-flux identification. No horizon dynamics or radiation has been assumed.

## Exact crossing action, not fusion counting alone

Three fundamental punctures have doubled charge 1 with multiplicity two, and possibly charge 3 with multiplicity one (absent at k=2). Equivalently the multiplicity-two block is the complete four-fundamental vacuum conformal block. Put K=k+2, θ=π/K, q=e^(iθ), d=q+q^-1=2cos θ, t=1/d. Basis vectors u,v are normalized neighboring cap-cup link patterns, with phases fixed so that their overlap is t: closing each concatenated diagram gives one loop of weight d for mixed pairings and two loops for matching pairings. In this nonorthogonal basis the Gram matrix is [[1,t],[t,1]], and the vacuum projectors onto pairs (12),(23) act by
```
 P(x,y)=(x+t y,0),       Q(x,y)=(0,t x+y).
```
On the local total-charge-3 subspace P=Q=0. Directly PQP=t²P, QPQ=t²Q, and C=[P,Q] on the doublet has C²=−t²(1−t²)I and C†G C=t²(1−t²)G (here matrix † is coordinate conjugate transpose and G the Gram). Thus iC is Hermitian in the physical metric with eigenvalues ±√(d²−1)/d²; on the whole triple −C²=t²(1−t²)Π_(charge 1).

Use the usual handed SU(2)_k half-exchange eigenvalues R_0=−q^-3/2, R_2=q^1/2 up to common framing. Relative eigenvalue r=−q^-2. The two actual exchange matrices, dropping only a common phase, are I+(r−1)P and I+(r−1)Q. For symbolic s, their braid-relation defect is s(1+s+t²s²)(P−Q), zero exactly when s=r−1=−d q^-1. Opposite handedness conjugates all phases banked for the readout.

To keep all labelled punctures and every individual area fixed, use m **full pure exchanges**, i.e. R_12^(2m), R_23^(2m). Compare doing these in the two opposite orders coherently. In a balanced ancillary path experiment, the dark port applies one half their difference; both orderings have identical total writhe/framing. The difference, up to the known common phase, is exactly (q^(-4m)−1)² C. Dark-port probability at sharp total charge 1 therefore is independent of the internal fusion state:
```
 p_dark(1)=4(d²−1)/d⁴ · sin⁴(2mθ),        p_dark(3)=0.                (1)
```
At level two already one full exchange produces exact unit dark probability (the two Ising monodromies anticommute). At physical k→∞ any fixed winding m is suppressed as 12m⁴π⁴/K⁴. In contrast taking the nearest integer m to K/4 gives p_dark(1)→3/4, still with every puncture identity and area unchanged. This requires order-k windings; it is not a claim about realizability in a bounded physical time. Plain half exchanges would leave order-one contrast with no large winding but may permute distinguishable bulk labels, which is why we use pure braids here.

The dark probability detects squared chirality only. To detect the sign, coherently compare each of the *two* unitary orderings against an unbraided reference with calibrated path phases. Subtract the resulting complex amplitudes. After division by the known nonzero complex factor the result is ⟨[P,Q]⟩. In the ordinary SU(2) limit on four spin-half legs, C12=(J1+J2)² and C23=(J2+J3)² have eigenvalues 0,2, so P=1−C12/2, Q=1−C23/2. The original angular momentum commutator gives
```
 [C12,C23]=−4i J1·(J2×J3),     i[P,Q]=J1·(J2×J3).
```
This is the signed oriented triple of actual bulk flux operators, with eigenvalues ±√3/4 on the doublet. If the four legs meet at a suitable noncoplanar bulk intertwiner, this is the ingredient of the squared-volume operator; it is not the exterior volume of the whole black hole and no embedding orientation multiplier is inferred from the boundary alone. In the ordinary four-valent tree basis normalized with the same first-channel phases, the finite-k iC is exactly [4√(d²−1)/(√3 d²)] times this ordinary oriented triple. The scalar ratio is 1+π²/(3K²)+O(K^-4); this is a specified tree-by-tree identification, not a claim the finite-k categorical and undeformed recoupling functors coincide.

## The macroscopic charge is detectable locally in the actual area shell

Let a given fixed consecutive triple indeed have colours (1,1,1). For its total charge z the exact fixed-width shell weight, before division by total M_k(A,c), is
```
 m_z Σ_y N_(zy)^c M_k(A−3A1,y),     m_1=2, m_3=1 (only if integrable).
```
Regroup the actual fusion tree, trace the identity on the local multiplicity, and remove the triple; the physical area removed is exactly 3A1, not A_z. The same expression at any deterministic triple follows by recoupling/permuting the outside factors inside the uniform shell trace. This also specifies the trace of (1) without forcing the whole horizon or the local four legs to have charge zero.

At a neutral large physical level K/√A→∞, the original relative small-endpoint shell formula gives m_z(z+1)e^(−3b A1); conditioned on colours 111 the two-dimensional charge-1 sector consequently has probability 1/2. At a stationary fixed or slow level the corresponding result is m_z d_z/d³, hence charge-1 probability 2/d², not an independent three-spin count even at k=2. For extensive positive marked charge c/A→v, with the original central-window conditions c−vA=O(√A), k−c→D finite or ∞ as in horizon-rotating-shell-prefactor.md, the all-colour tilt η solves B′(η)=v. The earlier full endpoint formula/horizon-physical-puncture-law.md, applied to the finite fusion of z against this marked charge, gives exactly the limiting unconditioned weight
```
 m_z exp(−3B(η)A1) χ_z(η),    χ_z(η)=sinh((z+1)η)/sinh η.
```
Indeed at finite D the channel ratio contains χ_D'(η)/χ_D(η), with D' in D⊗z, whose sum is χ_z(η); the upper-wall distance cancels, not dropped. At D=∞ this is the unrestricted magnetic character sum. The probability of three fundamentals tends to p1³, p1=2cosh(η)e^(−B(η)A1). Thus for m≈K/4 the actual local readout (conditioned only on 111, not its internal charge) is
```
  P(dark | three fundamentals) → 3/[8 cosh²η],
  P(three fundamentals AND dark) → 3 cosh(η) exp(−3B(η)A1).         (2)
```
At neutrality the former is 3/8 and the latter about .03421, in the standard area units A_a=u√[a(a+2)]. Finite winding has the exact factor in (1). In particular this local topological observable detects the *magnitude* of the macroscopic spin/area polarization, without changing a single area eigenvalue. It does not identify a classical angular-momentum direction or prove a Kerr interpretation of the marked charge.

**This is a one-specimen law of large numbers, not just many independent copies.** For any fixed disjoint set of local triples the corresponding recoupled trace involves successive products of their N_z. The leading fixed-charge shell weight factorizes because the character of the tensor product equals the product of the characters; for the finite-wall case the remaining D factors again telescope. In particular for two disjoint triples the joint probabilities of both the colour flag and the genuine order-interference outcomes factorize in the limit. Disjoint local pure operations commute and preserve the other triplet labels. For L(A)=⌊√(A/u)⌋ disjoint triples, the tilted exponential tail of single colour gives n≥3L with probability→1 (in the fixed-v, finite η regime); arbitrary deterministic triplet positions are exchangeable in the uniform source sum by permutation and unitary recoupling. The variance of each bounded empirical frequency is therefore ≤1/L+o(1) by the two-site limit. Their ratio converges in probability to (2), since p1>0. Thus in this specified model a single large microcanonical horizon consistently determines |η| via arcosh √(3/[8 p_dark|111]) with finite-sample clipping, and v=B′(η) by the existing pressure. No central-limit rate or measurement time was assumed.

**Verification boundary.** HorizonPureBraidFlux stock leaf proves the actual nonorthogonal two-cap TL projections, braid-relation defect, arbitrary-order difference and Gram chirality identity over a general commutative ring. The exact cyclotomic script checks genuine R matrices and all-label monodromy selectors at k=2,6,14 (no floating point). The q-category/source identification, angular-momentum commutator, shell limits, physical-instrument model and large-area statistics are analysis, not a kernel proof of the whole Chern–Simons Hilbert theory.
