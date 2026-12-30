[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Canonical literature closure map (CP18, 2026-12-30)

Purpose: finish the **existing** mathematical constructions, not require
new solutions of research problems merely to classify their formalization
as complete. The literature and checked finite certificates have different
trust boundaries. `LQG.Canonical.ReducedDustLiteratureInterface` is a typed
interface, not a Lean reconstruction of unbounded functional calculus or of
all the papers. The analytic predicates for self-adjointness and its Stone
generator must be instantiated by the indicated actual realization. No
new axioms, arbitrary `True` flags, or all-model equivalence are asserted.

## 1. Closed: physical positive reduced Hamiltonian on the full Gauss Hilbert space

**Giesel--Thiemann, AQG IV:** [arXiv:0711.0119](https://arxiv.org/pdf/0711.0119),
§2.3, §3.3.1 pp. 17--19, Eq. (3.6), and §3.3.2 pp. 20--25,
Eqs. (3.16)--(3.22), (3.27)--(3.29). The relational Brown--Kuchař
phase space retains the gravitational Ashtekar--Barbero canonical pairs
as dust-labelled observables, with only SU(2) Gauss reduction remaining.
For embedded graphs the physical Hilbert space is the direct sum of
Gauss-invariant graph sectors; the original minimum-loop words and graph
projections give the positive operator in (3.20)--(3.21). Its nonnegative
Friedrichs realization is identified already on p. 3. The AQG variant
(3.29) uses a fixed algebraic graph, without embedded graph projectors;
its infinite graph sector and domain must be interpreted in the appropriate
ITP representation, not as a finite torus.

**Han--Li--Liu:** [arXiv:2005.00883v3](https://arxiv.org/html/2005.00883v3#S2.SS2),
§2.1 Eqs. (9)--(11), §2.2 Eqs. (31)--(38). In the chosen physical
finite cubic graph quantization, define the original signed primitive
M_- and h_v=(M_-^*M_-)^(1/4), with the positive physical sum. This is
the paper's self-adjoint positive-root realization, neither the signed
primitive's essential self-adjointness nor a claim that every alternative
ordering gives that same operator. The graph is fixed; all its spin
labels and invariant intertwiners are allowed. The unitary group for the
represented sum acts on the entire graph Hilbert space, even where H
itself is unbounded. The classical symbol (37) uses an absolute
radicand and therefore extends beyond the original strict dust branch.

Direct project realization: `canonical-dust-physical-root-approximation.md`
uses the true all-spin bounded-shift words, closed minimal signed
primitive T_v and T_v^*T_v. The actual energy form
sum q(u)=sum_v ||(T_v^*T_v)^(1/8)u||² has dense domain (contains the
finite-spin gauge core) and is closed (finite sum of complete form norms).
Use the first representation theorem to obtain the full nonnegative
self-adjoint H. This proof does not require pairwise commutation or a
common maximal product domain for all unbounded words. The same note
proves the genuine rectangular all-output spin projection followed by
monotone resolvent regularization and the ordered strong unitary limit,
without incorrectly treating the square projected signed word as the
original operator. Existing certificate
`CubicDustPhysicalRootApproximation` checks its finite positive
approximations. The new interface `ReducedPositiveRoot` binds the actual
operator domain, operator, nonnegative pairing, self-adjointness predicate,
and Stone group together. `observableTransport` and `wholeHilbertPairing`
check exact relational conjugation and the preservation of the physical
pairing.

**Important source distinction.** Eq. (3.6) and footnote 12 of AQG IV
explicitly separate the above whole-space absolute-root construction
from strict classical Brown spectral restriction. The latter would need
compatible positive spectral subspaces for every local Hamiltonian
density square; strong commutation of their spectral resolutions is the
source's sufficient condition. The actual HLL model in Eq. (37)
chooses the extended absolute radicand. Do not impose C=D=0 on its
whole physical Hilbert space: these are physical material energy/momentum
charges, not residual constraints of dust-reduced GR. A pure gravity
vacuum construction is another problem. The canonical review by
[Thiemann--Giesel, arXiv:2303.18172](https://arxiv.org/html/2303.18172#S2),
§2.C, confirms the established reduced formulation and existence of a
positive self-adjoint (Friedrichs) extension while distinguishing it from
the problem of quantizing and solving unreduced constraints. Their
§3.14 also separates finite-resolution discretization effects from a
continuum anomaly. Neither source requires that the signed primitive
have a unique self-adjoint extension for the stated positive theory.

## 2. Closed: ordered regular semiclassical Einstein--dust continuum equations

**Han--Liu, [arXiv:2005.00988v1](https://arxiv.org/pdf/2005.00988)**,
§3, §6 pp. 17--24 Eqs. (6.1)--(6.8), (6.17)--(6.22), (6.32)--(6.37).
The scale μ first labels an ordinary cubic lattice, and the
semiclassical parameter tends to zero before spatial refinement. For
smooth nondegenerate A,E one has h(e) represented by an angle μA and
p(e) by a flux proportional to μ²E (6.2)--(6.3), with the true finite
C_v,C_{a,v} proportional to μ³ times continuum densities plus
O(μ⁴) (6.17)--(6.18). Gauss closure matches its continuum constraint
(6.21). On a fixed regular sign neighborhood whose boundary is not
approached at the mesh scale (6.22), the actual lattice Hamilton equations
have the continuum functional derivatives of reduced Einstein--dust
Hamiltonian, with O(μ) discrepancies. In the Brown branch require
C<0 and C²−sum C_a²/4>0 for positive ordinary dust; in the Gaussian
branch require C<0 and C_a=0 for the usual comparison, with the common
time reversal used in this positive-H convention. See (6.34)--(6.37).
The lattice error control is at the regular smooth solution and
on a finite time interval remaining in the branch, not at the zero-root
boundary. Footnote 6 explicitly warns about error accumulation at infinite
time. §8 says that quantum lattice-continuum limit remains unclear;
therefore no reversal or simultaneous limit, no fixed-Planck continuum
claim, no exact nonflat continuum quantum dynamics is imported.

`OrderedEOMInterface` binds the actual classical row after the first
limit to its continuum counterpart via a local rational cofinal mesh
scale and certified O(μ) bound. Each choice of rows and test neighborhood
has its own constant/radius; do not take a uniform growing-family
bound by enlarging Row without proof. `orderedResidual` consumes the
certified positive-mesh, sign-stable interval and returns that estimate.
Previous `canonical-dust-true-graph-to-continuum-clock-shear.md`,
`canonical-dust-microlocal-original-flow.md`, and genuine nonflat
Brown/Gaussian dynamics notes instantiate restricted examples, without
rederiving the general published continuum derivative identities.

## 3. Conditional published special-loop Dirac branches (not HLL)

**Zhang--Ma, [arXiv:2212.00203v1](https://arxiv.org/html/2212.00203v1);
final PLB 847 (2023) 138297, [open published PDF](https://scoap3-prod-backend.s3.cern.ch/media/files/82183/10.1016/j.physletb.2023.138297.pdf)**,
pp. 3--5, Eqs. (29)--(37) and (38)--(41). Single nonrotational dust
clock, not Gaussian four reference fields. The authors first construct
the graph-changing scalar Hamiltonian, with symmetric operator on the
vertex/dust habitat based on nonplanar vertices of valence >3. Dust
momentum is defined on the dual of the dust cylindrical domain.
The constraint P_T+h=0, conjugation by the exponential of h with the
local dust times, initial gravitational datum and residual spatial
diffeomorphism averaging give the stated physical solution/observable
scheme. The second scheme in the final publication uses special-loop
C_I and a square root. Neither paper supplies a general all-spin ESA
or strong-commutation theorem for the local h's. The exact integrated
shift, physical pairing and relational conjugation can be inherited
conditional on the exponential actually supplying the indicated joint
action on the chosen domain; the outer diffeomorphism quotient and its
inner product are still those of that publication, not HLL's fixed
graph physical space.

`PhysicalUnitaryGroup`, `ShiftSolution`, `specialLoopSolution`,
`specialLoopUnique`, `specialLoopPairing` are this explicit integrable
branch interface: once the actual (single or appropriately commuting
multi-time) group is realized, the initial datum determines the
solution uniquely and its inner product is preserved. In the multi-time
case one needs the proper strong compatibility; an algebraic commutator
zero on an unspecified domain does not suffice. The scalar constraint
is solved jointly with its relational time, not by forcing the
Hamiltonian itself to have a zero eigenvalue. Existing
`canonical-dust-multitime-local-dirac-interface.md` implements an exact
bounded compatibility criterion for original HLL local clocks separately.

## 4. Other established canonical interfaces and precise limits

* **Zhang--Lewandowski--Ma [arXiv:1805.08644v5](https://arxiv.org/pdf/1805.08644)**,
  Thm. 4.1, Lemma 4.0.1 Eq. (55), pp. 12--13, prove essential
  self-adjointness of the scalar-field-deparametrized graph-changing
  square of the physical Hamiltonian on an invariant single two-valent
  nondegenerate vertex sector. Appendix C, Thm. C.1 (p. 19), is the
  reusable Nelson commutator criterion for a positive self-adjoint
  comparison N≥1 with its invariant dense core and the norm/form
  bounds. The paper leaves general valence and the zero eigenstates
  unresolved (p. 16). The bivalent physical sector is a completed
  literature item, already used in our exact all-history signed Jacobi
  pencil and spectral results; no inference of HLL whole-word ESA.
* **Varadarajan [arXiv:2205.10779v2](https://arxiv.org/html/2205.10779v2)**,
  §2.1 Eq. (2.4), §2.4 and (2.34), §4.72, §5.71--(5.72), §6,
  §7.6 Eqs. (7.98)--(7.99): actual nontrivial off-shell closure of
  Euclidean SU(2) density-4/3 constraints on the specified algebraic
  dual habitat, using the RS volume assumption and fixed electric-shift
  graph deformations. Finite semianalytic spatial diffeomorphisms and
  dual action covariance are established there. Physical states are
  dual distributions annihilated for every allowed regulator metric;
  the theorem is not completeness of their physical Hilbert space.
  §9.1 leaves regulator-independent structure and §9.3 leaves
  propagating habitat improvement and Lorentzian Wick rotation open.
  The earlier positive-complexifier article
  [arXiv:1808.00673](https://arxiv.org/pdf/1808.00673) proves a classical
  almost-everywhere Wick transform; the quantum correspondence is
  conditional on the actual operator/domain. Our original Euclidean
  flat evaluation and selected bracket probes use the specified
  habitat, not a Lorentzian HLL equivalence.
* **Thiemann [arXiv:2207.08302](https://arxiv.org/html/2207.08302)**,
  Thms. 3.1--3.3, §§4--6. Exact exponentiated U(1)^3 constraints on the
  E-polarization basis rely on linear connection dependence and the
  indicated regular nondegenerate test functions. Thm. 3.3 asserts
  weak discontinuity rather than Stone generator existence. §5
  Eqs. (5.4)--(5.5) explain the general groupoid averaging obstruction;
  (5.6)--(5.16) obtain a physical Hilbert correspondence upon admissible
  Abelianization. §6 treats R³ and gauge E^a_α=δ^a_α (α=1,2), with
  E^z_3≠0 allowed. This is valuable exact toy-model mathematics, not
  real non-Abelian Lorentzian graph closure.
* **Guedes et al. [arXiv:2412.20272](https://arxiv.org/abs/2412.20272),
  [2412.20257](https://arxiv.org/abs/2412.20257)** give explicit original
  graph-changing Euclidean 3/4-valent matrix actions, numerical
  implementation and particular eigenvectors. Earlier project work
  directly uses their recoupling/volume formulas as well as Lorentzian
  3-valent formulas [1306.0861](https://arxiv.org/abs/1306.0861).
  The papers are not general ESA or a classification of the full
  HLL/Brown joint physical kernel.
* **Recent follow-ups checked:** Assanioussi--Zeiß
  [2608.31152](https://arxiv.org/html/2608.31152) supplies a coarse
  graph Hamiltonian/RG construction, not a theorem of exact continuum
  dynamics. Ferrero--Han--Liu [2612.15116](https://arxiv.org/html/2612.15116)
  treats effective homogeneous cosmology. Giesel--Liu
  [2512.24960](https://arxiv.org/abs/2512.24960) gives an effective
  covariant action framework with structural assumptions and spherical
  vacuum uniqueness; not a full SU(2) operator-domain or exact
  unrestricted lattice solution theorem. Searches for recent general
  full-graph self-adjointness, strict spectral branch, Lorentzian
  anomaly-free closure and quantum continuum dynamics did not identify
  a directly applicable published theorem as of this review.

## 5. What is no longer a blocker, and what remains open

For reproduction/formalization of existing LQG dynamics, close the
chosen whole-Gauss-space reduced positive Hamiltonian, its proper
unitary evolution and observable pairing, the established regular
ordered Einstein--dust equations, the published two-valent ESA sector,
the special-loop Dirac branch at its stated conditional interface,
and the Euclidean dual / Abelian exponentiated closures at their actual
scopes. There is no need to expand local variants to fill volume.

Separate research problems still not closed by these sources:
1. General original Lorentzian unreduced constraint algebra/rigging,
   normalizable finite-volume noncollapsed pure-gravity joint physical
   kernel and full positive physical inner product. Our selected actual
   QSD weak+Master atom and distinct GT ordering zero family do not
   identify the whole space or transfer to HLL.
2. Strict original Brown spectral branch and signed/weighted singular
   products in general all-spin HLL, simultaneous local-density spectral
   compatibility/physical multi-time action, and uniqueness of signed
   extensions. None is required for the specified positive whole-Hilbert
   reduced theory, though they matter to stricter equivalence claims.
3. Genuine uniform nonperturbative quantum graph refinement and arbitrary
   nonflat full nonlinear Lorentzian continuum dynamics, including
   finite-geometry no-dust vacuum evolution through zero-root boundaries.
   Ordered regular Einstein--dust EOM recovery has already been obtained
   in the literature and is a different goal.

Thus classify the established scoped theorem interfaces as completed;
retain the remaining structural research gaps explicitly, not as
unmet prerequisites for reproducing all published LQG work.
