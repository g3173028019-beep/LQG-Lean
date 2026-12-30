[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact disconnected original scheme-B internal geometry at discontinuous real rational characters, with full Fock self-adjointness and finite-volume confinement

Use the true scheme-B positive rational semilattice (ε=2) and fixed actual λθ=ℓ, with the exact anti-diagonal angular Fourier decomposition and fixed real sign character χ:Q_{>0}→{+1,−1}. This is a class of genuinely discontinuous characters, distinct from the previous smooth logarithmic characters (unless trivial). If at least one odd prime has χ(p)=−1, the actual θ-preserving σδ gravity plus full Fock matter operator has exact disconnected finite volume components. This yields a full internal self-adjointness and spectral/dynamical result without B/D commutator bounds, a finite-background approximation or a chosen cutoff. The full θ-changing constraint is still not covered, and the real-character class is not assumed positive Haar measure.

## 1. Exact original links and their arithmetic barriers

At fixed ℓ, m=v/2 is odd in the true positive orientation physical parity. Temporarily include the adjacent even parity for one-step directionals Θσ, Θδ. As in the previous exact fibre note their upper coefficients are proportional to aθ√[m(m+1)]χ(r_m)/i and aθ√[m(m+1)]/i, where r_m=(m+1)/m. Put
```
T=Θσ+Θδ, D=Θσ−Θδ,
B=R T² R/(16πγ²), G_int=−g T²+g D²,
g=1/(32πG_Nγ²).
```
The genuine upper distance-two coefficient of T² on odd m contains
```
(1+χ(r_m))(1+χ(r_(m+1))),
```
while that of D² contains (χ(r_m)−1)(χ(r_(m+1))−1), times the corresponding nonzero source geometric factor. In the complete internal operator C_int=G_int+A H0+B Hint, no longer shifts are present and the R factors preserve exact zeros. The two displayed products both vanish exactly when the adjacent signs differ. On real multiplicative characters χ(r_m)=χ(m+1)χ(m) and χ(r_(m+1))=χ(m+2)χ(m+1); hence the barrier is precisely
```
χ(m)≠χ(m+2).
```
It is an actual link absence in the original full operator on this θ fibre, including the full Fock interaction, not a vanishing of an approximate coefficient. Conversely if χ(m)=χ(m+2) the two intermediate signs agree: when they are both −, the genuine g D² offdiagonal scalar is nonzero; when both +, the original offdiagonal contribution is the nonzero T² coefficient times a scalar shift plus the genuine nontrivial Hint, not identically zero as an operator on the full Fock space. Thus these are exactly the barriers of the complete internal operator (individual state matrix elements can of course vanish). Graph connected components on the odd volume semilattice are precisely maximal intervals of constant χ(m) on successive odd integers.

Assume there exists an odd prime p with χ(p)=−1. For any odd m, the integer pm is also odd and χ(pm)=−χ(m). Therefore starting from m, at least one barrier lies among the successive odd-volume edges between m and pm. In particular for a component with least odd volume m_0 its greatest odd volume m_1 obeys the explicit arithmetic bound
```
m_1 < p m_0,
  |component| ≤ ((p−1)m_0)/2.
```
Indeed pm_0 itself has opposite sign and is excluded from the component. Every component is finite, and there are infinitely many of them. Their sizes need not have a uniform absolute bound; the displayed multiplicative bound is enough for exact dynamics. There is no loss of the original infinite volume labels: this is an orthogonal direct sum of actual finite geometry blocks, not a truncation choice.

For clarity if such an odd prime does not exist, χ is trivial on all odd integers, so these barriers are absent. This includes the trivial character and the exceptional real character determined by χ(2)=−1 on even prime exponent and +1 on odd primes. The latter is not claimed solved by this fragmentation argument. General nonreal Haar characters are also not covered.

## 2. Complete original internal self-adjointness on every component and on the whole fibre

On any actual finite component J the source matrices B_J and G_J are finite Hermitian matrices, B_J≥0 (the original full positive B restriction; the exact barriers disconnect its action). They need not commute. The complete all-mode operator is
```
C_J=A 1⊗H0 + B_J⊗Hint + G_J⊗1,
A=2πP_* ℓ²>0.
```
Diagonalize the finite positive B_J; each genuine Fock operator A H0+β Hint is the proven stable exact two-mode squeezed self-adjoint operator on D(H0) with original finite-occupation core. Their graph norms are equivalent uniformly over the finitely many β values. Thus the finite-matrix matter operator is self-adjoint with actual finite occupation tensor core. Adding the bounded original gravity G_J is an ordinary bounded self-adjoint perturbation, giving a unique closed self-adjoint C_J on this graph. Importantly no product of incompatible Fock graph domains is used; the noncommuting geometry is handled by the direct sum and bounded gravity.

Each C_J has compact resolvent. For β fixed, the exact squeezed oscillator spectrum consists of its finite ground energy plus finite occupation sums with frequencies Ω_m=A√(m²+2β/A)≥A m. At bounded energy only finitely many total mode labels and occupation numbers can occur, with finite multiplicities (even after projecting to the balanced momentum sector). Thus the stable exact Fock resolvent is compact. Finite sum over geometry eigenvalues preserves compactness; a bounded self-adjoint G_J perturbation preserves compact resolvent by the resolvent identity. Hence every internal component has a complete orthonormal discrete eigenbasis, even when its true squeezed vacuum differs from the free Fock vacuum.

The original entire exact internal operator on this character fibre is the orthogonal direct sum of all C_J. Its self-adjoint direct integral (here countable direct sum) has the algebraic sum of the component graph cores as a graph core: truncate graph vectors to finitely many components, then approximate inside each of those finite components by true finite Fock occupations. This core is contained in and indeed agrees in graph closure with the original finite-volume×finite-occupation source core. Therefore the full original θ-preserving gravity+all-mode matter block is essentially self-adjoint for every real sign character with an odd negative prime. It has a complete orthonormal eigenbasis (union of component eigenbases), hence pure point spectral measures for every vector on that exact fibre. Its closed spectral set may have accumulation points or even continuous parts of the set not supporting continuous spectral **measures**; no discrete-isolated spectrum for the whole infinite direct sum is inferred.

## 3. Genuine exact internal volume confinement and its scope

The exact projections to the arithmetic components commute strongly with the self-adjoint internal C_int. Thus a state supported on one component, with arbitrary full balanced Fock vector even with infinite occupation, remains supported there under every finite or infinite internal operator-time unitary exp(−iτ C_int). A state initially supported at one physical volume m cannot pass through an arithmetic barrier by changing its Fock occupation. The multiplicative bound found above gives m(t)<p m_0≤p m on its connected component; the same holds at negative τ. A finite set of initial supported volumes only reaches the finite union of their actual components. This is true dynamical confinement in the internal block, not an assertion about a projected truncation's artificial boundary. It identifies a distinct exact discrete geometry phenomenon absent in the smooth logarithmic fibre or its continuum approximation.

At fixed ℓ,χ, the pure point spectral character also means an ordinary continuous spectral channel of this internal block cannot be assigned to a fixed vector simply by invoking the regular continuum preparation results from logarithmic characters. In particular an atom at exactly zero would make the normalized sharp zero window diverge for a probe overlapping it, while if zero is not an atom the limit for arbitrary weights is not determined merely by the possibility of accumulating discrete energies. We make no stronger assertion about the full source's raw physical zero measure here.

All these facts concern the original θ-preserving σδ+matter block at a fixed actual θ-triad and exact rational character. The full scheme-B Θθ cross terms genuinely change λθ and need not preserve the components. And real sign characters, though exact characters of the original discrete angular group, are not asserted to form a nonzero-Haar-measure direct-integral subspace of the full physical problem. The full scheme-B self-adjoint extension selection, full θ transfer and actual bare zero rigging remain unresolved. Lean checks the exact two-step sign factors and multiplicative arithmetic of barriers; the original block-domain proof, compact-resolvent and dynamical statements are analytical.
