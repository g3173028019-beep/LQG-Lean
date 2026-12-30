[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All eight measurable coarse momentum cells: residues, tradeoff and Bloch degree

This completes the scope of graph-superposition-common-vertex-weyl-spectrum.md using the same actual Zhang–Liu–Han [propagator, Eqs. (151)–(158)](https://arxiv.org/html/2212.00933). Do not interpret it as a statement about arbitrary LQG fermions. The distinction between the authors' unfolded fixed-momentum plot and the Fourier transform on their specified common vertices is essential.

## Exact finite torus measurements

Let $Q_c=\pi c/a$, $c\in\{0,1\}^3$, as classes of the **base** reciprocal torus, $a$ its spacing. On the periodic finite torus these are available characters when $N_1$ is even. For each $c$ use the same small nonzero displacement $q=(p,0,0)$, $p=2\pi/(N_1 a)<\pi/(4a)$, and the same smooth positive-energy cut from the companion note. At external momentum $Q_c+q$, the successful node $b$ must obey $m b=c$ modulo two coordinatewise. Indeed writing $k=r+\pi b/a_m$ as before, the coarse Fourier selection gives $r_i=q_i+\pi(c_i-mb_i)/a+2\pi\ell_i/a$. Every surviving low-energy lift has $r=q$; the same sine inequality excludes everything else without taking any limit.

Thus odd $m$ sends each of its eight fine nodes to a different coarse cell with its original spatial spin sign, and even $m$ sends all eight to cell zero. Let $o=\sum_{m\,\mathrm{odd}}|w_m|^2$, $e=1-o$. In units $\hbar/V$ the positive filtered residue is:
* in the central acoustic cell, $(o+4e)P+4e(I-P)$, with trace $o+8e$ and helicity difference $o$;
* in **each of the other seven** fixed coarse Nyquist cells, $oP_c$, where $P_c=(I-(-1)^{c_1}\sigma_1)/2$ in the axial experiment.

In particular the seven other acoustic-energy responses do not just live in an inaccessible sum over frequencies: they can be read **separately by seven choices of smearing of the paper's common-vertex propagator**, using gauge-transported scalar trace. Their weights are each equal to the acoustic helicity difference. For uniform weights and even $L$, every one has residue $1/2$, independent of the number of graphs. Total weight over the eight coarse cells is $8$ for every normalized distribution. No choice of mixture weights makes all seven positive residues small while keeping the original acoustic helicity difference: removing the satellites by $o\to0$ removes that difference too. This is an exact selected finite-volume measurement; it is stronger than simply detecting large integrated contact weight at one site.

## What the poles mean topologically—and which limit is needed

A finite periodic graph has discrete momenta and does **not** support an arbitrarily small momentum sphere on its own. For the next paragraph only, take continuous Bloch momentum (equivalently, take the increasing physical torus size limit at fixed $a$ and fixed finite list of graph sectors), then zoom to a node. Let $\nu$ denote imaginary frequency. Up to an overall constant and a common sign convention, the leading pole of the folded $2\times2$ Green function at $Q_c+q$ is
$$
G(i\nu,Q_c+q)\sim
\frac{iA_c\nu I+B_c\sum_i(-1)^{c_i}q_i\sigma_i}{\nu^2+|q|^2},
$$
where $A_0=o+8e$, $B_0=o$, and $A_c=B_c=o$ for $c\ne0$. Near each contributing node $a_m^{-1}\sin(a_m(q_i+\pi b_i/a_m))=(-1)^{b_i}q_i+O(|q|^3)$; all other aliases in that graph are nonsingular there. At fixed finite number of graphs the remainder is bounded, whereas the smallest singular value on the radius-$r$ sphere grows at least $\mathrm{const}/r$ for $o>0$. After multiplication by a fixed phase and radial scalar the Pauli numerator is a positive-rescaled unit quaternion. Its polar part maps the small frequency/momentum three-sphere to $SU(2)$ up to homotopy. Relative to the central node its degree is $(-1)^{|c|}$: signs $(+,-,-,+,-,+,+,-)$, net zero. This is a free two-point Green-function winding, not an interacting gauge anomaly calculation.

If $o=0$, for any coarse momentum the full fine alias set of each even graph is closed under the three independent half-period shifts; summing the vector numerator cancels it **exactly**, not just near its central pole. The remaining matrix is scalar proportional to $i\nu$. At $\nu=0$ and a regular spatial momentum it vanishes, so there is no isolated invertible chiral Weyl map on a surrounding sphere. The winding argument is not used at $o=0$. If an infinite sequence of refinements is considered, the finite filtered residues above remain exact for each $L$ and have their explicit limits; no unrenormalized fixed-frequency, infinite-cutoff Green function or uniform small-sphere remainder is asserted.

This preserves the finite-graph pointwise mechanism in the authors' choice of **unfolded** Fourier amplitudes; it rules out the stronger single-Weyl-pole interpretation for this physically fixed set of insertions. Graph-resolving composite detectors may do better, as shown in eight-vertex-gauge-transported-weyl-detector.md.

Verification split: ALFoldedWeylNodes.lean checks the refinement parity map, eight individual trace and helicity residues on both types of graph, conserved spectral budget and unrecoverable chiral contrast, quaternion determinant, orientations and zero total. The propagator identification, infrared cut, Bloch limits and Green-function winding argument are analytic.