[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A real cylindrical fermion lift vs Weyl time evolution

This tests a mainline requirement that a graph average alone does not impose: how a Gauss-covariant matter **state** embeds when its actual graph is subdivided, and whether its time evolution is consistent under that embedding. The kinematical result uses finite Ashtekar–Lewandowski (AL) graph Hilbert spaces ([Ashtekar–Lewandowski](https://arxiv.org/abs/gr-qc/9411046)). The dynamical test is the selected flat, graph-preserving centered Weyl Hamiltonian with the sine symbol in [Zhang–Liu–Han, Eqs. (151)–(155)](https://arxiv.org/html/2212.00933). It is not an analysis of their separately proposed graph-changing constraint or of gravitating fermion backreaction.

## Kinematics including actual non-Abelian holonomies

Dyadically subdivide a periodic cubic graph of spacing $a$ to $h=a/2$. The coarse projection $p(g)$ composes the two fine holonomies along each old oriented link. Product Haar on the fine graph pushes to product Haar on the coarse graph: old links have disjoint fine segments and their Haar products are Haar. Extra fine links are integrated over normalized Haar. Use the coarse one-particle charged spinor fiber $\ell^2(V_a;\mathbb C^2)$ over each connection, and likewise on the fine graph. The projective point lift $J_{\rm pt}$ puts the spinor at the same old site, zero elsewhere.

A different lift uses each of the eight fine sites $v+hc$, $c\in\{0,1\}^3$, of the disjoint oriented cell attached to old $v$. Choose a fixed existing-edge path $p_c$ from $v$ to that site (or compose paths according to a fixed hierarchy):
$$(J\Phi)(g;v+hc)=8^{-1/2} U_g(p_c)\,\Phi(p(g);v).$$
This is a genuine isometry of connection-and-spinor AL Hilbert spaces, not an operator with a norm asserted only in the trivial connection. The eight copies in disjoint sites preserve the one-particle norm for each fine $g$ by $SU(2)$ unitarity, then Haar pushforward preserves the state norm. Gauge morphisms at each new site act on precisely its transported spinor, intermediate gauge rotations cancel, and the remaining rotation at the source is the old gauge action. It carries Gauss states to Gauss states and intertwines the ungraded coarse holonomy multiplication algebra. Exterior powers of the fiber isometry lift antisymmetric multi-fermion channels and the corresponding CAR inclusions. Iterating selected one-step maps is consistent on the chosen hierarchical family; it is not automatically independent of all path choices/refinement orders or an intertwiner of every old and fine electric-flux operator. The factor is $1/\sqrt8$ for counting-measure one-particle states; the corresponding unit-amplitude low-momentum detector symbol uses $1/8$ after Fourier normalization.

## An exact obstruction, independent of a choice of local interpolation

First specialize to the flat triad and trivial holonomies for the published two-band Weyl symbol. Coarse translations restrict the fine Bloch fiber over momentum $q$ to the eight characters $q+\pi b/h$ modulo $2\pi/h$, $b_i=0,1$. They all have the same positive energy magnitude $E_h(q)=|\sin(hq)|/h$ and opposite signs/Pauli directions; in particular the square of the Hamiltonian is $E_h^2I$ on the entire fiber. The coarse square is $E_a^2I$.

Take $q=(p,0,0)$ with $0<ap<\pi/2$. Since $E_a=E_h\cos(hp)$, the magnitudes differ strictly. Consequently **no translation-equivariant isometric one-particle embedding, however nonlocal or spin-mixing, can exactly intertwine both centered time evolutions** on that mode. An intertwiner would preserve Hamiltonian squares, forcing $(E_h^2-E_a^2)J(q)=0$. This proves a dynamical failure even in flat space; it does not prevent a different perfect-action Hamiltonian or approximate cylindrical consistency.

For the literal point lift the failure persists at fixed physical times in the low-momentum continuum sequence. Its eight fine amplitudes all have modulus $1/\sqrt8$; summing the sign-flipped Pauli numerators gives exactly
$$J_{\rm pt}^*e^{-itH_h}J_{\rm pt}\big|_q=\cos(tE_h(q))I.$$
This is a contraction-valued cosine family, not the Weyl time group: the gap from composition is $\sin(sE_h)\sin(tE_h)I$. For fixed nonzero $q$ it tends to $\cos(t|q|)I$, **not** to unitary $e^{-it\sigma\cdot q}$. At $t=\pi/(2|q|)$ the entire old-site amplitude tends to zero. The full fine state and its probability are not lost; the probability is on the newly introduced sites.

## A positive continuum intertwinement

For the transported-cell lift evaluated on the same flat background the weights at the eight momenta are $\prod_i \cos^2(hq_i/2)$ or $\sin^2(hq_i/2)$ according to the sign cell. Summation gives the all-time exact compression
$$ J^*e^{-itH_h}J\big|_q=\cos(tE_h)I-i\sin(tE_h)\sum_i\hat s_i\cos(hq_i)\sigma_i,\qquad s_i=\sin(hq_i).$$
Here the sign convention is $H=+\sigma\cdot s/h$; reversing it changes both unitaries' signs, not any conclusion. The compressed answer tends to the continuum Weyl evolution uniformly on bounded time intervals and compact physical momentum bands (define the zero-mode propagator by continuity).

More strongly, on $|q|\le K$ the total satellite weight is $\le h^2 K^2/4$. The principal fine band differs from the coarse two-by-two Hamiltonian by operator norm $O(a^2 K^3)$ from the ordinary sine estimate. Since each propagator is unitary, norm on the satellite subspace contributes at most twice the square root of its weight. Therefore
$$\sup_{|t|\le T}\|(e^{-itH_h}J-J e^{-itH_a})\Phi\|
\ \le C(aK+T a^2 K^3)\|\Phi\|$$
for this band. Density yields strong approximate consistency for properly sampled continuum wave packets, and bounded semigroup times; it does not assert exact cylindrical dynamics, Lorentz covariance of arbitrary finite data, or a strong Fock-sea intertwiner. For general AL configurations the kinematical lift remains an exact isometry; the free dispersion proof is not a propagator result for Haar-random geometry.

Verification split: ALFermionCylindricalTime.lean checks the positive exact squared-dispersion difference, annihilation of any hypothetical intertwined component, signed compression and axial time-contraction identities. Full projective Haar/Gauss lift, Fourier fiber decomposition, strong convergence and physical scope are analytic.