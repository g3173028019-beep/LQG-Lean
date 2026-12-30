[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The complete flat 4D original-edge graviton has two tensor modes at every wave-vector direction

This removes the axial restriction in continuum-regge-two-polarizations.md.
On the Lorentzian flat regular Freudenthal lattice, reconstruct the
Schlaefli Hessian with **all four independent translation characters**.
Eliminate the four true length auxiliaries and retain the independently
identified longest-body null. The resulting physical metric symbol is
exactly linearized Einstein/Fierz--Pauli with momentum components
2 sin(q_mu/2), including its gauge equations, for every point of the
Brillouin zone. The two tensor polarisations do not split on oblique
rays. The strict all-direction CFL condition is c=Delta t/Delta x
<1/sqrt(3), not the previously sufficient axial c<1. This is a flat
vacuum statement about the original 4D edge Hessian, not a general
curved/Euclidean-to-Lorentz quantum continuation or full nonlinear
spin-foam spectrum. The standard small-momentum lattice graviton is
known; see [Hamber and Williams' original lattice analysis](https://aeneas.ps.uci.edu/ttmodes_prd.pdf).

## 1. The ten nontrivial edge equations on the diagonal gauge slice

Use the same 24 true staircase simplices, units Delta x=1, u=c^-2,
g_0=-u and g_1=g_2=g_3=1 as the **inverse** background metric.
Write z_a=exp(iq_a), d_a=z_a-1, dbar_a=z_a^-1-1. The reconstructed
15-row symbol kills four exact vertex translations and has an
identically zero longest-body row/column. Both are checked before
taking a gauge slice, coefficient by coefficient with all four z
independent. On the slice where the four single-axis edge squares
vanish, the remaining 10 edges are six pair diagonals (ab) and four
triple diagonals (abc). The 4 by 4 triple block, with triples
txy,txz,tyz,xyz, is exactly diag(2u,2u,2u,-2) in the common 6V
normalization. They are real field equations, not assumed gauge
constraints or an arbitrary interpolation. Their unique solution is
 e_abc=[(1+z_a)e_bc+(1+z_b)e_ac+(1+z_c)e_ab]/2.
Having actually solved them, the six-pair Schur matrix is exactly
 S_ab,ab=−(g_a g_b/2) sum_{c notin{a,b}} g_c d_c dbar_c,
 S_ab,ac=(g_a g_b g_c/2) d_b dbar_c (all distinct),
 S_ab,ef=0 for disjoint pairs.
The cleared Schlaefli numerator has the same proven degree bound as
for the axial problem. Thirteen exact rational values of u certify
its affine dependence now *before* specializing any of the four
Fourier characters. The independent verifier checks all 60 original
gauge rows, the four invertible auxiliaries, the longest body zero,
and every entry of the 6-by-6 Schur formula.

## 2. A nonsingular field change extends the result to the full gauge problem

Earlier axial gauge minors with X!=1 would not justify a theorem for
a coordinate plane, general inclination, or Nyquist wave-vector. Here
is a regular full metric identification, including where some phases
are one or minus one. On the unit circle choose local half phases,
p_a=2 sin(q_a/2) real. For arbitrary original one-axis edges e_a and
pair edges e_ab set
 h_aa=z_a^-1 e_a,
 2h_ab=exp[-i(q_a+q_b)/2][e_ab-z_b e_a-z_a e_b].
This is invertible for *every* unit character, even at Nyquist; there
is no division by cos(q_a/2) or by a momentum component. Gauge-transformed
original variables have delta e_a=2 xi_a(z_a-1),
delta e_ab=2(xi_a+xi_b)(z_a z_b-1). The transformed metric changes by
  i[p_a eta_b+p_b eta_a], eta_a=exp(-iq_a/2) xi_a.
This is precisely the Fourier linearized diffeomorphism, not a proposed
continuum gauge added to the action. On the diagonal-zero slice the
Schur matrix above is simply real after these half phases, and its
quadratic form equals
 F(h)=−L(h*_ab h^ab−|tr h|²)
       +2 g^{ab} (p^c h_ca)^* (p^d h_db)
       −2 Re[(tr h)^* p^a p^b h_ab],  L=sum g_a p_a².
Indeed here 2h_ab is the dephased pair edge, h_aa=0. Its diagonal
bilinear entries remove precisely p_a² and p_b² from L, its mixed
entries have one index in common, and disjoint pair entries vanish.
The full displayed F is gauge invariant by substitution
delta h=i(p eta+eta p), including the trace terms. The true Schur
operator is likewise gauge invariant because the original translations
are null and the triple stationary completion is unique. Where all
d_a are nonzero those four translations reach the zero-diagonal slice,
so the two quadratic forms agree for *all* h. By continuity the same
is then true for all unit phases, including momentum coordinate
planes and zone faces. The exact triple solution quoted earlier is
on the chosen gauge slice; off it, lift uniquely by the true block
equations or the corresponding vertex translation. The body null is
outside this metric redefinition and remains an additional quirk of
the exactly flat *quadratic* regulator.

For L!=0 trace-reverse and impose the algebraic de Donder gauge:
its divergence changes by iL eta, and its vacuum equation then
forces the trace-reversed metric zero. For nonzero null p, p_0!=0:
use four gauge transformations to set h_0mu=0. The trace-reversed
Einstein symbol (or its 0i and ij rows) requires zero transverse
trace and no longitudinal spatial component. For example rotate
the *algebraic* spatial effective p into the 3-axis; the off-diagonal
13,23 and 00/33 equations remove h_13,h_23,h_11+h_22, with the
remaining spatial 11 equation setting h_33=0. Two transverse tensor
components and no other propagating metric remain. This reasoning
rotates the identified symbol, not the underlying lattice. A TT
unit basis can be chosen from any two Euclidean unit vectors e,f
normal to p_spatial: e⊗e−f⊗f and e⊗f+f⊗e have equal norm two,
hence equal kinetic/symplectic weight. A twist or singularity
through p=0 is not being assigned a polarization. Homogeneous flat
moduli and the separate body-flat direction are not extra helicities.

## 3. True oblique signal, stability threshold, and the free quantum sector

For all three independent spatial lattice coordinates k_j the real
propagating eigenfrequency obeys
 sin²(omega Delta t/2)=c² sum_{j=1}^3 sin²(k_j Delta x/2).
Since each term can equal one, c<1/sqrt(3) supplies the uniform
whole-band stable oscillatory branch; c>1/sqrt(3) has an open
high-band region with modulus-off-unit temporal roots, even though
each individual axis can still be stable when c<1. At equality the
triple Nyquist edge meets a double root and the strict uniform energy
margin is lost. In the strict stable regime the group speed also
never exceeds the physical continuum light speed:
 |v_group|²= [B−sum s_j^4]/[B(1−c² B)], B=sum s_j²,
 s_j=sin(k_j Delta x/2).
Cauchy gives sum s_j^4 >= B²/3 >= c²B. This is a group-velocity
statement, not strict compact temporal support of every sampled
Fourier envelope. At fixed physical k the on-shell frequency tends
to |k|; in general the effective polarization direction is
(sin(q_x/2),sin(q_y/2),sin(q_z/2)), not exactly k.

On a fixed compact flat torus omit k=0 and match the two genuine
positive oscillators of this quadratic physical symbol, not the null
body variable. There is no Bogoliubov pair creation for the
time-independent metric. In a compatible transverse polarization basis
at each k_n approaching its fixed continuum basis, fixed physical
modes propagate as exp(-i omega_n t_n) -> exp(-i |k|t) at actual
grid times t_n->t. Uniform unitarity plus density of finite Fourier
data gives strong one-particle convergence for all momenta and then
strong convergence of the two-helicity free Fock implementers on
finite-particle tensors and their norm closure (identity extension on
temporarily absent modes). No operator-norm ultraviolet assertion is
being made. This is quantization of the original flat quadratic
tensor sector with matched vacua, not an interacting LQG amplitude.

Files: continuum-regge-oblique-polarizations.py (true 4-phase geometric
reconstruction and exact coefficient certificate), continuum-regge-
oblique-lean.py, and stock Lean ReggeObliquePolarizations compiled
source df32721b48c861449b1f74d34e5869e335efce4ff3f55305533840eb8740d945.
The Lean kernel proves the complete ten raw auxiliary+propagating
rows equal the independently specified tensor formula for arbitrary
recorded rational Laurent coordinates satisfying four inverse pairs.
The frequency geometry, full gauge extension, and Fock density argument
are analytic, not claimed end-to-end kernel quantum-gravity results.
