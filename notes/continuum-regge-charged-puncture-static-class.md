[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Which charged Brill–Lindquist data are genuinely static? Full harmonic-pair test with no preassigned interior clocks

The previous common-charge-ratio calculation fixed a particular lapse.
Here neither proportionality of the bare charges nor interior end
normalizations are assumed. For distinct punctures X_i, r_i=|X−X_i|,
put U=1+Σ a_i/r_i, V=1+Σ b_i/r_i with a_i,b_i≥0, a_i+b_i>0,
g=(UV)²δ, conserved electric reference density L=U∇V−V∇U.
Normalize a putative static lapse to 1 at the common infinity and
require usual regularity/bounded lapse at asymptotic ends. Within
THIS explicit family the only full smooth static solutions are:
no poles (flat), one nonextremal pole (RN, including neutral
Schwarzschild), or all poles extremal with the same sign (MP, one
or many). Mixed charge ratios or opposite extremal signs cannot be
repaired by retuning interior clocks. The general electrostatic black
hole uniqueness theorem is already known, with substantially broader
geometric hypotheses; compare [Chruściel–Tod](https://arxiv.org/abs/gr-qc/0512043).
The point here is a direct initial-data and actual finite-response
criterion, not a new classification of all electrovac spacetimes.

## The two actual electrostatic lapse candidates

Set Y=UV, z=log(V/U). The physical spatial electric covector is
E_flat=L/Y=dz and Δ_g z=0: on the flat coordinates Δz=
−∇log(UV)·∇z by harmonicity of U,V. With B_magnetic=0 the static
Maxwell equation is d(N E_flat)=0, so wherever dz≠0, N=N(z)
locally. The maximal static lapse trace is Δ_g N=N|E|²_g, hence
N''(z)=N(z). Therefore N=c e^z+d e^(−z) for a pair of constants.
On a connected region with analytic harmonic-pole background, the
elliptic lapse is analytic; equality on any one open patch extends
this representation throughout, including zeros of dz. At common
infinity c+d=1. E≡0 is handled separately below.

Both basis responses are genuine derivatives of finite constrained
solutions, not simply a continuum ansatz. Apply a constant determinant-
one real matrix to the column (U,V). The transformed Wronskian
U∇V−V∇U is IDENTICAL pointwise, hence EVERY true face electric
flux is IDENTICAL at each cutoff. For any c,d use the exponential
of the traceless [[0,2c],[2d,0]] generator on this column. At τ=0
 ∂_τ(UV)=2(cV²+dU²),   ∂_τ y=yN.
On each fixed puncture-excluding domain these harmonic functions
remain positive for small real τ and have the same analytic complex
control as in the static-lapse proof. Varying solely their boundary
samples for the actual Regge–Maxwell problem yields exactly its
finite adjoint response with W¹,∞ convergence of N_h, without
imposing extra conditions directly on interior metric vertices.
Thus to test full staticity of any nonzero electrostatic solution
there are only these two independent finite response directions.

## The true spatial tensor separates into single-pole and cross-pole characters

Write Q_ij(H)=H H_ij−3H_i H_j+δ_ij |∇H|² for a harmonic H. For the
above candidate, the full missing lapse-multiplied spatial tensor of
the previous note becomes exactly
 B_ij=−2/(UV) [c Q_ij(V)+d Q_ij(U)].
For example, for NY=U², expanding the conformal Christoffels as in
the preceding note gives the Hessian coefficient −2U U_ij, the
directional gradient quadratic +6U_i U_j and isotropic quadratic
−2δ_ij|∇U|², all BEFORE dividing by Y; all V-gradient cross terms
cancel against the electrical stress. The other basis interchanges
U,V. All variables are measured in the same initial-data chart.
Finite smoothed true Regge Gram, field and lapse measurements at
h=o(ρ²) identify this limiting tensor as previously proved.

Let s_i=1/r_i, so Q(s_i)=0 identically, whereas Q(1+s_i)=Hess s_i.
The tensor equation expands into a sum of singleton terms
 (c b_i+d a_i) Hess s_i
and distinct pair terms with coefficients
 c b_i b_j+d a_i a_j
times Q(s_i+s_j)−Q(s_i)−Q(s_j). A singleton tensor is nonzero.
The pair tensor is not identically zero either: at the midpoint of
JUST that pair, ∇(s_i+s_j)=0 while its trace-free Hessian is nonzero.
No such terms can cancel across different index subsets as functions
on an open set. To see this rigorously, complexify X into a small
regular polydisk. Each distinct polynomial ρ_i=Σ_k(X_k−X_ik)²
defines an irreducible rank-three quadric cone, not an associate of
any other center's cone. A smooth point of one cone therefore exists
off every other cone. Continuing from the starting disk to a small
meridian of that point in the complement, once around and back,
changes the sign of s_i=ρ_i^(−1/2) ALONE (the other square roots
are holomorphic near that meridian; the return path reverses their
initial continuation). The complement is path connected; a generic
line/polygon with small detours suffices. All derivatives of s_i
acquire the same sign. A real-open analytic identity extends along
all these loops, yielding the identity with arbitrary independent
signs on the centers. Uniform finite sign averaging against one
sign or a pair isolates that one singleton or pair. This concerns
the specified elementary Coulomb functions, not independence of
unrelated harmonic expansions. Thus all their scalar coefficients
must vanish separately.

If any b_i>0, a_i=0, the singleton forces c=0; all other singletons
then force every a_j=0 since d=1. This is exactly a same-sign
extremal family, with N=U/V=1/V. Conversely such MP data do solve
the full equations; similarly all b_i=0. With every a_i,b_i>0,
c and d are both nonzero and the singleton equations enforce a common
r=a_i/b_i=−c/d>0. For two or more distinct occupied centers the pair
equations add c+d r²=0, whereas c+d r=0 and c+d=1. This is impossible
for positive r (subtract, then r=1 contradicts normalization).
Thus a genuinely electric nonextremal static solution here has just
one pole. If a≠b, c=a/(a−b),d=−b/(a−b), giving precisely
 N=(1−ab/r₁²)/[(1+a/r₁)(1+b/r₁)].
No assumption about what another end should read was used.

Finally E≡0 gives U=V=ψ (constant ratio is fixed at infinity).
For ANY regular static lapse in this vacuum sector h=ψN is harmonic;
bounded N at each puncture end implies h=O(1/r_i) there, and
h tends to 1 at infinity. The Euclidean harmonic isolated-pole
expansion and Liouville then give h=1+Σ t_i s_i with t_i of either
sign, not assigned in advance. Direct conformal substitution yields
 −ψ² B_ij=ψ h_ij+hψ_ij−3(ψ_i h_j+ψ_j h_i)+2δ_ij∇ψ·∇h,
the polarization Q(ψ+h)−Q(ψ)−Q(h). The same characters now give
a_i+t_i=0 for each singleton and a_i t_j+a_j t_i=0 for each pair.
Two distinct positive a_i,a_j violate the second condition once the
first is imposed. The single neutral pole gives h=1−a/r, the
Schwarzschild static lapse. This proof is for the explicit asymptotically
flat harmonic-pair data. Conic monodromy, elliptic uniqueness and
geometric identification are analytic; stock e3842107 checks actual
determinant-preserving Gauss flux, independent tensor reduction,
sign-character extraction and nonextremal pair incompatibility.
