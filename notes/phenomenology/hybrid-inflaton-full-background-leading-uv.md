[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Hybrid longitudinal inflaton: actual unbounded background leading pair operator and all-mode UV renormalization without geometry or scalar compression

Source arXiv:1307.5222v2 (43)–(46),(51)–(52), same exact original positive FLRW semilattice and homogeneous scalar Schrödinger Hilbert space. The preceding finite-compressed proof gave the full noncommuting renormalized matter+background operator at each finite compression. Here remove the background compression **for the normalized leading divergent UV block itself**, including its actual unbounded homogeneous coefficient, rather than making a uniform small-squeeze assumption on all backgrounds. The original subleading coefficients that do not commute with this operator and the unbounded densitization back to the original Hilbert operator remain open; the leading block is independently closed.

## 1. Actual normalized leading operator is exactly an unbounded self-adjoint homogeneous Jacobi/Schrödinger operator

Write B for the source inverse-volume eigenoperator, strictly positive on the positive nonzero semilattice v=ε+4n. The original leading free and pair coefficients are M=16πG_N B^-2/3 and A=4πG_N B^-1/3 F_infty^+ B^-1/3. The normalized densitization by M^-1/2=(16πG_N)^-1/2 B^(1/3) gives on the original homogeneous smooth finite-volume test core exactly
```
M^-1/2 A M^-1/2 = a = F_infty^+/4,
a= m_scalar² V^(2/3)/4
  − (1/8) B^(2/3)[γ^-2 Ω0²
                         +4πG_N(3 πφ²+m_scalar² V² φ²)] B^(2/3).
```
Both source outer inverse-volume factors cancel literally; no commutation of F_infty with B is presumed. This operator is not a c-number and is unbounded in the actual homogeneous scalar momentum and volume.

The original Ω0 is the step-two volume operator with off-diagonal growth O(v); its square has ±4 volume hops of magnitude O(v²), and V is proportional to v. The source inverse-volume B=(regularized positive inverse V) satisfies B(v)=O(v^-1) at large v directly from its displayed eigenformula, with all finite v factors finite nonzero. Thus the off-diagonal volume coefficients of B^(2/3) Ω0² B^(2/3) grow at most O(v^(2/3)), multiplying identity on the scalar Hilbert space. The actual onsite scalar part of a at each volume is
```
-c_v πφ² - d_v φ² + e_v
```
with c_v>0, d_v≥0 and real e_v (initial volume offset finite). For massive scalar d_v>0 and this is the negative harmonic oscillator plus a constant, self-adjoint on its usual oscillator graph domain with Schwartz core; in massless case it is a scalar momentum square with same core property. The original finite volume×Schwartz core yields a symmetric block Jacobi with these true self-adjoint onsite blocks and bounded off-diagonal scalar multiples of identity growing at most C(1+n)^(2/3). For a deficiency vector ψ, testing each volume block gives ψ_n in the onsite domain. Summing imaginary parts from 0 through N cancels all internal real shift contributions, with the only boundary term bounded by C(1+N)^(2/3)||ψ_N||||ψ_(N+1)||. If ψ were nonzero, the left cumulative squared norm would be uniformly positive for large N, forcing harmonic-type sum ∑(1+N)^(-2/3) of adjacent squared norms to diverge. Thus the symmetric operator has no deficiencies and **a is essentially self-adjoint on the explicit original uncompressed background core**. The same argument applies to either positive scalar mass or zero mass; no homogeneous Hamiltonian constraint or matter-time reduction has yet been imposed.

This proof uses the actual inverse-volume regularization and Ω0² growth, no spectral assumption about a's sign. For example high scalar-momentum test functions on any one volume have arbitrarily negative expectation, while a priori its positive spectrum can also be unbounded due to m_scalar² V^(2/3). The construction below requires no global bound or sign.

## 2. Exact counterterm and variable spectral high-mode treatment

The normalized leading part of the source (the original M H0 and A/w pair term, normalized as above) plus its determined logarithmic subtraction is
```
D_R= 1⊗H0 + a⊗Σ_(w≤R) (X_m^+/w_m)
                  + a²⊗1 Σ_(w≤R) 1/w_m³,
H0=Σ_all w_m N_m,
w_m=2π|n|, original real T³ modes.
```
The free spectators above R are retained. This subtracts precisely the normalized actual full-background coefficient a², not the square of a compressed matrix. On the original homogeneous core the corresponding unnormalized quadratic form is A M^-1 A; since a is now self-adjoint, a² is a well-defined nonnegative self-adjoint operator with canonical spectral domain. This is a specified renormalization, not part of the unmodified published operator.

Diagonalize this actual homogeneous a by its full spectral theorem; use spectral value ξ∈R and arbitrary multiplicity H_ξ. On each ξ the leading compressed-free oscillator coefficients are exact:
```
h_(ξ,m)=w_m N_m+(ξ/w_m) X_m^+.
```
For this particular finite ξ choose W(ξ) sufficiently large that w²>4|ξ| for w>W(ξ), for example choose W(ξ)=1+sqrt(4|ξ|) with harmless enlargement to an actual frequency threshold. The finitely many modes below W(ξ) are **not dropped**; some may be unstable, but each real finite quadratic oscillator is essentially self-adjoint on its polynomial finite occupation core. This follows from the linear occupation-growth analytic-vector bound (same finite-mode block argument), or direct one-oscillator quadratic unitary dynamics. Their finite tensor sum has the finite occupation core by analytic-vector density. Above W(ξ), use the precise source conditional squeeze parameter r_(ξ,m)=O_ξ(w^-2). The actual total high tail Σ sinh²r is finite for every ξ, and the corrected normal-order constant
```
(√(w²−4ξ²/w²)−w)/2 + ξ²/w³
    = −4ξ⁴/[w⁵(√(w²−4ξ²/w²)+w)²]
```
is absolutely summable for each ξ. All lower finite counterterm contributions are ordinary scalar shifts. Importantly, there is no one fixed global threshold W valid for all ξ, and no uniform perturbative estimate in ξ is used.

For each ξ, implement the exact high squeeze S_ξ (tensor identity on its finitely many lower modes). Its product converges in Fock unitary norm on vectors by summability; measurable dependence on ξ follows by finite cutoff construction, piecewise threshold choices and strong limits. The limit h_ξ^ren is the finite low quadratic operator plus diagonal high weighted free number with conserved scalar shift, conjugated by S_ξ. Their tensor-factor spectra commute strongly, and the self-adjoint sum is defined via the product spectral calculus; finite low occupation×finite high occupation in the squeezed frame is a graph core by localization in both self-adjoint factors and individual graph cores (on graph tensors approximation of each factor suffices). This also works with unstable low oscillators; boundedness below is not claimed.

At fixed finite ξ, actual h_(ξ,R)^ren converges strong resolvent to h_ξ^ren: squeeze the stable high modes up to R only, include free high spectators, and use the common finite graph core above. Frequencies on finite occupied modes stabilize, corrected scalar shifts converge and the finite low term stabilizes exactly. Strong controlled squeezes and adjoints give the actual original Fock representation convergence. This is the same rigorous mechanism as the finite-background packet, with no boundedness needed across different ξ.

## 3. Full homogeneous geometry×Fock self-adjointness and UV cutoff removal

D_R is now the direct integral over the spectral representation of the full actual self-adjoint a, with fibres 1_(H_ξ)⊗h_(ξ,R)^ren. Each is self-adjoint (finite perturbative modes plus free spectators), measurable; hence D_R is self-adjoint by direct integral. Its proposed renormalized limit D has fibres 1⊗h_ξ^ren and is self-adjoint as well. For each f in the full actual background×Fock Hilbert space,
```
||(D_R−z)^(-1)f−(D−z)^(-1)f||²
 = ∫ dμ(ξ) ||[(h_(ξ,R)^ren−z)^(-1)−(h_ξ^ren−z)^(-1)] f(ξ)||² →0.
```
The pointwise convergence is the preceding result; domination is the uniform universal self-adjoint resolvent estimate 4|Im z|^-2||f(ξ)||². Thus the complete all-mode leading normalized operator's ultraviolet removal is proved on the original full noncompact quantum background. This does not require the squeeze to preserve the free-energy domain (in three spatial dimensions it generally does not), nor a bounded uniform squeeze across unbounded background spectra. The conditional field S_ξ is simply a unitary in the direct integral, and defines the proper dressed graph domain fibrewise. The exact finite-time lapse-parameter unitary groups converge strongly uniformly on bounded intervals by self-adjoint strong resolvent convergence. The same conclusion holds on the original balanced torus-translation-invariant Fock subspace as equal sine/cos squeezing respects it.

There is a useful graph-core exhaustion: restrict ξ to compact intervals, where one may use a common high threshold and the uniform tail graph bounds from the previous finite compression proof; combine finite low/high occupation vectors in the corresponding controlled squeezed frames with compact a-spectral background functions. Their union is a graph core of D by spectral localization in ξ, graph-core density in each fibre and simple measurable functions. In particular the full limit is not specified merely by dropping unbounded background sectors: compact spectral localization is a graph-dense approximation to them using the actual a spectral theorem.

## 4. What remains noncommuting, precisely in the genuine normalized source

The leading number correction in the normalized longitudinal source illustrates the next gap:
```
D_number = F_infty^-/2
         = 2a −4πG_N B^(4/3) πφ².
```
Indeed F_infty^-−F_infty^+=−8πG_N B^(4/3)πφ² by the exact (5∓2) coefficient in (52a). Its normalized lower-frequency operators, together with the w^-2 imaginary pair and w^-3 corrections, contain real unbounded homogeneous operators not all functions of a. For finite compressed backgrounds the preceding construction controls them by bounded matrix blocks without commuting them. On genuinely unbounded background their dressed domain through ξ-sensitive controlled squeeze must still be established; no bound in the graph of a is claimed where homogeneous positive and negative parts can cancel.

The original unnormalized counterterm A M^-1 A is a genuine form, and the normalization identifies its square a²; however M^1/2 is unbounded at large original volume, so returning by unbounded congruence is not covered by the bounded finite-matrix congruence argument. This packet gives the self-adjoint full-background **leading normalized UV part**, not a full unnormalized physical constraint or unique raw group averaging at zero. Both the noncommuting subleading domains and the original global physical/densitization relation remain exact open tasks. No adjustment of scalar dynamics to force closure was made.

Lean boundary: HybridInflatonFullBackgroundLeadingUV.lean checks the actual free normalization and source coefficient cancellation, full-background volume growth algebra, exact per-spectral-value renormalization and original F^-−F^+ difference algebra. Full uncompressed Jacobi/self-adjointness, conditional direct integral and cutoff convergence are analytic proofs.
