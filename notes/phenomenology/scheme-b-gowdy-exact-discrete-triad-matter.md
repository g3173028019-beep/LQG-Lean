[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original scheme-B finite-label log-θ-triad fibres: exact noncompact self-adjoint full matter block

The preceding genuine scheme-B full-source continuum preparation produced a positive coupled log-θ-triad clock. At finite discrete labels there remains the coupled θ-direction transfer and extension selection. This completes an important **exact finite-label internal geometry/all-mode Fock domain** without assuming the continuum limit: the two σ/δ directions preserve the actual λθ label exactly in (2.5)–(2.8), so the original entire matter part at a λθ slice has a self-adjoint closure across all noncompact geometry and Fock modes, not merely finite-background matrices. The actual spectrum is unbounded below globally even though every resolved fibre is a stable all-mode oscillator. Use the same original arXiv:1006.2369v2 operator, ε=2 rational sector and positive octant.

## 1. Genuine exact θ-triad direct decomposition

At original m=v/2 odd fix actual positive rational λθ=ℓ. Then λδ=m/(ℓ λσ), so on this slice the original geometry labels are the independent odd integer m and positive rational g=λσ (all allowed by the source orbit), not an artificial projection window. Temporarily include both m parity sets for one-step directional actions. Since a σ-direction ± shift changes m and g by the same ratio r_±(m)=(m±1)/m, and a δ shift changes m and λδ by that ratio, both preserve ℓ exactly. The anti-diagonal scaling g↦qg, λδ↦λδ/q also leaves m,ℓ and both directional actions invariant. Fourier in rational g with counting measure is the complete Haar character decomposition of this original symmetry, not a continuous approximation.

At each character χ, after the same directional phase convention as prior source packets, Θσ and Θδ have the nearest-neighbor coefficients proportional to
```
aθ sqrt(m(m+1)) χ(r_m)/i,   aθ sqrt(m(m+1))/i,
r_m=(m+1)/m, aθ=2πγℓ_Pl²,
```
with conjugate lower-edge entries for the symmetric operators. Thus T=Θσ+Θδ has upper coefficient aθ sqrt(m(m+1))(1+χ(r_m))/i. The dot-minus operator has χ(r_m)−1 similarly. Coefficients vanish at the original left edge m=0. They grow at most linearly regardless of χ; zeros on particular links merely split finite or infinite scalar Jacobi components. The original full θ-direction operator does not preserve ℓ, and is not included in the block proved below.

The free coefficient A=2π|pθ|=A_*ℓ² is exactly constant on the ℓ slice. The inverse triad R from (4.3) equals
```
R_m=(1/(sqrt(P_*)ℓ)) ζ(v),
ζ(v)=v(sqrt(v+1)−sqrt(v−1))²
    =2v/(v+sqrt(v²−1)),  v=2m≥2.
```
It has fixed positive upper and lower bounds at any ℓ>0, with ζ(v)=1+O(v^-2). Hence R and R^-1 are bounded multiplication operators on every full m fibre; no growth in angular labels remains after the actual third triad is fixed. The exact interaction geometry factor is B=R T² R/(16πγ²), acting on the original odd parity; this is the source operator with intermediate parity included in T².

## 2. Positive exact noncompact B closure and its original finite-volume graph core

The symmetric T finite-support tridiagonal operator is essentially self-adjoint by the linear growth analytic-vector estimate (alternatively Carleman applied to each component not split by a zero edge). To give the precise square graph core for B rather than assuming a formal square, set L=T R on its natural closed domain R^-1 D(T), with bounded invertible R. Its adjoint is R T, since R is bounded invertible and T self-adjoint. The standard graded self-adjoint block
```
D = [[0,L*],[L,0]]
```
has domain D(L)⊕D(L*) and on finite-support pairs has nearest-neighbor coefficients O(m+1). This finite-support domain is an analytic core: for a vector supported in m≤m0, each application grows support by at most one and its norm by at most C(m0+k+1); hence ||D^k f||≤C_f C^k (m0+k)!/m0!, yielding convergence of Σ ||D^k f|| t^k/k! for sufficiently small t. Nelson analytic vector theorem gives essential self-adjointness there, agreeing with the actual closed block D. The same reasoning implies the finite-support vectors have spectral exponential moments for D (sum analytic norms controls e^(a|D|) by spectral calculus).

In fact this domain is a graph core of D². For any finite-support f, the scalar spectral measure μ_f of D has such exponential moments. In L²((1+x²)² μ_f), polynomials are dense by the Fourier-Laplace uniqueness argument used previously (an orthogonal signed measure has exponential moment of smaller radius, then all zero moments imply zero). Approximate (1+x²)^-1 by polynomials p_n in this weighted norm. Then (1+D²)p_n(D)f→f in the Hilbert space, and p_n(D)f is finite support because the source has finite shifts. Thus the range of (1+D²) on finite support is dense, proving graph density in D². Project its first component and then the reducing odd m parity of L*L to deduce the finite-support original odd-volume graph core of
```
B=(16πγ²)^(-1) L*L≥0.
```
This is the unique self-adjoint closure of the exact original R T² R action on finite odd volume support, at every ℓ and χ. It uses neither a finite geometry compression nor a replacement by a square of the compressed Θ sum.

## 3. Complete noncompact geometry×Fock matter block

On the exact ℓ,χ slice the original matter part is
```
M = A H0 + B Hint
```
where geometry and Fock operators act on separate factors. B has just been proved self-adjoint and nonnegative on the entire infinite volume space, and A is a scalar positive constant. Diagonalize B by its full spectral theorem (no assumption about spectral type or multiplicity). In its fibre β≥0, the exact stable full Fock operator A H0+β Hint is self-adjoint on D(H0), with original finite-occupation core, by the proven two-mode squeeze construction. Its dependence on β is measurable (indeed coefficients locally continuous in graph norm). Therefore the full unbounded direct integral M is self-adjoint. This is not generally bounded below uniformly in β.

Its finite original volume-tensor-finite-occupation domain is a graph core. Truncate β to finite compact intervals in the spectral representation, controlling both vector and M graphs by the monotone spectral cutoffs. Uniform Fock graph equivalence holds there for A>0 and beta bounded. Thus the products of compact-B-spectral geometry vectors with Fock graph-domain vectors form a core by direct-integral simple function approximation. Finite occupations approximate in the Fock graph norm. For each resulting simple tensor f⊗ν, approximate its geometry vector in the B graph by original finite volume support (§2); the graph error for M is bounded by A||Δf||||H0ν||+||B Δf||||Hintν||. Hence the actual finite-volume×finite-occupation action (with full infinite creation tail in the target) is essentially self-adjoint for M. This closes the full noncompact matter part at each actual discrete θ label, without commuting finite-background matrices or redefining the Hilbert product.

## 4. Sharp spectral stability distinction in every exact χ fibre

Every χ has arbitrarily high interaction geometry spectrum. To see this use exact multiplicative identity r_m=r_(2m) r_(2m+1), m≥1. If all three |1+χ(r_m)|, |1+χ(r_(2m))|, |1+χ(r_(2m+1))| were <1/2, then writing a=χ(r_(2m)), b=χ(r_(2m+1)), |a b−1|≤|a+1|+|b+1|<1, while |a b+1|<1/2 forces 2=|1−(−1)|<3/2, impossible. Thus infinitely many m-edge coefficients of T have magnitude at least aθ√(m(m+1))/2. Each such edge has one endpoint odd; the corresponding B positive diagonal value is (16πγ²)^-1 ||T R δ_odd||²≥c_ℓ m². Hence B is unbounded on every χ fibre, including characters with arbitrarily many exact zero links.

Although for finite β every A H0+β Hint has a stable squeezed ground state, its exact ground energy at β/A→∞ was established in gowdy-interaction-exact-spectrum.md:
```
E0(β)=−(β/2)log(β/A)+β[(1+log2)/2−γ_E]+o(β).
```
Consequently inf σ(M)=−∞ on every fixed ℓ,χ slice: choose geometry spectral packets on bounded intervals of β going to infinity (nonzero spectral projection), and the measurable field of normalized exact squeezed ground states on those intervals. Their true expectation tends to −∞ uniformly over the interval if β sufficiently large, by the stated asymptotic. This gives a constructive original noncompact geometry/Fock state, not a claim that a normalized Gaussian is unstable for fixed β. The full M can have a spectrum unbounded on both sides; positive-temperature uniform bound is not asserted.

There is also a genuine full-on-slice interaction dominated spectral/dynamical preparation: choose b_j→∞ in σ(B) and normalized geometry spectral u_j supported |β/b_j−1|<1/j, which is possible by the definition of spectral support. The actual operator M/b_j is exactly the direct integral (A/b_j)H0+(β/b_j)Hint on those packets. For each fixed finite-occupation Fock core vector its action converges uniformly in β on these intervals to the original self-adjoint Hint. Using the uniform nonreal resolvent bound and dense Hint core range gives the actual prepared strong resolvent comparison on every Fock vector, followed by true spectral/finite-time unitary comparison. In particular u_j⊗Ω's rescaled constraint-ingredient spectral law tends to the exact centered Gumbel distribution of the original Hint (previously derived). The actual full-on-slice unitary approaches its interaction-only limit on these prepared states. As shown in the preceding exact interaction packet, this limit is unitary but has infinite ordinary free-energy expectation for every nonzero interaction time, whereas each finite β stable fibre preserves D(H0). Thus the full noncompact discrete matter part contains a precise nonuniform high-geometry limit, not present in a finite rigid-background model.

## 5. Remaining original discrete gravity/clock problem

The exact on-triad matter block M and B are now well-defined unique closures and preserve all original symmetries. The σδ gravitational cross term also preserves ℓ but involves the difference Θσ−Θδ; no relative bound by B is asserted since its link can remain nonzero where the sum link vanishes. Moreover the full θ cross terms change the actual rational ℓ in volume-dependent ratios. Thus this does not supply a global positive ℓ-time transfer or a unique full discrete extension/rigging; the completed coupled logarithmic continuum channel remains the controlled physical dynamical construction, not a substitute for those exact finite-label gaps.

Lean boundary: SchemeBGowdyExactDiscreteTriadMatter.lean checks the actual third-triad invariance of source shifts, rational ratio multiplicative identity, inverse-triad rationalization, sum/difference Gram algebra and elementary character balance. Full direct-integral Fourier geometry, analytic vector square core, all-mode operator domain and spectral dynamics are analytical proofs.
