[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original longitudinal hybrid quantum volume-initial-data construction: precise all-mode distributional dynamics at second perturbative order

Source arXiv:1307.5222v2 Sec. IV.B, particularly (63),(64), and its actual massive homogeneous densitized Hamiltonian (43)–(46), longitudinal perturbation source (51),(52). This follows the source's stated perturbative volume-initial-data construction, where the second-order wavefunction solves an inhomogeneous homogeneous-constraint recurrence with the actual perturbation operator acting on the zeroth-order state. It does **not** replace this weak perturbative problem with the separately constructed full signed UV-renormalized Hilbert graph. The latter contains its own specified subtraction and controlled dressing; we do not insert these into the original paper's second-order volume recurrence without choosing a new theory. Here place the actual full all-mode original weak solution in a precise negative Fock-energy Hilbert scale, retaining the genuine scalar quantum geometry. This gives a constructive topology and physical initial-data realization rather than requiring every later bare volume wavefunction to be an ordinary Fock vector.

## 1. Actual perturbative recursion with the genuine source coefficients

Use the original positive v=4n semilattice, n≥1. The earlier homogeneous analysis proves, with ħ=1,
```
a=12πG,     t_n=(n+1/2)√[n(n+1)],    t_0=0,
V_n=4L n,   L=2πγG√Δ,
B_n^(row)=2n²−(π_φ²+m²V_n² φ²)/a,
(C_0 Ψ)_n=8πG a [t_n Ψ_(n+1)+t_(n-1) Ψ_(n-1)−B_n^(row) Ψ_n].
```
Here B_n^(row) is the scalar differential polynomial of the recurrence; denote the separate true original inverse-volume eigenvalue by b_n>0 to avoid confusion. All original scalar graph factors and geometry shifts are retained. On a fixed original initial Schrödinger scalar Schwartz vector f, define T₁=1,T₀=0 and T_(n+1)=(B_n^(row) T_n−t_(n-1)T_(n-1))/t_n. Then Ψ_n^(0)=T_n f⊗ν is the exact original zeroth-order solution for any finite Fock occupation ν (and extend by finite linearity). The original perturbative volume method takes Ψ^(2) with
```
C₀ Ψ^(2) = − C₂ Ψ^(0),
C₂=Σ_{m≠0} C_{2,m}.
```
We use the representative ket-valued form of the source dual equation on finite row tests, with the stated symmetric ordering; the same weak recurrence is obtained from its bras by adjunction/conjugation. No interpretation of Ψ^(0) as a square-summable global volume vector is needed: each row on a given n is a finite sum of scalar differential operators on known fixed slices.

For a genuine frequency cutoff |n_mode|≤R denote the original unmodified source sum C₂,R, including all its displayed number, real and imaginary pair terms. On initial second-order data h⊗μ finite scalar Schwartz × finite Fock (we may choose it zero) set Ψ_(0,R)^(2)=0, Ψ_(1,R)^(2)=h⊗μ and solve the exact recurrence
```
t_n Ψ_(n+1,R)^(2)
 = B_n^(row) Ψ_(n,R)^(2)−t_(n-1) Ψ_(n-1,R)^(2)
    − (C₂,R Ψ^(0))_n/(8πG a).
```
Each true t_n>0. C₂,R has actual finite volume shifts: the Ω₀² and Λ₀ terms shift by ±4 in v and the squared auxiliary factor by at most ±8; all finite rows satisfy the original lower-volume decoupling. The necessary finitely many zeroth-order slices at n and adjacent volumes are already defined by the true homogeneous transfer. Therefore each finite cutoff solution is unique at every finite n, with smooth scalar Schwartz × finite Fock data. This is a forward solution with prescribed original minimal-volume initial data, not a perturbative expansion of a separately chosen spectral self-adjoint extension.

## 2. Actual full high-mode source decomposition

The earlier exact source transcription and UV proof give the true three background coefficient operators
```
A₀=b^(−1/3) F_∞^+ b^(−1/3),
A₁=4πG b^(−1/3) G_op b^(−1/3),
A₂=b^(−1/3) C_op b^(−1/3),
F_∞^+ = m²V^(2/3)
 − (1/2)b^(2/3)[γ^-2 Ω₀²+4πG(3π_φ²+m²V²φ²)]b^(2/3).
```
Both A₁,A₂ use the true source order, in particular G_op=−b{L_src,π_φ}b and C_op=4πG b^(4/3)L_src² b^(4/3), L_src=(2/γ)Λ₀π_φ+m²V²φ. They have fixed finite volume band and finite-degree scalar differential factors. These definitions are mode independent; the source's original w dependence is explicit.

Choose ν to be one original normalized occupation basis vector with support in finitely many low real modes (arbitrary finite support, not necessarily neutral pair by pair; one may choose total torus momentum zero). Freeze a finite reference frequency W containing those occupied modes and the support of the prescribed finite initial correction. For any mode m with w_m>W, N_m ν=0 and X_m^±ν=√2 |ν;2_m⟩, where |ν;2_m⟩ is the normalized true two-quantum excitation in the previously empty mode m. Thus from the **entire** source (51) on Ψ^(0) the high-mode output on each actual slice n is
```
4πG√2 Σ_(W<w_m≤2πR) [u_(0,n)/w_m+i u_(1,n)/w_m²−u_(2,n)/w_m³] ⊗ |ν;2_m⟩,
u_(i,n)=(A_i T f)_n .
```
Here T f is the true full volume sequence and each u is a genuine scalar Schwartz function, because A_i has finite shifts and polynomial scalar operators. The remaining low-mode source acts in a fixed finite Fock occupation span and becomes independent of R at large R. High excitations at distinct real modes are orthogonal, not coherently summed.

Apply the recursive solution from §1 to each of the exact source pieces separately, and define three genuine scalar response sequences v_(i,n) by
```
v_(i,0)=v_(i,1)=0,
t_n v_(i,n+1)=B_n^(row) v_(i,n)−t_(n-1) v_(i,n-1)
                 −sqrt(2)/(2a) u_(i,n).
```
They are true source differential-polynomial operations on the initial scalar Schwartz f for every finite n. The numerical normalization uses the actual 4πG√2 in the longitudinal pair sum divided by 8πG a in the homogeneous constraint; signs and i factors are retained. Linearity and equality of this recurrence for all high modes give the **exact** cutoff correction
```
Ψ_(n,R)^(2)= Ψ_(n,low)^(2)
  + Σ_(W<w_m≤2πR)[v_(0,n)/w_m+i v_(1,n)/w_m²−v_(2,n)/w_m³]⊗|ν;2_m⟩ .
```
The low part includes the prescribed original initial correction and the true number terms, both real/imaginary low pairs with their source coefficients, and the exact recursion on them. It is independent of R once R contains the original low support. The formula is not just an asymptotic estimate of a hypothetical inhomogeneous recurrence. It reproduces every actual finite-cutoff coefficient and keeps all genuine source modes.

## 3. Strong all-volume local convergence in the original negative energy scale; sharp exponent

Let H₀=Σ_m w_m N_m be the actual positive original free Fock energy on the standard Fock space. For s≥0 denote F_{−s} the completion in ||ν||_{−s}=||(1+H₀)^−s ν||, equivalently the dual of the corresponding positive graph scale relative to the original Fock norm. The actual occupied basis with each finite occupation remains an orthogonal basis in this completion with the displayed weights. Take also any fixed integer scalar oscillator graph order k (the standard H_osc^k from the true homogeneous recursion).

For each fixed true n, the exact high-output correction in §2 has squared H_osc^k⊗F_{−s} norm
```
Σ_(W<w_m≤2πR) (1+E_ν+2w_m)^(-2s)
    || v_(0,n)/w_m + i v_(1,n)/w_m² − v_(2,n)/w_m³ ||_(H_osc^k)²,
```
where E_ν is the actual finite low occupation energy, independent of m. Orthogonality is preserved by the free-energy weight. Its leading summability is that of Σ w^(-2−2s); the higher pieces individually are square summable even with s=0, and the cross terms are absolutely summable for s>0 except the leading square itself at s≤1/2 (at s=0 the leading cross term grows at most logarithmically).

The true source quantum frequency is w_m=2π|n_mode| with two real modes per positive representative nonzero lattice wavevector, equivalent to the full nonzero cubic Z³ counting. Cube counting and partial summation give for 0≤s<1/2
```
Σ_(|n_mode|≤R) (1+E_ν+2w_m)^(-2s) w_m^-2
   ~ [2^(-4s) π^(-1−2s)/(1−2s)] R^(1−2s),
```
and at s=1/2 it is (4π²)^−1 log R+O(1). Indeed use (1+E_ν+2w)^−2s = (2w)^−2s(1+O_s(w^-1)) and then integrate the exact leading cubic count. The errors are lower order from the weight and lattice point remainder. For s>1/2 the high tail beyond R is asymptotic to
```
[2^(-4s) π^(-1−2s)/(2s−1)] R^(1−2s).
```
Therefore, for every fixed n and each fixed scalar oscillator seminorm, Ψ_(n,R)^(2) converges strongly in H_osc^k⊗F_{−s} for every s>1/2. Its squared tail is O_{n,k,s}(R^(1−2s)); if v_(0,n)≠0, its leading coefficient is the one displayed times ||v_(0,n)||_(H_osc^k)². The limits are simultaneously consistent in all these countably many scalar graph norms. For finite linear combinations of original initial scalar/Fock occupation vectors the ultraviolet convergence follows by the finite sum and same estimates; a single product suffices for the precise generic threshold.

For that product when v_(0,n)≠0, the same asymptotics show there is no limit in the weaker-negative scale s≤1/2 at that slice: for 0≤s<1/2 the squared norms grow with the exact displayed leading coefficient times ||v_(0,n)||², and at s=1/2 logarithmically. This statement concerns the Fock distribution topology of the actual perturbative correction, not a claim of nonexistence of the source's algebraic-dual physical states. For v_(0,n)=0 at an exceptional slice the remaining correction at that slice is an ordinary Fock vector, because its coefficients start at w^-2. The construction retains the original weak Hilbert scale and exact transfer rather than require an inadmissible bare Hilbert operator action.

## 4. Nontrivial actual first propagated slice and its precise scalar leading datum

The threshold is genuinely realized by original physical initial preparations, not by a guessed background vector unrelated to the constraint. Let b_i be the actual inverse-volume eigenvalues at v=4i and put β_i=b_i^(1/3)>0. The exact leading source coefficient can be written
```
A₀=m² V^(2/3)b^(-2/3)
 −(1/2)b^(1/3)[γ^-2 Ω₀²+4πG(3π_φ²+m²V²φ²)]b^(1/3).
```
On the actual physical initial state T₁ f=f and T₂ f=[2−(π²+m²V₁²φ²)/a]f/t₁. Since γ^-2 Ω₀²=16π²G² J₀ and its first lower link vanishes,
```
(A₀ T f)_1 =
 [m² V₁^(2/3)b₁^(-2/3)−16π²G² β₁(β₁−β₂)] f
 −2πG β₁ [(3β₁+β₂/3) π_φ²
                 +(β₁+β₂/3)m²V₁² φ²] f.
```
Substitute the exact T₂ into the first source row. In particular the original geometry term contributes 16π²G² β₂/a times (π²+m²V₁²φ²) inside the bracket before the outer factor −β₁/2; 16π²G²/a=4πG/3. This is the genuine on-shell zeroth-order scalar datum, not a single-volume-support background unrelated to the physical recursion.

Both coefficients of the massive oscillator in the last bracket are strictly positive. Thus this first-slice source action is a real constant minus a strictly positive ordinary scalar harmonic oscillator on its Schwartz core, with discrete simple spectrum. Its kernel is at most one-dimensional (for some parameter values it is empty). The first nontrivial high response v_(0,2)=−√2 (A₀ T f)_1/(2a t₁) is hence nonzero for every nonzero Schwartz initial f outside this at-most-one-dimensional scalar subspace, an open dense complement in the scalar initial-data topology. For example high enough actual scalar oscillator levels are explicit admissible preparations. With zero second-order initial correction and ν chosen as vacuum, these are true regular positive initial scalar and net-translation-zero Fock data under the original source's volume assignment, yet their second propagated-volume perturbative correction has the exact sharp weighted Fock threshold s>1/2. The second-order correction is still perfectly defined on the concrete negative-energy Hilbert scale.

## 5. Genuine distributional source equations and physical minimal-volume data

Fix any s>1/2. The compatible limits of every cutoff slice lie in the intersection over all scalar oscillator graph orders of H_osc^k⊗F_{−s}. The original homogeneous row B_n^(row) maps H_osc^(k+2) into H_osc^k in each of these Fock scales. Since all rows involve only finitely many neighboring volumes and the proven source tail converges in those same graph norms, passing R→∞ in the exact finite recurrence yields the actual full weak Eq. (64) on every original volume and every scalar graph order. Equivalently it acts on tests with positive Fock-energy graph order s and finite original volume support; all pair sum pairings are the genuine continuous limits, not a formal cancellation of divergent Fock vectors.

Conversely on this stated weak local solution class, any assigned zeroth and second perturbative initial data under these same finite-Fock preparations determine unique slices, by the original t₀=0, t_n>0 forward recurrence (now interpreted distributionally in scalar/Fock topology). For the preparation with no second-order initial correction, the injective solution map f⊗ν↦(Ψ^(0),Ψ^(2)) carries the source initial inner product directly: the initial zeroth slice is exactly f⊗ν, with the original positive scalar×Fock norm. Its completion is the ordinary source minimal-volume Hilbert space chosen by the source's reality conditions, represented on the dense scalar-Schwartz×finite-Fock weak-solution class. This specifies that positive initial-data assignment, not an unproved equality to the group's signed constraint zero-shell inner product. Additional finite second-order initial coefficients can be propagated by the same construction, without silently selecting a new inner product on independent formal Taylor coefficients.

The original (unnormalized) higher-volume perturbative data can now be read as continuous scalar×positive-Fock-energy graph pairings with the distributions at those volumes. For a finite set of slices each such pairing has quantitative cutoff error O(R^(1/2−s)) for fixed scalar/Fock profiles, by the actual tail above. These are directly defined matrix readouts of the original perturbative relational volume solution. One may impose the original torus momentum zero in the entire construction: both equal real-mode pair sums create circular pairs of opposite momenta, and all other source terms and the scalar-only row preserve the full momentum projector. The finite cutoffs and the Fock-energy weights commute with translations as well, so this passes exactly to the weak volume solution limits.

This provides a genuine all-inhomogeneous-mode original perturbative volume construction in a specified complete distribution topology, with positive initial-data norm and explicit controlled relational evaluations. It does not make the literal nonperturbative source C₀+C₂ an operator on the entire negative-energy scale, because C₂ applied again to already corrected distributions is not analyzed or included at this order; nor identify the previously separate renormalized signed minimal graph with this bare perturbative solution. The full noncommuting signed quantum constraint's self-adjoint realization and physical spectral zero-shell measure, rather than this exact original second-order weak recursion, remain open.

Lean checks original recurrence normalization and high-tail response coefficient, finite source on-shell first-row reduction and exact weight exponents. Scalar oscillator spectrum, full negative-energy topology, lattice convergence and physical initial-data construction are analytical.
