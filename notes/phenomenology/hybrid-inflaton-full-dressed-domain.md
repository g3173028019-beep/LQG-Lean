[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual uncompressed massive hybrid inflaton: dense dressed UV-renormalized operator including the noncommuting source subleading terms and original densitization

Use the original longitudinal ordered source arXiv:1307.5222v2 (51)–(52), positive volume semilattice and full massive homogeneous scalar Schrödinger space. The preceding packets established all-mode UV closure for finite genuinely noncommuting background compressions and full uncompressed leading normalized UV self-adjointness. Here address the main remaining **operator-domain** problem: construct a genuinely dense dressed graph test space of the uncompressed geometry×scalar×all-mode Fock Hilbert space on which the original renormalized complete source expressions (including unbounded noncommuting homogeneous coefficients of every subleading term) have a Hilbert-norm cutoff limit. Restore even the original unbounded densitization on this test space. The construction gives a closable operator (symmetric with the source's symmetric ordering prescription), but not essential self-adjointness or a complete group-averaged physical Hilbert space.

## 1. Original homogeneous graph control of the true unbounded leading pair coefficient

As in the previous packet, normalize by M^-1/2 with M=16πG_N B^-2/3; the exact leading matrix a=F_infty^+/4 has been proved essentially self-adjoint on finite volume×Schwartz. Write original volume eigenvalues V_n proportional to v_n=ε+4n. For the actual massive model m_scalar>0 put
```
L_n=1+3 πφ² + m_scalar² V_n² φ²,
Q_n=(1+n)^p L_n^k,
Q=⊕ Q_n,
```
with positive sufficiently large integers p,k and fixed units ℏ=1 (the usual harmonic graph proof also works with ℏ restored). Q is positive self-adjoint and Q^-1 bounded. The onsite part of a_n is a real scalar plus a scalar multiple of L_n; therefore it commutes exactly with Q_n. Its off-diagonal in n is a scalar times the scalar-field identity, of growth O((n+1)^(2/3)) from the source Ω0² and B weights. This specific structure avoids attempting to bound every positive source part by |a| alone.

We need the adjacent oscillator graph comparison
```
||(Q_(n+1)−Q_n) Q_n^-1|| + ||(Q_(n+1)−Q_n) Q_(n+1)^-1||
     ≤ C_(p,k)/(n+1).
```
To verify it, use the scalar-field unitary dilation y=√(V_n)φ, so in this representation L_n=1+V_n(3 p_y²+m_scalar² y²) and L_(n+1)=1+V_n(3p_y²+m_scalar² ρ² y²), ρ=V_(n+1)/V_n=1+O(1/(n+1)). For any fixed k the difference of k-th powers is a finite polynomial in ρ²−1 with no constant term. Every monomial is V_n^j, j≤k, times an oscillator polynomial in y,p_y of degree ≤2j. The usual creation/annihilation ladder bounds in this fixed harmonic oscillator graph yield a uniform bound for such monomials composed on the right with [1+V_n(3p²+m² y²)]^-k; V_n is uniformly bounded below on the nonzero semilattice. Thus the relative difference is O(|ρ−1|), and symmetrically with dilation at n+1. The weight (1+n)^p has the same relative adjacent estimate by its elementary ratio. This proves the displayed graph bound using actual source coordinates.

Consequently [a,Q] Q^-1 extends boundedly from the explicit original core: onsite commutators vanish and neighboring terms have norm at most C (n+1)^(2/3)/(n+1). In particular the true unitary e^(i t a) preserves D(Q), with
```
||Q e^(i t a) f|| ≤ exp(C_Q |t|)||Q f||,
```
and Q e^(i t a) f is norm continuous for f∈D(Q). One precise proof uses finite-volume link cutoffs a^(N), retaining the exact diagonal scalar operators at all sites and turning off links above N. Their off-diagonal bounded terms preserve the Q graph; conjugation by Q changes a^(N) by a bounded K_N with norm≤C_Q, uniformly and K_N strongly converging by the finite-neighbor matrix formula. On each cutoff, diagonal-group Dyson expansion gives Q e^(i t a^(N))Q^-1=e^(i t(a^(N)+K_N)) (bounded perturbation group) in the Q solution graph. The original self-adjoint a graph core gives a^(N)→a strong resolvent since it agrees eventually on finite volume tests. Bounded-perturbation Dyson convergence, termwise dominated by the exponential norm series, gives strong convergence of the right-hand side uniformly on compact t. Closedness of Q gives the stated true graph relation and continuity. This is a propagation estimate for the original background, not a compactness ansatz.

All normalized homogeneous matrices/operators in the actual source, and their formal adjoint expressions, are Q-graph bounded for p,k large enough. They are finite volume shifts with polynomial volume growth times scalar polynomial differential operators of bounded degree (including Λ₀πφ² in (52b), the squared bracket in (52a), C0). In the same dilation, φ and π are oscillator ladder linear combinations with scaling V_n^-1/2 and V_n^1/2; a finite word of degree j≤2k is bounded by the L_n^k graph times a polynomial in V_n. The volume weight absorbs that polynomial and any finite shifts. Enlarge p,k also so each such source coefficient postmultiplied on the left by M^1/2 is Q-graph bounded (M^1/2 is a diagonal volume weight with O(v^(1/3)) growth). The adjoint pairing identities extend to these Q-graph vectors by density of finite volume×Schwartz in D(Q) and its graph estimates. We do not require the homogeneous coefficients commute, and the preceding estimate applies to the displayed order and its adjoint regardless of the finer symmetric ordering convention.

## 2. Controlled linear squeeze compatible with the unbounded noncommuting background graph

Rather than the exactly diagonalizing conditional squeeze (which needs a background-dependent stable threshold), use a high-mode **linear** squeeze parameter r_m=a/w_m², with one fixed large frequency W. This only needs to cancel the ultraviolet leading pair action; it is not asserted to diagonalize unstable lower modes. Define on genuine high Fock modes
```
K_R = Σ_(W<w_m≤R) (a_m²−a_m†²)/(2i w_m²),
U_R = exp(i a⊗K_R).
```
K_R is self-adjoint as a quadratic sum; on finite occupations the infinite high limit K is essentially self-adjoint by the analytic vector estimate: for the ℓ² coefficients c_m=w_m^-2, ||K_R ψ||≤C ||c||₂||(N_total+1)ψ||, from Cauchy–Schwarz for annihilation and the exact creation commutator. One application changes total particle number by at most two. Thus for all ψ in total number ≤N0, uniformly in R,
```
||K_R^j ψ|| ≤ (C||c||₂)^j ∏_(s=1)^j(N0+2s+1)||ψ||.
```
Finite occupation vectors are analytic, and K_R→K on their original core by ℓ² tail convergence of creation. Strong resolvent follows with K self-adjoint. Moreover these bounds give a uniform exponential spectral moment estimate ||e^(b|K_R|)ψ||≤C_(b,N0)||ψ|| for b below a fixed multiple of ||c||₂^-1, including all vectors with finite total-number bound even if they superpose infinitely many mode indices. The same holds with K by its analytic estimate. In actual 3d mode counting the high ℓ² norm ||c||₂→0 as W→∞. We choose W large enough that the radius exceeds, for example, 2C_Q. This changes only the finite-mode convention for the counterterm.

Since a and K_R act on distinct factors, U_R and U=exp(i a⊗K) are unitaries on the full Hilbert space. The a spectral theorem identifies them with actual independent real-mode squeeze parameters ξ/w² (up to the standard convention for the sign), not a noncommuting operator ordering heuristic. Equivalently the K_R spectral theorem and §1 give, for f∈D(Q), finite number ν,
```
||Q U_R(f⊗ν)|| ≤ ||Q f|| · ||e^(C_Q|K_R|)ν||.
```
For finite total-number sectors this extends to general entangled vectors by applying the background graph propagator to their K_R spectral representation and using the same energy/exponential bound, uniformly in R. On such graph vectors
```
Q U_R ψ → Q U ψ
```
strongly. To see this first for simple tensors, restrict K_R to a fixed compact spectral interval with continuous cutoff: t↦Q e^(it a)f is norm-continuous, so approximate it by finitely many constant-vector times continuous scalar functions on that interval. Strong resolvent K_R gives convergence of each such spectral-function term; the tails are controlled uniformly by the exponential moment bound with radius >C_Q. Density and uniform boundedness in the finite-number graph sector extend to entangled vectors there. No commutator expansion of an unbounded homogeneous matrix with the squeeze has been used.

## 3. A dense actual background analytic test class

Let
```
E_bg = span { exp(-η a²) f_0 : η>0,
             f_0 finite volume × scalar Schwartz }.
```
This is dense in the true homogeneous Hilbert space, and all these tests belong to D(Q). In fact for every fixed ℓ≥0 and bounded real b,
```
||Q a^ℓ exp(b a) exp(-η a²) f_0|| ≤ C_(ℓ,η,b,Q)||Q f_0||,
```
uniformly for b on a compact interval. Use the Fourier representation of x^ℓ exp(bx−ηx²), whose transform is a polynomial times a Gaussian with bounded parameter-dependent constants. The actual graph propagation bound exp(C_Q|t|) proves the estimate by norm integration. This provides precisely the order bounds for functions of a such as cosh(2a/w²) and sinh(2a/w²): Taylor's integral remainder in the real spectral function variable, then the above Gaussian graph estimate, controls all powers in w uniformly on the high tail. For example Q sinh(2a/w²)f=O_f(w^-2), Q[cosh(2a/w²)−1]f=O_f(w^-4).

Let E be algebraic products of E_bg with finite-mode finite occupation tests. U E is dense in the full original Hilbert space. We now prove the ordinary full renormalized source cutoffs have genuine vector limits on U_R E→U E, with all noncommuting subleading coefficients included.

## 4. Exact cancellation of leading UV action in the linearly dressed representation

Normalize source cutoffs by M^-1/2 as previously. Add the already identified actual uncompressed normalized matrix term a² Σ_(W<w≤R)w^-3. For each w in the dressed high range use the exact scalar squeeze formulas via a spectral calculus, with r=a/w² and sign chosen so
N↦cosh(2r)N+sinh² r−(1/2)sinh(2r)X^+,
X^+↦cosh(2r)X^+−sinh(2r)(2N+1).
The transformed leading high expression has coefficients
```
A_m=w cosh(2r)−(2a/w)sinh(2r)  (number),
P_m=(a/w)cosh(2r)−(w/2)sinh(2r) (pair),
J_m=w sinh²r−(a/w)sinh(2r)+a²/w³ (scalar).
```
Their exact Taylor cancellations on E_bg with the Q graph bounds are
```
A_m−w=O_f(w^-3),
P_m f=O_f(w^-5),
J_m f=O_f(w^-7)
```
where the estimates denote Q-norm of application to the indicated vector. In particular P has zero linear high coefficient and the scalar's quadratic term cancels exactly with the operator-valued subtraction. The cubic/fourth-order remainders are controlled by the previous Gaussian Fourier estimates, not by a globally bounded |a| assumption. Thus on each E tensor the transformed leading high expression converges strongly in Q graph: finite occupation number terms are eventually stable (free spectators retained), newly created high pair states from distinct real modes are orthogonal and square sums of w^-5 converge, scalar sums w^-7 converge absolutely in homogeneous graph norm. The resulting transformed vectors have total particle number bounded by the input plus two, although infinitely many possible mode labels occur. Fixed low-mode terms are finite and unaffected by the high squeeze. Applying the proven Q-graph convergence of U_R to these vectors gives a true leading renormalized cutoff action limit, consistent with the earlier direct integral self-adjoint leading construction.

## 5. Noncommuting source subleading terms and original homogeneous constraint now have true dense vector action

The normalized actual longitudinal source subleading Fock operators are O=Σ w^-1 N, Σ w^-3 N, Σ i w^-2 X^- and Σ w^-3 X^+ with their original unbounded background coefficients L_O; include G=C0 normalized as O=1. Let O_R be the corresponding high-cutoff part (finite low modes separate). Crucially we need not commute L_O through U_R. For ψ∈E first calculate V_Rψ=U_R^*(1⊗O_R)U_Rψ, using only exact oscillator squeeze formulas with coefficient functions of a. The source imaginary X^- term is invariant under the real squeeze. Number and X^+ formulas give the same lower-order terms and their resulting scalar shifts, which are among
w^-1 sinh²r=O_f(w^-5),
w^-3 sinh²r=O_f(w^-7),
w^-3 sinh(2r)=O_f(w^-5).
All scalar shifts converge absolutely in Q graph. Pair coefficients from O are in ℓ² to start with (w^-2 or smaller), and the additional high squeeze corrections are still square summable; orthogonal created states give convergence in Q norm. Number terms are evaluated on finite occupied modes. Above-cutoff coefficients are zero in O_R and zero-error spectators are handled explicitly. Hence V_Rψ converges in Q graph to a vector with bounded total occupancy, for every actual subleading O.

By §2, U_R V_Rψ converges in Q graph. For the **original** source background coefficient L_O, Q-graph boundedness therefore proves
```
(L_O⊗O_R) U_R ψ = (L_O⊗1) U_R V_R ψ
```
has a Hilbert-norm limit, even though L_O is unbounded and does not commute with a. The homogeneous operator term is the same argument with O=1. The finite low-mode terms commute with the high squeeze on the Fock factor and are controlled by finite-number estimates. Sum of all the actual normalized source terms and the subtraction, using §4 for the leading part, now converges in norm:
```
D_R^ren U_R ψ → D_ren U ψ,   ψ∈E.
```
For every R these are legitimate source-domain actions: the homogeneous graph and actual Fock mode factors are controlled as above, and the finite-cutoff squeezed H0 action follows from the exact finite oscillator transformation plus Gaussian background coefficient control (above-cutoff spectator free energy is finite on the original test). Thus D_ren is a genuinely densely defined Hilbert operator, not just a weak quadratic pairing, on the domain U E of the full uncompressed homogeneous and Fock Hilbert space.

Precisely the same estimates apply to the formal adjoint of each source background coefficient. For ψ,φ∈E the finite cutoff adjoint pairing holds by the actual graph and finite-support density, and by norm convergence gives a dense adjoint core U E for the limit. Thus the displayed-order operator is closable. If the symmetric placement of all source factors in its stipulated ordering is used, the same limit is symmetric on this dense domain; we have not selected or modified any finite-order placement to prove essential self-adjointness. The construction does not assert uniqueness of any full renormalized realization.

## 6. Return to the original unbounded densitization on this dense dressed domain

The original source before normalization has M^(1/2) D_R^ren M^(1/2), with M unbounded at large volume and M^-1/2 bounded injective dense-range. The original counterterm is A M^-1 A in this sense, exactly M^(1/2) a² M^(1/2) on the explicit original symmetric graph tests, not a compressed matrix. We chose Q sufficiently high in §1 that postmultiplying every background coefficient by M^1/2 remains Q-graph bounded. For the leading transformed action the Q-graph convergence and Q graph domination of M^1/2 suffice; for each noncommuting background term the proof of §5 applies with coefficient M^1/2 L_O. Hence, writing f_R=M^-1/2 U_R ψ and f=M^-1/2 U ψ,
```
f_R→f,
C_R^ren f_R = M^1/2 D_R^ren U_R ψ → C_ren f
```
in the actual unnormalized kinematic Hilbert norm. The limiting domain M^-1/2 U E is dense (bounded dense-range M^-1/2 maps a dense set to dense range). Finite cutoff adjoint pairing on f_R,g_R reduces exactly to the normalized pairing on U_R ψ,U_R φ; the corresponding adjoint limits just proved after M^1/2 imply closability on this genuine full unnormalized domain (and symmetry for symmetric source ordering). This does not use the false assumption that an unbounded congruence generally preserves a self-adjoint extension.

## Scope

For the actual original massive model the previously divergent bare Fock test action is replaced here by a dense, explicit uncompressed dressed Hilbert operator, with the already derived genuine operator-valued subtraction, every displayed source perturbative term including noncommuting unbounded homogeneous coefficients, and an explicit return to original densitization. Finite quantum-background renormalized operators and the uncompressed leading normalized UV were self-adjoint in earlier packets; here the full *uncompressed* source's dressed Hilbert action and closability are closed, not its unique self-adjoint realization/cutoff strong resolvent for the entire expression. In particular no Nelson comparison bound for the full coupled transformed operator or zero-constraint physical rigging is inferred from mere dense action. The renormalization is explicitly specified (including an arbitrary finite threshold convention); we do not identify it with the unmodified published source or force a physical inflaton prediction.

Lean boundary: HybridInflatonFullDressedDomain.lean checks the exact free/pair coefficient cancellation, counterterm quadratic cancellation, source oscillator adjacent graph algebra and actual inverse-congruence identity. Original homogeneous Q propagation, controlled full Fock squeeze graph convergence, uncompressed source cutoff action and dense-domain adjoint/closability are analytic proofs.
