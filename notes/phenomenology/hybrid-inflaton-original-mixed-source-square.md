[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massive longitudinal hybrid signed constraint: shared background square controls the full noncommuting mixed residual; unbounded positive and negative numerical range in the balanced sector

Work with the actual original arXiv:1307.5222v2 Eqs. (43)–(46),(51)–(52) and the fixed full renormalized, uncompressed minimal graph constructed in the preceding packets. Units ħ=1. Keep the actual original B(v)>0 inverse volume and step-four positive semilattice. Here extract a noncommuting identity intrinsic to the source and its consequence for the actual signed constraint. No new extension or counterterm is chosen. This is stronger than a frozen conditional oscillator calculation, but not yet a full zero spectral measure.

## 1. Exact common source factor and original weighted graph

Use π=πφ, and put
```
L = (2/γ) Λ₀ π + m²V² φ,
K = L B^(4/3),     P = π B^(2/3),
J = B^(1/3) L B,   R = [B^(1/3),L] B.
```
Here L is symmetric on the original finite-volume × scalar Schwartz core: Λ₀ is the original symmetric step-four volume operator commuting with π, and V²φ is a real multiplication. The exact normalized coefficients in Eq. (52) are
```
C = 4πG K* K    (as a form on the core),
d = 4πG P* P,
G_op = − B {L,π} B = −(J* P + P* J).
```
In particular the original term in (52b) is (4/γ)Λ₀πφ², where φ is the subscript of momentum, with no extra multiplicative scalar φ. Corrected the earlier project's explanatory transcription; its previous graph bounds used only a bounded-degree scalar differential polynomial and are unchanged. The factor relations above use the original symmetric source, not a replacement field equation. To check G_op, use π commuting with B:
```
J*P = B L B^(1/3) π B^(2/3) = B L π B,
P*J = B^(2/3) π B^(1/3) L B = B π L B.
```
Consequently J*P−P*J = B[L,π]B = i m²B²V² exactly on the original core. The last multiplier is bounded: B V is bounded above on the fixed original nonzero semilattice and tends to one. This order-specific identity retains the quantum matter commutator.

Furthermore J=K+R, and
```
R = (2/γ)[B^(1/3),Λ₀] B π,       ||Rf|| ≤ c ||Pf||.
```
Proof: the actual B(v) from Eq. (42) has B(v)=V(v)^−1(1+O(v^−2)), with differentiable asymptotic expansion from the difference of cube roots as established in the previous original massive background packet. For each true step-four neighboring edge its B^(1/3) difference is O((n+1)^−4/3), and the actual Λ₀ hopping is O(n+1). Multiplying on the right by B/B^(2/3)=B^(1/3) gives a finite shift coefficient O((n+1)^−2/3), bounded including finite low-volume rows. The diagonal m²V²φ commutes with B, and π commutes with the entire geometry factor. Thus R=T P with a bounded actual two-shift geometry operator T; the estimate is an exact graph control, not a large-n replacement.

K and P are closable since their formal adjoint tests contain the finite-volume × scalar Schwartz core. Complete that core in the joint graph ||f||²+||Kf||²+||Pf||², which is a closed Hilbert graph by closure of both operators (the completion is the specified minimal joint graph, not asserted equal to the maximal domain intersection). The source's C,d positive forms and G_op mixed sesquilinear form extend continuously there, the latter by polarization of the exact J identity. In particular on this graph,
```
|⟨f,G_op f⟩|
 ≤ 2||Kf|| ||Pf|| + 2c||Pf||²
 = (√(⟨C⟩⟨d⟩)+c⟨d⟩)/(2πG).
```
More generally |G_op(f,g)|≤(||K f||+c||P f||)||P g||+||P f||(||K g||+c||P g||). This is a source-specific bound involving the same two actual positive background forms, not a bound by the indefinite spectral coefficient a, whose terms can cancel. All earlier compact smooth spectral tests have these joint graph moments by the established polynomial graph estimate.

## 2. Actual unordered quadratures and exact normal-ordered square

For one real perturbation oscillator set q=(a_m+a_m†)/√2, p=(a_m−a_m†)/(i√2), so [q,p]=i, 2N=q²+p²−1, X⁺=q²−p², iX⁻={q,p}. In the normalized full longitudinal constraint, the true noncommuting number, w^-3 and imaginary w^-2 pair residual for that mode is exactly
```
T_w = −d N/w − C (2N+X⁺)/(4w³) + πG G_op {q,p}/w².
```
Here d=F_∞^+ /2−F_∞^- /2 and a=F_∞^+/4; the other commuting terms already retained are wN+a(2N+X⁺)/w, plus the specified high-mode scalar subtraction a²/w³. Background operators commute with the individual mode's q,p by tensor factors, not with each other.

Let Z_w=(P p)/√w + (J q)/w^(3/2). Expand Z_w*Z_w on the tensor polynomial test. Its mixed term is
```
[J*P qp + P*J pq]/w²
 = [(J*P+P*J){q,p} + i(J*P−P*J)]/(2w²)
 = (−G_op {q,p} − m²B²V²)/(2w²).
```
This is the actual scalar commutator shift, not a commuting approximation. The background vacuum contraction of Z_w*Z_w is
```
P*P/(2w) + J*J/(2w³) − m²B²V²/(2w²).
```
Denote its subtraction by :Z_w*Z_w: (normal ordering of this single Fock mode, with genuine background coefficient unchanged). Directly,
```
T_w = −2πG [
   :Z_w*Z_w:
   + P*P (q²−1/2)/w
   + (K*K−J*J)(q²−1/2)/w³ ].
```
The discrepancy K*K−J*J is the form −K*R−R*K−R*R. The preceding R=TP bound controls it by 2c||Kf||||Pf||+c²||Pf||², with no unknown background commutator. Thus the entire subleading source residual has this single joint-square form plus the explicit bounded-relative background correction.

All displayed identities are for individual modes or preserved finite sums. Do not split the vacuum contractions into independent infinite sums (some diverge). At the actual renormalized graph, evaluate them by the already established convergent moving-cutoff action; the full noncommuting q,p terms have exactly the source normal order. In particular this identity alone is not a uniform lower bound for the entire indefinite Hamiltonian and does not license dropping the residual.

## 3. True balanced Fock probe factorization on the same original full minimal graph

We use the exact compact-background spectral test construction from the preceding packet, including vector-valued smooth sections in every number graph. Fix a nonzero real χ∈C_c∞(I) and finite-volume × scalar Schwartz f₀ so f=χ(a)f₀≠0, normalized; such choices exist in any nonempty open actual spectral interval I by the proven essential spectrum of a and density of f₀. Let U(a) be the fixed linear high-mode squeeze of the actual original renormalized graph, with the previously fixed high threshold W. For an arbitrary *one entire physical sine/cos pair* j of frequency w, define U_ĵ by omitting both its real-mode factors from U, without changing the renormalized source or its threshold/counterterm. Factor the Fock space into j and all other modes. For any rotationally invariant two-dimensional Schwartz Gaussian ν in the selected real oscillator pair set
```
ψ_ĵ,ν = U_ĵ(a) [ f ⊗ Ω_others ] ⊗ ν,   
h_ĵ,ν = M^-1/2 ψ_ĵ,ν .
```
Every such vector (with any fixed positive Gaussian width) is in the actual signed full normalized and unnormalized minimal graphs constructed earlier. Indeed apply the previous compact-spectral section theorem to
```
g(ξ) = χ(ξ) [U_j(ξ)^* ν] ⊗ Ω_others,
```
where U_j is the omitted two-mode factor (identity if w≤W). This function is smooth compact spectral with all number and free-energy moments; the transformed two-mode Gaussian has smooth finite-parameter positive width on compact support, so its Schwartz and oscillator graph norms of every finite order are bounded there. The actual full U restores exactly ψ_ĵ,ν. These probes preserve the source residual torus translation constraint: equal squeezing of the other sine/cos pairs is invariant under their phase rotations, and ν of the selected pair is rotationally invariant. No physical Fock momentum is introduced. M^-1/2 acts exclusively on the true homogeneous background, so ||h_ĵ,ν||² is a strictly positive number independent of the normalized low-pair ν.

Write Ψ_ĵ = U_ĵ(a)(f⊗Ω_others), normalized. Its background moments of a,d,C,G_op are finite. In fact for fixed f these moments (other than the fixed a expectation) are uniformly bounded over the choice of all omitted physical pairs. To prove this, the unitary functions U_ĵ(ξ) have generator K_ĵ obtained from the fixed genuine ℓ² tail by deleting at most two entries. Uniform weighted number bounds on K_ĵ powers of the vacuum give uniform Hilbert derivatives of U_ĵ(ξ)Ω on compact ξ. The earlier polynomial actual Q-functional estimate applied to χ(ξ)U_ĵ(ξ)Ω then gives uniform Q norms for every fixed Q; the actual source coefficients and M^(1/2) times them are Q-bounded. Also ⟨a⟩_ĵ=⟨f,a f⟩ exactly, since U_ĵ commutes with a.

For a fixed pair j all other modes, the homogeneous term and entire actual renormalization subtraction contribute a single finite real constant to the expectation, independent of normalized ν. This follows on every genuine cutoff by tensor factorization, then by the full moving-graph action limit established for these compact-spectral sections. Equivalently subtract the expectation with the reference pair vacuum: all other terms and the j-counterterm cancel already at finite cutoff. The omitted pair factor is absent from U_ĵ, so in its original Fock quadratures no commuting-background replacement is needed: the true normalized expectation of each of the two real modes is the quadratic form with coefficients
```
A_j = w/2 + 2⟨a⟩_ĵ/w − ⟨d⟩_ĵ/(2w) − ⟨C⟩_ĵ/(2w³),
B_j = w/2 − ⟨d⟩_ĵ/(2w),
D_j = πG ⟨G_op⟩_ĵ/w².
```
Its q²,p² and {q,p} coefficients are respectively A_j,B_j,D_j. The normal-order constant is independent of ν. The original undensitized expectation ⟨h_ĵ,ν,C_min h_ĵ,ν⟩ equals the normalized-source expectation on ψ_ĵ,ν by the exact finite-cutoff congruence and the proven limit in both norms. Thus these are genuine quadratic expectation coefficients of the full actual signed constraint on valid states, not eigenvalues of a frozen Hamiltonian.

## 4. Original full minimal signed action is unbounded in both signs, even in the physical momentum-zero sector

Use the normalized rotationally invariant pair Gaussian ν_s(q₁,q₂)=(π s²)^−1/2 exp[−(q₁²+q₂²)/(2s²)], s>0. Each of the two real oscillators has ⟨q²⟩=s²/2, ⟨p²⟩=1/(2s²), ⟨{q,p}⟩=0. The previous exact expectation, for this one entire pair, is therefore
```
⟨h_ĵ,ν_s, C_min h_ĵ,ν_s⟩ = E_ĵ + A_j s² + B_j/s²,
```
where E_ĵ is finite and independent of s. The denominator ||h_ĵ,ν_s||² is positive and independent of s.

For the negative direction fix any actual pair frequency w and choose I compactly below −w²/4, possible since the actual background a's essential spectrum is all R. Then ⟨a⟩<−w²/4. Since d,C are positive background forms, A_j<0 exactly, even after the true remaining-mode dressing and all residual coefficients. Let s→∞; the actual normalized-original signed expectation tends −∞.

For the positive direction fix any compact spectral prepared f. The uniform bound ⟨d⟩_ĵ≤L_f from section 3 holds as w ranges over actual pairs. Choose one sufficiently high finite actual w with w²>L_f; then B_j>0. Let s→0 for this *fixed pair*. This gives actual normalized-original signed expectation →+∞. Although the chosen high mode was originally dressed, its single omitted factor is removed exactly within the preceding compact spectral graph theorem; the infinitely many remaining original modes, their UV subtraction and noncommuting geometry remain present. No change in Ω_others or graph threshold depends on s.

Therefore the exact specified full longitudinal signed C_min (normalized or original unnormalized) has numerical range unbounded above and below in its original translation-invariant sector. Every self-adjoint extension agreeing with this graph, if one is selected, is non-semibounded in both directions. In particular there is no Friedrichs selection of the signed extension by a semibounded extension of this graph; the earlier unique positive minimal-graph master constraint remains a different construction and gives no continuous zero-shell rigging of the signed source by itself.

This is a mathematical spectral-domain property of the model's retained quadratic perturbation operator. The family s→0,∞ runs over very excited kinematic oscillators and is not a claim that a perturbative physical FLRW solution permits unrestricted large backreaction. We neither interpret these nonsolutions as physical states nor infer 0∈σ(C) merely from opposite signs of expectations. Actual full signed self-adjointness, zero-shell density, and calibrated relational dynamics remain open. Lean checks the finite ordered commutator and numerical-range coefficient identities; the actual source graph, functional calculus and variational conclusions above are analytic.
