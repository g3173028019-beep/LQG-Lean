[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True full signed normalized longitudinal cutoff has entire real essential spectrum, including zero, in the balanced physical momentum sector

Work with the original full normalized longitudinal hybrid expression at a finite sharp cutoff R and the already specified actual renormalization subtraction a² k_R, k_R=Σ_(W<w≤R)w^-3. This is the genuine normalized cutoff of the uncompressed full dressed graph construction, with **all free original Fock spectators above R retained**, as stated in that construction. Not a finite Fock truncation or a frozen background. Earlier work established both the true source graph and symmetry/equal deficiencies and, most recently, exact finite-cutoff volume recurrences. Here establish actual whole-spectrum Weyl sequences at zero for a genuine class of full normalized cutoff self-adjoint realizations. Crucially these sequences use the original free high spectators; their possible escape with cutoff removal is kept explicit. No claim about the full interacting unregulated spectral density is made.

## 1. True finite active subsystem and the genuine normalized free spectators

Let H_act be the actual uncompressed positive volume×massive scalar×Fock space of all original modes with w≤R (finite number of original real oscillators but infinite occupations). The true background coefficients a,d,C,G_op and original normalized homogeneous C₀ remain noncommuting and unbounded. The specified counterterm a² k_R acts on the true background. Denote its active symmetric polynomial-source operator S_act,R, with the dense original finite-volume × scalar Schwartz × finite active occupation tests. Take its original net-momentum-zero sector (or the stronger sector of every retained pair individually circular-charge neutral). The earlier exact pair charge construction proves that these subspaces are preserved by the full source, including its original signed mixed G term and counterterm. It also proves conjugation combined with sine parity supplies an antiunitary involution in these sectors, so symmetric closure admits self-adjoint extensions.

Choose any self-adjoint A_R extending this actual active source in its indicated neutral sector, respecting the stated conserved charge selection when all pair charges are retained. Above R the original normalized cutoff retains exactly the free positive energy H_sp=Σ_(w>R) w N_m, the genuine self-adjoint diagonal Fock operator on those original spectator modes. All its modes are present (not discarded), and no higher-mode pair or number correction is inserted until that mode enters the original cutoff. This is precisely the previous sharp-cutoff convention. Thus the following self-adjoint full normalized cutoff realization agrees with the genuine original finite expression:
```
D_R = A_R⊗1 + 1⊗H_sp ,
```
where the strong commuting sum is defined by its product spectral measure. It preserves both original net spacetime translation momentum zero and the stronger individual neutral sector if chosen on both factors. No statement that every extension of the minimal entire normalized cutoff must factorize is needed. The unnormalized source is an unbounded M^(1/2) congruence and is not automatically this additive spectral sum; our spectral statement below applies precisely to normalized D_R.

## 2. The actual active signed spectrum has an unbounded negative direction

Fix any original retained real sine/cos pair at some frequency w≤R (R is taken large enough to contain a pair and the fixed high-subtraction convention). For the true actual background coefficient a=F_∞^+/4, choose one nonzero original volume site and an ordinary normalized scalar compact smooth wave multiplied by exp(iPφ). The true π² term in a has strictly negative coefficient, so as P→∞ its expectation tends to −∞, while fixed same-site geometry/volume terms and scalar coordinate potential remain bounded (the mixed linear momentum contribution to the quadratic expectation is at most O(P)). No off-diagonal geometry component contributes to the quadratic expectation of this single-volume normalized state. Thus choose such a genuine fixed background f with ⟨a⟩_f<−w²/4, retaining all its true scalar differential and geometry graph norms finite for this fixed choice.

On the chosen entire real pair take the normalized rotationally invariant Gaussian of width s
```
ν_s(q_c,q_s)=(π s²)^−1/2 exp[−(q_c²+q_s²)/(2s²)] ,
```
in the original dimensionless canonical oscillator quadratures; on every other active mode take vacuum. All these vectors are in the genuine symmetric source graph because finite-volume scalar Schwartz×finite-active-mode Schwartz can be approximated in every polynomial graph needed here by the original finite occupation tests. ν_s itself has no net or individual pair momentum. Keep the original noncommuting source coefficients d,C,G_op and a² k_R on f; the quadratic form expectation of each retained mode factorizes at the tensor test, with d=4πG P*P≥0 and C=4πG K*K≥0 in the exact homogeneous forms proved earlier. On this fixed pair the full source expectation is
```
⟨A_R⟩_s = E_f + A_f s² + B_f/s²,
A_f=w/2+2⟨a⟩/w−⟨d⟩/(2w)−⟨C⟩/(2w³),
B_f=w/2−⟨d⟩/(2w).
```
The constant E_f incorporates the actual normalized C₀, every other retained mode, normal ordering and the actual subtraction, all independent of s. The G_op mixed quadrature expectation vanishes for the chosen real radial Gaussian; it is not removed from A_R. This formula is the exact original expectation as in the earlier full-source mixed-square argument, here with finite actual active modes and no UV dressing required on the cutoff test.

Our choice of f gives A_f<0, so s→∞ yields arbitrarily negative expectation on actual normalized vectors of the active neutral sector. Every self-adjoint A_R extending the true symmetric source therefore has spectrum unbounded below, by the spectral theorem (a lower spectral bound would bound every such expectation). This is a genuine interacting homogeneous/active Hilbert statement, not a separate unstable test-field Hamiltonian. It does not assert low oscillator high excitation remains a controlled physical perturbative FLRW solution; it is a mathematical property of the model's retained signed quadratic constraint.

## 3. True original spectator energies approach any large required positive value by one balanced pair

For the original dimensionless quantum frequency w=2π|n|, one circular + and one circular − quantum in the same representative spatial pair give exact free energy 2w=4π|n|. This is a neutral original Fock excitation, even with the stronger individually neutral charge condition; all remaining high modes can remain vacuum.

For any x>0 large, put r=x/(4π), and construct an actual integer wavevector without any number-theoretic assumption:
```
n₁=floor(r),    s₁=r²−n₁² ≥0,
n₂=floor(sqrt(s₁)),    s₂=s₁−n₂² ≥0,
n₃=nearest_integer(sqrt(s₂)).
```
Then s₁≤2r, s₂≤2√s₁+1≤C r^(1/2), and
```
|n₃²−s₂|≤sqrt(s₂)+1/4≤C r^(1/4),
||n|−r|=|n₃²−s₂|/(|n|+r)≤C r^(−3/4).
```
This uses just successive integer parts in the positive residual squared radius. For large r, n₁>0, so the integer triple is exactly one allowed representative nonzero original wavevector. Hence its one true balanced spectator pair energy obeys
```
|2w_n−x|≤ C x^(−3/4),
```
and for x sufficiently large w_n>R. The two original real partners combine into the circular two-quantum state b_+†b_-†Ω of unit norm, physically invariant under that pair's rotations. No anisotropic frequency adjustment, continuous surrogate w, or arbitrarily many artificially soft spectator excitations are used.

## 4. Genuine full normalized cutoff Weyl sequence at every real constraint energy

Let E∈R be arbitrary, including the physical constraint value E=0. From §2 choose distinct actual active spectral points λ_j→−∞. For each j choose a sufficiently small positive δ_j→0 and a normalized vector f_j in the nonzero spectral projection of A_R on (λ_j−δ_j,λ_j+δ_j). Such vectors belong to D(A_R) because each spectral window is bounded, and satisfy
```
||(A_R−λ_j) f_j||≤δ_j .
```
Use §3 with x_j=E−λ_j→+∞. Select its original high spectator pair frequency w_j>R and its exact normalized neutral two-quantum state η_j (all other high modes vacuum). After a subsequence the chosen spectator wavevectors are distinct because w_j→∞. They give mutually orthogonal actual spectator Hilbert vectors, with H_sp η_j=2w_j η_j.

The products f_j⊗η_j are normalized on the original full (normalized) cutoff Hilbert space, in its true neutral spatial translation sector. They belong to the genuine self-adjoint sum D_R and have residual
```
||(D_R−E)(f_j⊗η_j)||
 ≤ ||(A_R−λ_j) f_j||+|λ_j+2w_j−E|
 ≤ δ_j+C (E−λ_j)^(-3/4) →0.
```
They escape weakly to zero since the spectator factors are orthonormal; equivalently for every fixed full Hilbert vector the squared projections onto these disjoint spectator fibers sum at most its squared norm. Thus the singular Weyl criterion proves
```
σ_ess(D_R)=R
```
for every indicated self-adjoint normalized full finite-cutoff realization. In particular the actual signed constraint E=0 has genuine arbitrarily small residual-norm full cutoff preparations in a physical residual translation-zero sector, indeed with all circular charges zero. This remains true in the presence of all retained noncommuting homogeneous and perturbative source terms and original a² subtraction, irrespective of their detailed active spectral type or choice of a charge-compatible self-adjoint extension.

This result does not identify 0 as an eigenvalue or provide a positive finite ordinary zero-shell density: the active spectral points may be pure point and the full spectrum may have dense accumulating eigenvalues. The constructed approximate sequences escape to high spectator modes and are not a regular fixed spectral probe of a physical homogeneous state. Nor is it a proof that the original unnormalized source has this essential spectrum: the original M^(1/2) multiplication weights would be needed on the residual and state, and they cannot be inferred from this normalized Hilbert estimate.

## 5. Simultaneous cutoff escape distinguished explicitly from full UV physical zero density

Given any R_j→∞, choose for each actual A_(R_j) a sufficiently negative spectral point λ_j with E−λ_j≫R_j (possible by §2) and a narrow nonzero spectral projection as in §4. The same construction gives exact original normalized cutoff Weyl packets at E with w_j>R_j and w_j→∞. Thus the fact that every normalized cutoff has zero in essential spectrum is robust, even if successive genuine active cutoff extensions vary. But these packets depend both on the actual cutoff and on unbounded spectator energies; each escapes to a mode that has been left free by its own cutoff. The full original uncompressed renormalized graph is obtained instead by the controlled moving U_R on its genuine norm-converging test profiles and includes the high-mode interactions when the cutoff passes them. A sequence of orthogonal escaping spectator packets does not furnish such a fixed graph probe. In particular strong-resolvent/positive POVM spectral completion of fixed vectors proved earlier cannot be combined with these Weyl packets to infer that the full signed UV limit has the same real spectrum or any prescribed zero-shell density. That would require bounds on actual noncommuting omitted-tail actions uniform on these varying high-energy background/active states, or a direct full-source Weyl channel, not present here.

The precise new result is the whole essential real spectrum and genuine balanced zero-residual sequences for a class of original normalized *full* finite-cutoff source realizations retaining all genuine free spectators. The original undensitized, full noncommuting UV signed realization and physical continuum zero-shell rigging remain open. Lean verifies exact residual split and two-step frequency arithmetic identities; the active numerical range, actual lattice construction and Weyl arguments are analytic.
