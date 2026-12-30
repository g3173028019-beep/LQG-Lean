[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original scheme-A hybrid constraint: sharp volume-weighted Fock energy control on the entire regular physical space

Use the same exact Gowdy hybrid scheme-A Hamiltonian (Garay–Martín-Benito–Mena Marugán, arXiv:1005.5654, especially (4.5,6,13,14) and Apps. B/C) as notes/canonical-gowdy-hybrid-constraint.md. No semiclassical background freezes or Fock truncation are made. This gives a direct physical observable estimate on every regular negative-energy shell (including channels not yet proved scattering-complete), and shows its sharp large-volume meaning with actual projected physical states.

## 1. Genuine all-mode graph estimate

Use the canonical note's actual transverse spectral variables S=omega_sigma+omega_delta, D=omega_sigma-omega_delta. The complete self-adjoint fibre is
```
C = K_S + D²/(2 gamma²)
(K_S f)_n = a_n f_(n+1) + a_(n-1) f_(n-1)
          + (A_n H0+B_n Hint+c_S) f_n,
c_S=-S²/(2 gamma²).
```
The Hilbert space of K_S is the original positive volume semilattice tensored with the full net-momentum-zero Fock space. The preceding proof gives its actual self-adjoint closure on finite volume support and finite occupations. Fix S≠0 (or a compact S interval avoiding zero). Uniformly there a_n = a(S)n+O(1), a_n−a_(n−1)=O(1), a(S)>0, A_n=A*(epsilon+2n)^(2/3)>0, B_n=O((n+1)^(-2/3)), B_n≥0. These are from the exact source triad and nearest-neighbor coefficient; asymptotic estimates are not a replacement of the entries.

The exact full interaction satisfies ||Hint u||≤C(||H0 u||+||u||) on D(H0). Indeed its diagonal number term is bounded by H0. For the paired annihilation Λ_M=Σ_(m≤M)a_m a_-m/m, Cauchy–Schwarz and 4N_m^+N_m^-≤(N_m^++N_m^-)² imply ||Λ_M u||≤(sqrt(ζ(2))/2)||H0 u||; the tail bound tends to zero for fixed u. On finite occupations [Λ_M,Λ_M†]=Σ_(m≤M)(N_m^++N_m^-+1)/m²; therefore ||Λ_M†u||²=||Λ_M u||²+Σ m^-2〈u,(N_m^++N_m^-+1)u〉. This controls the creation term uniformly by the same graph norm. The tail commutator and annihilation estimates tend to zero and extend to D(H0) by graph density.

For large n, C B_n≤A_n/2. Absorb the interaction bound into the free term in the original fibre equation:
```
||H0 f_n|| ≤ (2/A_n)(||(K_S f)_n||
        + a_n||f_(n+1)||+a_(n-1)||f_(n-1)||
        + (|c_S|+C B_n)||f_n||).
```
At finitely many small n the exact stable squeezed Fock operators A_nH0+B_nHint have domain D(H0). Equivalence of their graph norms (closed graph theorem or explicit inverse squeeze) gives the same inequality with a finite larger constant on those n. The estimates are locally uniform for S in compact nonzero intervals because the exact squeeze parameters and their energy graph bounds vary continuously on such coefficient intervals.

Define Wf_n=(n+1)^(-1/3) f_n. Since W_n/A_n=O((n+1)^(-1)) and W_n a_n/A_n=O(1), square and sum the inequality, using only bounded neighboring shifts. On the true core and then the self-adjoint graph closure,
```
||W H0 f|| ≤ C_S (||K_S f||+||f||).
```
The graph closure extension is justified because WH0 is the closed positive direct sum of scalar multiples of the full Fock H0. Thus the actual interaction can exchange inhomogeneous quanta, but cannot create arbitrary weighted Fock energy on a finite constraint-energy shell. No products H0 Hint or Hint H0, which have no common nonzero domain, are used.

## 2. Actual regular physical shell and bounded positive readout

For compact I=[-E2,-E1] with E2≥E1>0 let P_I=1_I(K_S). The original constraint regular rigging has the physical spectral space P_I H on each D=±sqrt(-2 gamma² K_S) branch, with its positive coarea weight from the canonical proof. Identify this weighted shell with P_I H by multiplication by the square root of that weight. This is unitary since the weight is positive and bounded above and below on I.

The positive physical observable form at reference T=0 has an actual local readout: q(f)=||WH0 f||² on P_I H. It defines a bounded positive operator there, q≤C_S²(1+E2)²||f||², by §1. Equivalently the physical effect for the projector of the actual joint volume/Fock energy event n≥0, H0>M(n+1)^(1/3) is the compression of that joint spectral projector to P_I H. Its probability obeys the exact Chebyshev estimate C_S²(1+E2)²/M². This counts all inhomogeneous modes with their original free weights m.

Conjugate by the exact physical clock evolution exp(±i T sqrt(-2 gamma²K_S)). As it preserves P_I and the K_S graph norm, the bound holds at every relational clock T, uniformly over the stated compact transverse S range. It is a true finite-energy local relational estimate on the entire regular phase-space shell, not an assumption about a scattering channel. The positive shell effects need not be projectors after compression. It is not the claim that the bare total H0 is bounded or a chosen coordinate time is the same as geometric v.

## 3. Sharpness: real inhomogeneous excitations at distant large volume on a fixed negative physical shell

Let N grow and choose balanced m=1 Fock occupation nu_N with equal occupation k_N=floor(eta N^(1/3)) in each ±1 mode, all others zero, where eta>0 is small fixed. Its exact H0 eigenvalue E_N=2k_N~2eta N^(1/3) and ||Hint nu_N||≤C(1+E_N). Choose a fixed smooth envelope g supported inside (1,2), normalized in the discrete norm after multiplication by N^-1/2. Define a normalized finite-volume-support test phi_N by
```
(phi_N)_n = z_N N^(-1/2) g(n/N) exp(i varphi_n) nu_N,
varphi_(n+1)−varphi_n=theta_n,
cos theta_n=(-e-c_S-A_n E_N)/(a_n+a_(n-1)).
```
Here e>0 is a fixed target magnitude. Choose eta sufficiently small on the fixed S range, so for all large N (including one adjacent site of the envelope support) the right-hand side has absolute value <1/2. Use the principal arccos. Its finite difference is O(1/N): A_n E_N=O(N), its finite difference is O(1), the denominator is positive ~N with difference O(1), and e is fixed. The derivative of arccos is bounded on this interval.

After removal of exp(i varphi_n), the exact two hopping phases differ from the chosen eikonal by
```
a_n exp(i theta_n) + a_(n-1) exp(-i theta_(n-1))
  -(a_n+a_(n-1)) cos theta_n
= i(a_n-a_(n-1)) sin theta_n
  +a_(n-1)(exp(-i theta_(n-1))-exp(-i theta_n)).
```
This is O(1). Envelope differences give O(N^-1) times linear hopping, also O(1), and the real diagonal cancels exactly by the definition of theta_n. The true interaction residual is O(N^-2/3 (1+E_N))=O(N^-1/3) in Hilbert norm, including all pair creation outside the initially occupied mode (no vacuum or single-mode truncation). Consequently
```
||(K_S+e) phi_N|| ≤ C0
```
for all sufficiently large N. The asymptotic C0 can be chosen independently of the fixed e since its terms in theta_n and its finite difference are O(e/N) and O(e/N²). All estimates can be uniform on compact nonzero S intervals.

Choose e=4(C0+1) and I=[-e-2(C0+1),-e+2(C0+1)] strictly below zero. For P=P_I the spectral theorem gives ||(1-P)phi_N||²≤1/4; thus ψ_N=P phi_N has norm bounded below and is in the exact original regular physical shell. No assumption that P preserves an individual Fock sector is made.

For any beta<1/3 consider W_beta=(n+1)^(-beta). If W_beta H0 ψ_N exists, exact testing with the finite-support φ_N gives
```
||P phi_N||² = 〈phi_N,ψ_N〉
            = 〈W_beta^(-1) H0^(-1) phi_N, W_beta H0 ψ_N〉.
```
The inverse H0 on the test is well-defined as E_N>0. Its first factor has norm at most C N^(beta-1/3). Hence ||W_beta H0 ψ_N||≥c N^(1/3-beta), or ψ_N is outside that operator domain. After normalizing ψ_N the same lower bound persists. This proves no smaller volume suppression exponent can yield a bounded physical observable on that very same fixed regular negative spectral band. With beta=0 ordinary total free Fock energy is therefore unbounded even with fixed constraint and physical clock frequency range. In full direct integral one may choose these measurable phase/envelope packets over a compact S interval, normalize there, and repeat the same estimate after the positive coarea identification. This is a positive actual state preparation and its sharp scale, not merely a comparison with a hypothetical frozen fibre.

## Scope

This controls exactly the original scheme-A interacting all-mode regular group-averaged physical sector and exhibits a sharp scale of true high occupation at large volume there. It does not close asymptotic completeness of both volume channels, the degenerate D=0 rigging threshold, or the full noncompact scheme-B problem. It neither equates the transverse relational clock with volume nor attributes the high occupation to a particular cosmological initial state.

The companion SchemeAGowdyPhysicalEnergyLocalization.lean checks the eikonal real/imaginary cancellations, nonconstant-envelope residual identity, cube-root scaling, shell algebra and elementary graph/spectral inequalities. All infinite operator, graph-domain, spectral and physical claims above are analytic, not claimed as complete Lean verification.
