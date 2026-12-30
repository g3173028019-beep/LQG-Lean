[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual massive hybrid tensor state on the maximal infrared-finite physical Weyl algebra, and genuine enhancement at the realized zero resonance

The earlier full genuine massive hybrid tensor propagation established its actual ultraviolet and infrared Bogoliubov coefficients, and the existence of at least one finite-positive-mass kinetic-bounce background with true L² zero resonance C_h=0. The finite three-dimensional continuum particle/produced-energy spectral integrals at that background are integrals per unit spatial volume, not by themselves a proof that the unregulated local metric field has an infrared-finite vacuum covariance. Here construct precisely the physical infrared-safe canonical observables and their true quasifree states on the noncompact continuum Fourier version of the original spatially flat linear tensor model. Compare the input and output algebras by the actual finite-time source transfer. This provides a positive physical state construction for all admissible smearings and identifies the actual gain at the realized resonance.

## 1. True physical-area mode and exact infrared covariance coefficient

At any regular finite conformal slice η of the genuine massive background, the actual hybrid tensor canonical variable μ has h=μ/a and p=a μ'−a' μ, true canonical physical-area pair. The prior matched actual Jost theorem gives the following for the left positive normalized mode, after an irrelevant unit phase:
```
k^(3/2) (h_L(k),p_L(k))
 = i/(√2 α_L) [(h_L^0,p_L^0)+O(k²)],
(h_L^0,p_L^0)=(d_L/a, a d'_L−a'd_L),
```
where d_L is the real actual threshold decaying-end solution, α_L>0 the true dust-scale asymptotic normalization. The derivative-in-energy part of the earlier proof gives this remainder on every fixed compact η interval, including the component with derivative/p; the displayed O(k²) is not assumed merely from pointwise convergence. The source real solution vector (h_L^0,p_L^0) is nonzero at every finite slice by uniqueness. A right positive normalized mode has the corresponding formula with the true right zero vector and α_R, with its own irrelevant phase.

Use the actual spatial spin-two TT polarization sum on R³: for n=k/|k| choose any pair of real orthonormal transverse-traceless polarization tensors e_A(n), A=1,2; all statements below depend only on the invariant TT projector Π(n), whose range has rank two. Choose real Schwartz symmetric tensor test pairs (F,G) for the physical canonical observable ∫(F·h+G·p)d³x, using the unitary Fourier convention. We may quotient by tests with zero TT projection at every nonzero k. Write
```
M_L=h_L^0 F̂(0)+p_L^0 Ĝ(0)
```
as a constant symmetric spatial matrix. Its regulated incoming-vacuum variance is
```
V_L(ε;F,G)=∑_A∫_(|k|≥ε) | e_A(n)·[F̂(k) h_L(k)+Ĝ(k) p_L(k)] |² d³k .
```
This is the actual conventional left vacuum restricted to the genuine finite Fourier mode dynamics. Uniformly over directions, the smooth transforms differ from their zero values by O(k), while the exact rephased scaled mode pair differs from the real zero pair by O(k²). Thus its radial infrared leading term is k^-1/(2α_L²) times the angular squared norm of Π(n)M_L, with integrable remainder.

For a constant symmetric matrix M, the exact angular average is
```
∫_(S²) ||Π(n) M||² dΩ = (8π/5) ||M^TF||² .
```
Indeed Π annihilates scalar trace matrices and is an orthogonal rank-two projection on the five-dimensional real tracefree symmetric representation. Its rotational average acts as a scalar on that irreducible spin-two representation, and its trace is 2, hence the averaged action is 2/5 times identity. This uses the actual two TT polarizations, not a scalar multiplicity approximation. Therefore
```
V_L(ε;F,G) = (4π/(5α_L²)) ||M_L^TF||² log(1/ε)+O(1).
```
The constant logarithmic length unit affects only the finite remainder. Right vacuum has the identical formula with L→R. The ultraviolet end of each smeared variance is finite: for fixed finite η the genuine Jost β integral estimates give |μ|=O(k^-1/2), |μ'|=O(k^1/2) for large k, and Schwartz smearing dominates both. The only new issue is exactly the displayed infrared coefficient.

In particular ordinary unsmeared field or shear readouts with nonzero appropriate zero spatial moment need not have finite covariance in the continuum even at the realized resonance. An observable with vanishing transverse-traceless zero-moment combination does have finite variance: its projected leading mode factor cancels, leaving O(k) in the normalized k^(3/2) amplitude, thus an integrable O(k) radial variance. This is an exact necessary and sufficient criterion for these test functions, valid at a scalar/tensor turning slice alike, not just an estimate on the produced in/out number spectrum.

## 2. Maximal canonical infrared-safe algebra and actual positive state

Define the physical incoming safe test space at a slice by
```
E_L(η) = {(F,G): [h_L^0(η) F̂(0)+p_L^0(η) Ĝ(0)]^TF=0},
```
modulo the trivial TT test kernel. It is the maximal linear subspace of the specified Schwartz test observables with finite incoming covariance. There is a corresponding E_R. The condition imposes five scalar real zero-moment constraints (the full constant tracefree tensor), and simply includes all spatially differentiated tests with Fourier value zero; it also includes more combinations pairing the two physical canonical readouts so that their true left threshold contribution cancels. No artificial infrared cutoff remains.

The ordinary actual canonical symplectic form on tests is the integral of their cross pairing through the TT projector (up to standard fixed normalization), finite at both ends for Schwartz tests. Restricted to E_L modulo TT kernel it is nondegenerate: if a test is symplectically orthogonal to all in E_L, it is orthogonal in particular to all smooth Fourier tests supported away from k=0. Those are allowed (zero at k=0); they separate both TT test components at every k≠0, so the test belongs to the trivial TT kernel. Thus E_L gives a genuine Weyl algebra, not merely a set of covariance numbers.

The actual incoming physical mode map from E_L into the two-polarization complex one-particle L²(d³k) space is
```
K_L(F,G)_A(k)=e_A(k/|k|)·[F̂(k) h_L(k)+Ĝ(k) p_L(k)] .
```
It is well-defined by the preceding sharp infrared criterion and ultraviolet bound, with its imaginary cross pairing equal (with the conventional factor) to the actual canonical symplectic form thanks to the exact true mode Wronskian. Thus the usual exponential Weyl characteristic exp(−||K_L(F,G)||²/2) defines a positive regular quasifree state on this actual safe algebra (equivalently use the ambient bosonic Fock representation of these one-particle vectors). No existence of a full Fock state for all original unsuppressed Schwartz test moments is being inferred. Indeed for a violating test the cutoff characteristic at nonzero multiple tends to zero and is one at zero, so that cutoff limit cannot be regular on the corresponding one-parameter Weyl group. The maximality assertion here means exactly the finite covariance test space for the specified incoming state, not a prohibition on independently modified infrared states.

## 3. Actual propagation of the algebra and the resonance enhancement

The exact source physical-area mode transfer between any two finite slices is a canonical matrix T_k, smooth in k² near zero (the original ODE depends polynomially on k²), with its actual zero matrix T_0. The real zero vector at the later slice is T_0 times the earlier one. Pull the later test covectors back by T_k^T. Their zero-moment pairing is then exactly invariant because
```
(F,G)·T_0(h_L^0,p_L^0) = (T_0^T(F,G))·(h_L^0,p_L^0).
```
Consequently E_L is the actual transported admissible algebra, not a fresh cutoff condition at every clock. The TT projector commutes with this scalar-in-polarization transfer; smoothness near k=0 ensures the zero Fourier values are preserved as asserted. On finite intervals smooth ordinary wave propagation with polynomial momentum growth (and its derivatives, by Volterra differentiation) preserves the rapidly decreasing test class; equivalently work with test functions of compact Fourier support plus their natural Schwartz limits in the displayed covariance. This comparison uses the real signed threshold direction of the original full tensor equation.

At the true zero-mode resonance realized in the previous mass existence theorem, d_R is a nonzero real multiple of d_L by the zero Wronskian; hence their actual zero vectors on **every** finite slice are proportional. Therefore E_L=E_R exactly. Both true conventional endpoint vacuum states exist as positive regular quasifree states on the same actual maximal infrared-safe transported canonical algebra. Independently the comparative produced particle and conformal-energy density integrals are finite at this realized background, by β~k^-1 in the infrared and β=O(k^-9/4) in the ultraviolet. Thus the resonance simultaneously gives a maximal common physically admissible field algebra and finite comparative spectral densities, not merely a cancellation in one integral.

By contrast, if C_h≠0, the two actual zero vectors are linearly independent (their true Wronskian is nonzero). The common safe space then requires F̂(0)^TF=Ĝ(0)^TF=0 separately: solve the genuine two-by-two equations for each tracefree symmetric component. This is strictly smaller than either state's own maximal finite variance space. The resonance is an actual improvement in the continuum field-state comparison, while neither resonance nor nonresonance removes the generic single-state logarithmic covariance issue on completely unrestricted local smearing. On a compact spatial torus with the homogeneous perturbative tensor mode omitted there is no positive-momentum infrared accumulation and this additional continuum choice is unnecessary.

Finally finite comparative spectral integrals on R³ are per-volume mode densities; a translation-invariant nonzero continuum Bogoliubov multiplication kernel need not be Hilbert–Schmidt as a global operator on L²(R³) in infinite spatial volume. No global noncompact Fock-unitary implementation is claimed here from those finite densities. The earlier compact-torus Fock unitarity theorem remains valid. The present positive regular states are on the specified genuine continuum canonical algebra of infrared-finite tests, using the true original Jost solutions with no alteration of their dynamics.

Lean checks the genuine canonical zero-vector/observable pairing transport, independent and proportional threshold annihilator algebra, angular-average coefficient arithmetic and physical-area Wronskian. The TT angular integration, sharp covariance analysis and actual positive Weyl representation are analytical proofs above.
