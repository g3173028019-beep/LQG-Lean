[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Perron-normalized actual cut-zero EPRL channel and persistent shape observable algebra

This is a further positive refinement result for the exact ordinary unbounded CUT-ZERO reflection sector of cut-zero-reflection-infinite-cp-and-resolvent.md. Its genuine transfer Phi on Hilbert-Schmidt half-cap matrices is compact, HS-self-adjoint, completely positive, with actual Kraus maps A_j from every true radial j, not an invented open-system model. In the real separated growing-h curved family rho_C>0 by the true positive path lower. At EACH fixed such h there is therefore a Perron positive eigenoperator Y>=0, ||Y||_2=1, Phi(Y)=rho_C Y. We show that this actual measured-refinement operator has a canonical stationary quantum-channel normal form on the support of Y, even potentially infinite rank; its persistent observable algebra is an honest von Neumann algebra with a stationary normal conditional expectation. No shape tag or interior spin cutoff is required. This is a similarity/ground-state normalization of the actual measured reflected transfer, NOT a claim that raw EPRL or the unprojected T is trace preserving, or that a physical Lorentzian-time continuum equation has been derived.

## 1. The actual positive Perron normalization, including unbounded inverse domain

Let H be the real half-cap Hilbert space (its complexification with physical invariant spaces), P_Y the support projection of Y, H_Y=P_Y H. The positive eigenoperator Y is Hilbert-Schmidt and compact, not assumed faithful on the whole H or invertible with bounded inverse. Every A_j is the actual bounded half transfer previously obtained by the full cut-zero amplitude plus Cauchy argument.

From the exact positive Kraus sum and Perron equality,
    sum_j A_j Y A_j^dagger = rho_C Y ,
where the positive partial sums converge in HS. Consequently each A_j Y A_j^dagger <=rho_C Y. Douglas factorization on the true Hilbert space implies unique bounded transformed operators C_j on H_Y with
    A_j Y^(1/2) = sqrt(rho_C) Y^(1/2) C_j .
They may be extended by zero off H_Y. The range of Y^(1/2) is dense on H_Y, so A_j preserves H_Y by continuity. Each C_j has norm <=1. This is the legitimate meaning of the initially formal expression rho_C^(-1/2) Y^(-1/2) A_j Y^(1/2); no uncontrolled inverse on its kernel or on low eigenvalues has been used.

The finite partial sums satisfy sum_(j<=N) C_j C_j^dagger <= I_(H_Y): sandwich by Y^(1/2) and use the physical finite Kraus order inequality above, then density of the range. The increasing positive sum has strong limit <=I. Sandwich this limit and use the complete equality Phi(Y)=rho_C Y (the previously proved HS Kraus limit); injectivity/dense range on H_Y gives
    sum_j C_j C_j^dagger = I_(H_Y)      strongly.                 (1)
Thus the actual normalized map on bounded shape observables of the Perron support is the NORMAL UNITAL CP map
    E(X) = sum_j C_j X C_j^dagger .
For positive bounded X its sums increase and are bounded by ||X|| I using (1); general bounded X are handled by linearity of four positive parts. Normality follows directly on bounded increasing positive nets by termwise monotone convergence of vector expectations of Kraus sums. Complete positivity follows from the same argument on every finite matrix amplification. The predual map
    E_*(D)=sum_j C_j^dagger D C_j
on trace-class matrices is completely positive and trace preserving. These are obtained from the genuine physical A_j, not chosen Kraus operators to fit some target propagator.

Equivalently define Gamma_Y(X)=Y^(1/2) X Y^(1/2), which really is Hilbert-Schmidt for bounded X since Y^(1/2) is Schatten 4 and HOLDER gives a Schatten 2 product. The actual normalized transfer S_C=Phi/rho_C obeys exactly
    Gamma_Y(E(X)) = S_C(Gamma_Y(X)) .                           (2)
Indeed the finite sums match by the defining C_j identity; on the left a bounded strong operator limit sandwiches to HS convergence by approximating Y^(1/2) in S_4 by finite-rank operators, and on the right the actual Phi Kraus sums converge strongly in HS as previously proved. This verifies the domain and equality for ALL bounded X, not just finite shape labels. Equation (2) is what fixes the physical relationship between the normalized positive transfer and its quantum-channel form. E is not the raw ordinarily vectorized spin amplitude unless the nontrivial Perron similarity is taken into account. No new weights were inserted into the underlying EPRL integrals.

## 2. A genuine stationary density and quantum detailed balance

The positive trace-class density
    D_Y = Y^2,     Tr(D_Y)=||Y||_2^2=1
is faithful on its support H_Y. The actual stationary state omega(X)=Tr(Y^2 X) satisfies
    omega(E X)
      = <Y,Gamma_Y(E X)>HS
      = rho_C^(-1) <Y,Phi(Gamma_Y(X))>HS
      = <Y,Gamma_Y(X)>HS = omega(X),
using the genuine HS self-adjoint transfer and Phi(Y)=rho_C Y. This is the specific normal stationarity inherited from the ordinary radial and tag contractions after Perron normalization, not an assumed equilibrium density.

For bounded observables put
    <X,Z>_Y = Tr(Y X^dagger Y Z)
             = <Gamma_Y(X),Gamma_Y(Z)>HS .
This is positive definite on H_Y (dense support), and exactly the symmetric equilibrium inner product with state density D_Y (its square root is Y). From (2) and HS self-adjointness,
    <X,E Z>_Y = <E X,Z>_Y .
Thus E obeys symmetric/ KMS quantum detailed balance with respect to the ACTUAL Perron density. No unweighted HS detailed balance of E is asserted; the raw physical Phi instead was self-adjoint in the original HS space.

In the eigenbasis Y e_i=y_i e_i with y_i>0 on support, every finite matrix unit in S_2(H_Y) is Gamma_Y of a bounded finite-rank matrix (divide its coefficient by sqrt(y_i y_j) for those finite indices only). Hence the completion in this equilibrium inner product is exactly unitarily S_2(H_Y) via Gamma_Y. Equation (2) extends E to the restriction of the compact self-adjoint normalized S_C on that HS support. That subspace is invariant, as already shown for every A_j; its extension is unitary-equivalent, compact and contractive on this genuine equilibrium L2 space. No implicit extension through the kernel of Y is needed.

## 3. What survives refinement: a persistent observable algebra, not just a vector count

Let F={bounded X on H_Y:E(X)=X}. Since E is normal, unital and CP, F is weak-star closed, adjoint closed and linear. In fact it is a von Neumann ALGEBRA. For X fixed, Kadison's Schwarz inequality gives
    E(X^dagger X) >= X^dagger X,     E(X X^dagger) >= X X^dagger .
The faithful stationary omega has equal values on both sides of each inequality. Thus both positive differences vanish. The ordinary multiplicative-domain argument for a unital CP map now gives, for ALL bounded Z,
    E(X Z)=X E(Z),     E(Z X)=E(Z) X .
Products of fixed observables are fixed. This identifies an actual invariant shape observable algebra for this reflected sector (we have not computed its size or shown it contains nonconstant geometric observables). It is more precise than an assertion that every kinematic shape tag is retained as a dynamical degree of freedom.

At fixed h the normalized transfer is compact, self-adjoint and has eigenvalue 1. The Cesaro averages of E^k, or the adjacent-depth averages (E^k+E^(k+1))/2, converge in equilibrium L2 operator norm to the orthogonal projector onto its unit eigenspace there; the latter kills a possible -1 branch without claiming its absence. The actual bounded-observable Cesaro average is uniformly bounded by ||X|| (each E is unital CP), so every weak-star accumulation point agrees with the unique equilibrium L2 limit under the injective Gamma map (check individual finite matrix entries in the Y eigenbasis). Hence the averages also have a unique bounded-observable weak-star limit E_infty. This is a unital CP projection onto F and preserves omega. The multiplicative-domain identity gives the bimodule property over F for every averaged iterate and its limit. Normality of E_infty follows directly from faithfulness and stationarity: for bounded 0<=X_alpha upward to X, the increasing outputs have supremum Z<=E_infty X with omega(Z)=omega(X)=omega(E_infty X), hence equality. Thus E_infty is the normal equilibrium-preserving conditional expectation onto the actual persistent observable algebra. This is a positive fixed-h refinement limit on the reflected sector even if the original global unmarked transfer has substantial other sectors.

A related exact positive-depth interpolation, if desired, is only a mathematical RANDOM-DEPTH average:
    E_t = exp[t(E-I)] = e^(-t) sum_(k>=0) t^k/k! E^k,   t>=0 .
It is normal, unital CP, omega-stationary and KMS symmetric. By (2) each term is precisely the Perron-normalized actual measured k-band sewing in the same Gamma identification. The generator E-I has actual Kraus form sum_j C_j X C_j^dagger-X, and (1) makes it a legitimate Heisenberg dissipative CP generator. At fixed h it decays in equilibrium L2 to the same conditional expectation, including a negative branch with factor exp(-2t). This is merely a Poisson mixture of true integer depths, NOT an identification of t with proper time or a claimed derivation of a fixed-depth continuum gravity Hamiltonian.

## 4. Relation to growing-h pressure and full unmarked gluing

The separated geometric h family has the actual positive cut-zero comparison rho_C>=c J^-64, with the earlier full rho_h upper. Thus the Perron-normalization is well-defined on every such sector, not just a toy finite-dimensional truncation. All real radial costs and unrestricted 30 internal slice labels of the two halves remain in the underlying Phi; the necessary cut-zero projection at intermediate seams is the one already identified physically. The relative total-spin regulator control and the exact unmarked Schur feedback comparison remain as established before. We make NO claim that the Perron-weighted density Y^2 has a geometric classical limit or that its support contains the complete fixed-area coherent packet family. Faithfulness is only on its actual support. Nor have we proved a common calibration across different h or uniform spectral gaps as h grows. The construction shows a positive stationary quantum transfer normal form and persistent algebra for this genuinely defined measured reflection sector, not a positive full-unmarked quantum gravity or proof of canonical continuum dynamics.

Verification: CutZeroPerronChannel.lean checks the exact algebraic conjugacy-to-iteration implication without identifying the two operators by fiat. All CP, Douglas-domain, stationary-state, KMS, multiplicative-domain and conditional-expectation arguments here are ordinary functional analysis applied to the already established actual noncompact EPRL Kraus map, with explicit infinite-dimensional domains. No unsupported full Lorentz kernel formalization claimed.
