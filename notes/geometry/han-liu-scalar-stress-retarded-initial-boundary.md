[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine gravitational response of finite-energy scalar states: retarded initial-surface obstruction and a positive continuity domain

The established normal finite-energy scalar sector of the original Han–Liu signed theory has finite reference-subtracted stress as a spacetime distribution and weak conservation. We now distinguish that from driving actual Einstein tensor geometry from a sharp material initial surface. For general finite-energy coherent scalar states the retarded response need not be continuous: an explicit positive normalized two-mode-squeezed matter state has finite energy and conserved interior stress, but from identical initial gravity data its true second-order TT material-face response diverges in the resolved limit. The divergence is a genuine initial-boundary term of the retarded Einstein operator, not a new UV divergence of the smooth interior scalar stress. We also give a substantial sufficient positive domain (including arbitrary number-conserving finite-energy states and more regular anomalous states) on which the actual gravity response exists uniformly in clock time. This locates an additional continuum backreaction gap precisely, without incorrectly assuming that conserved spacetime stress alone solves all initial-value constraints.

## 1. Original source and actual geometry-response functional

Use original Han–Liu [arXiv:2101.07659v1](https://arxiv.org/abs/2101.07659v1) gravity + real massless scalar + Gaussian-reference-dust quantization (2.34),(2.55),(2.63),(2.65)–(2.68), Appendix A. Its genuine physical Gauss-invariant gravity tensor scalar Schrödinger Hilbert and symmetrized SIGNED total constraint generator with the specified SA extension are used. Choose forward dust time corresponding to signed C, strictly regular homogeneous flat expanding gravity center with positive dust density and volume, Lambda=0, and zero extra scalar/momentum center. This is not earlier positive fourth-root HLL. Use actual localized common gravitational packets at the initial data for every scalar comparison. At fixed finite resolved mode set actual h→0 followed by μ→0 nonlinear Hessian/parameter-jet transfer of the signed physical source gives the continuum true coupled second-order gravitational and scalar diagnostic differences, as in han-liu-scalar-local-tensor-constraint-propagation.md. Exact Gauss and source total unitary are respected. This also applies to centered finite-dimensional Gaussian squeezes with a fixed positive covariance (their regular Schwartz envelopes have all finite moments). The new final cutoff here concerns the increasing number of scalar modes. It follows those fixed graph limits; no uniform fixed-Planck interaction estimate is asserted.

Use continuum normalized nonzero complex scalar labels q=2pi n (travelling annihilator basis of the same independent real modes) and exact reference dust mode
    w_q(t)=F_|q|(eta)/a(t),       F_k=e^(−i k eta)(1−i/(k eta))/sqrt(2k),
    a(eta)=A eta², eta>0, d eta=dt/a.
Thus scalar fluctuation field in units sqrt(h) is
    varphi(t,x)=Σ_q [w_q(t)e^(i q·x)a_q+conjugate(w_q(t))e^(−i q·x)a_q†],
with true physical scalar Wronskian a³(w conjugate(w_t)−w_t conjugate(w))=i. Reference vacuum means these a_q-annihilation modes. Zero mode is kept common and irrelevant. Let ρ be any centered positive normal scalar state; reference-subtracted covariance n_q,gamma_qr,m_qr is as in han-liu-scalar-stress-form-domain-and-normal-state-obstruction.md. Finite initial cutoffs choose actual finite-mode states with reference spectators, all metric packets identical. Their physical scalar energy and metric readouts use the true signed H evolution before making the normalized h difference.

Fix nonzero axial wave vector Qvec=(Q,0,0), with Q positive allowed 2pi integer, material tensor smear b(x)=sqrt(2)cos(Qx). Use true bounded regular AL transverse-face contrast d=2(A_z−A_y)/(A_z+A_y) with μ³Σ b d. Denote its normalized occupied-minus-reference response U_b(t) at finite scalar cutoff. Initial U_b and U_b,t are zero in the smooth continuum response: actual gravity packets identical, and true continuum scalar source C_S depends only on metric, not gravitational momentum, so no direct initial metric velocity term. Scalar center vanishes, so the first gravity perturbation along scalar variation vanishes and the actual second scalar jet of the full coupled Hamilton equations yields the forced LINEAR TT equation at axial Q, irrespective of other scalar/vector metric responses. This is a true projection of the full second-order Einstein–scalar–Gaussian dust dynamics, not an assumption that other modes vanish. The coefficient comes from the actual scalar density derivative with respect to transverse log-metric tensor, whose determinant derivative vanishes:
    U_b,tt+3H U_b,t+Q² U_b/a² = kappa/(2 a²) S_b(t),
    S_b(t)=∫ b(x) < :[(∂_y varphi)^2−(∂_z varphi)^2]:_F >_ρ d³x .
The normalization is fixed by true AL b tensor pair {U,U_t}=kappa/a³ and the exact source scalar term given in the previous local geometry packet. Each fixed cutoff source gives a genuine bounded AL material-readout difference of physical quantum states in the stated order-h transfer.

Let G_Q(eta,xi) be the true dust tensor conformal Green function with zero displacement and unit velocity initial data at xi:
    G_Q(eta,xi)=sin(Qd)/Q + [sin(Qd)−Qd cos(Qd)]/(Q³ eta xi),  d=eta−xi≥0 .
Actual zero initial-data retarded geometry response for fixed cutoff is therefore
    U_b(eta)= kappa/(2 a(eta)) ∫_(eta0)^eta G_Q(eta,xi) a(xi) S_b(xi) d xi .
On short positive conformal interval 0<eta−eta0<pi/(2Q) inside the controlled regular physical neighborhood, G_Q(eta,eta0)>0 and G_Q(eta,eta)=0. The lower limit is the sharp physical initial slice on which the two gravity states were specified identical. That endpoint will matter, even if later geometry readouts are smoothly time-windowed.

## 2. Positive continuity domains

The reference-subtracted stress S_b includes number-preserving and anomalous pair terms. For fixed b Fourier smear nonzero projected number matrix elements have r−q=±Qvec and amplitudes bounded by C sqrt(|q||r|) on the compact regular interval, using exact dust modes. Positivity gives |gamma_qr|≤sqrt(n_q n_r), so the projected number source is absolutely summable uniformly in time whenever scalar reference-energy E_ref=Σ |q| n_q is finite. This is the same ℓ² convolution estimate as the spacetime stress form, here stronger in time because no oscillation estimate is needed for the number sector. Hence ANY normal centered state with m_qr=0 (e.g. state commuting with total number, including arbitrary finite-energy number-sector coherences and mixtures) yields a finite actual resolved TT response from the sharp initial gravity data, with continuous source and retarded geometry evolution. This broad class needs no stronger high-moment condition.

For anomalous terms only q+r=±Qvec contributes to selected b mode. Their time integrand consists of amplitude of order sqrt(|q||r|) times exp(−i (|q|+|r|)xi) and fixed smooth retarded kernel. Actual mode formula, background and finite Q imply one derivative of the envelope has the same bound, uniformly including initial boundary. Integrate by parts once (upper retarded value zero, lower need not be) to get uniform retarded coefficient bound
    |K_qr(eta)| ≤ C sqrt(|q||r|)/(|q|+|r|) ≤ C'.
Here K incorporates kappa, a, b integral and tensor gradient. Observation time derivative has same bound: differentiate smooth G_Q in eta under integral (upper term vanishes before differentiation), then perform same integration by parts with both endpoints now allowed. Thus sufficient positive criterion for actual continuous TT value and first velocity is
    Σ_(q+r=±Qvec) |m_qr| <∞ .
A concrete state condition ensuring this for every fixed Q is Σ_q (1+|q|)^s n_q <∞ with s>3. Indeed |m_qr|≤sqrt((n_q+1)n_r) by positivity, n_q uniformly bounded by finite total number, and Cauchy–Schwarz gives convergence of Σ_r sqrt(n_r) using Σ_r (1+|r|)^(−s)<∞. This supplies a stronger admissible squeezed preparation class. It yields uniform C¹ retarded gravity response (and continuum TT equation as distribution) by absolute summation of actual finite-resolution coefficients; a stronger instantaneous stress condition is needed to claim C² for every such state. Initial values remain zero by uniform convergence. This concerns tested TT material modes, not all nonlinear Einstein constraints.

## 3. Finite-energy normal matter state that defeats sharp initial-surface response

Construct scalar state using genuine independent two-mode squeezes, not impossible covariance or negative norm. Choose disjoint pairs (q,r) with q+r=Qvec. For each sufficiently large positive integer m let
    q=2pi(n_x,m,n_z),    m≤n_x≤2m,   0≤n_z≤floor(m/4),
    r=Qvec−q .
There are c m² such q per m; q_y>0, r_y<0 so pair groups are disjoint (no group's q is any r, and q→r injective). Both |q|,|r| and sum Ω comparable to m. The transverse stress multiplier has definite sign and size
    −q_y r_y+q_z r_z = q_y²−q_z² ≥ c m² .
Actual normalized b smear has ∫ b e^(i(q+r)·x)=1/sqrt(2). These are genuine Fourier components of original massless scalar stress.

For each pair use normalized exact two-mode squeeze
    |S_qr>=sqrt(1−|z_qr|²) Σ_(n≥0) z_qr^n |n_q,n_r>,
    z_qr = i e^(i Ω eta0) m^(-5/2),        Ω=|q|+|r|.
The phase is fixed relative to actual dust F mode coefficients and initial material time. Unused modes stay reference vacuum. Each finite product is a normalized genuine scalar Schrödinger Gaussian state in independent physical factor. The infinite product exists as positive normal vector in F reference Hilbert because Σ_pairs |z|²≤CΣ m² m^(-5)<∞, equivalently reference overlaps converge. Its moments are exactly
    n_q=n_r=|z|²/(1−|z|²),       m_qr=m_rq=z/(1−|z|²),
all off-diagonal number coefficients zero, and other anomalous pairs zero. In particular reference energy satisfies
    E_ref ≤ C Σ_m m² m m^(-5)=C Σ_m m^(-2)<∞ .
Thus it is NOT the earlier ordinary normal vacuum with divergent energy. It belongs to the proven finite-energy normal state stress form domain with conserved interior reference-subtracted stress, and global scalar energy difference is regular (also no q+r=0 anomalous term). It belongs even to the improved analyzer's equivalent reference-energy form domain. Actual physical preparation realizes each finite pair truncation in the true source scalar factor with same normalized gravity packet, and h→0 then μ→0 at fixed pairs yields genuine tensor response. The issue lies only in final growing-mode cutoff for retarded geometry.

For this state number part of nonzero b vanishes, since n diagonal and number-density momentum r−q=0 cannot match ±Qvec. Only selected anomalous coefficients and conjugates contribute. Apart from a positive fixed factor (each distinct pair occurs twice and conjugate adds twice real part), each pair contributes
    Re[m_qr I_qr(eta)],
    I_qr(eta) =
      kappa (q_y²−q_z²)/(2 sqrt(2) a(eta))
      ∫_(eta0)^eta G_Q(eta,xi) a(xi) w_q(xi) w_r(xi) d xi .
This is actual normalized TT source and causal Einstein kernel. Write integrand with prefactor as L_qr(eta,xi) exp(−iΩ xi); explicitly
    L_qr =
      kappa (q_y²−q_z²) G_Q(eta,xi)
      [1−i/(|q|xi)][1−i/(|r|xi)]
       /[4 sqrt(2) a(eta) a(xi) sqrt(|q||r|)] .
At fixed eta>eta0 with G_Q(eta,eta0)>0, uniformly over a compact strictly positive time subinterval inside the controlled interval,
    L_qr(eta,eta)=0,
    L_qr(eta,eta0)
        = positive real coefficient of size Theta(m) multiplied by (1+O(m^−1)).
Its first and second xi derivatives bounded by C m on compact interval (eta0>0, fixed Q, exact amplitudes). Two integrations by parts in exp(−iΩ xi) yield
    I_qr(eta) = −i L_qr(eta,eta0) e^(−iΩ eta0)/Ω + O(1/m) .
Leading term is true LOWER retarded endpoint; upper vanishes since G_Q(eta,eta)=0. Remainder uses second integration of derivative, endpoints and compact duration, since L'_qr,L''_qr are O(m), Ω~m. Chosen z_qr phase exactly aligns this lower endpoint (−i times i =+1) with positive real part. Because L_qr(eta,eta0)/Ω has a strictly positive lower bound on selected cone for eta on stated compact subinterval, large m yield
    Re[m_qr I_qr(eta)] ≥ c m^(-5/2) .
There are c m² terms per shell. The true fixed-cutoff retarded tensor geometry responses therefore satisfy
    U_b^(M)(eta) → +∞    as M→∞ over selected shells,
with lower divergence c Σ_(m≤M) m^(-1/2) and bounded early-shell contribution. Divergence is uniform on any compact strictly positive-time subinterval with G_Q(eta,eta0)>0. Even a nonzero nonnegative smooth LATER observation-time window on such an interval fails to make this physical gravity response finite. Its effective source-time kernel still has nonzero lower boundary. Each finite-cutoff physical signed quantum state is legitimate, actual identical initial gravity data and positive normalized scalar state. This is a domain obstruction to extending genuine order-h TT response to all finite-energy states with fixed metric initial preparation, not an artificial nonpositive source.

## 4. Why weak stress conservation is not contradicted, and what repair is proved

On the open regular time interval interior the state in section 3 has finite reference-subtracted scalar stress as a spacetime distribution and satisfies genuine weak conservation: smooth compact spacetime windows integrate anomalous phases by parts with no endpoints, while finite energy controls number sector. Yet retarded initial-value geometry functional is not such a smooth compact source test: truncation at sharp initial eta0 where retarded weight is nonzero creates boundary term proportional to 1/Ω. That loss of time smoothing is precisely the explicit obstruction. Global material energy conservation, positive Hilbert norm and finite reference energy therefore do not ensure finite actual zero-initial-data gravitational response for arbitrary anomalous states. This matters when extending finite-mode coupled GR recovery to infinite-mode matter without suitable initial state/geometry domain.

A concrete controlled positive repair without changing source H is the stronger anomalous summability criterion of section 2 or broad positive finite-energy number-conserving class. These permit true continuous retarded TT response on regular interval from common gravity initial data, same actual local stress and original quantum evolution. More general repair might involve correlated initial metric/matter dressing absorbing boundary term or an appropriate physical past-history/domain condition instead of sharp identical geometry. We have NOT constructed such dressing and do not assert underlying theory inconsistent. Simply switching source on/off would change physical H and is not an original quantization result here. Divergence is in order-h cutoff removal of one family of actual states with stipulated equal initial gravity after semiclassical/mesh limits; not fixed h and cannot imply physical Planck-scale infinite metric or general impossibility of matter coupling.

The mode sums and response estimates concern smooth homogeneous regular background and tested true tensor harmonic. Full distributional Einstein constraint evolution with arbitrary rough scalar sources and initial geometric correlations, other gravitational sectors and interacting fixed-Planck renormalization remain open. This isolates a real initial-surface backreaction domain and supplies a substantial actual positive class rather than relying on normal Fock/weak stress alone.

HanLiuScalarStressRetardedBoundary.lean kernel-checks selected transverse stress coefficient, opposite-y pair selection, retarded endpoint complex phase algebra and cubic shell count. Actual source Hilbert, exact scalar state positivity/energy, nonlinear finite-mode quantum response transfer, Green estimate, positive domain and sharp boundary obstruction are explicit analytic statements.
