[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full leading original QSD scalar clock: finite-path certificate for positive-frequency true inner-area current

This provides a rigorous sufficient, and exhaustive in the nonzero case, spectral certificate for the actual full normalized leading clock matrix and its genuine occupied-inner-edge square-area contrast. It does not assume invariance of any four-mode Galerkin span. A concrete nonzero full-matrix witness has not yet been calculated; that missing coefficient/evaluation problem is explicit below.

## Actual operator and grade truncation

Use the original Euclidean plus Lorentzian scalar on the regular high-spin coherent trace-monoid graph chart already audited in the fixed-depth and proportional-depth clock packets. The additional selected homogeneous scalar clock and densitization are unchanged: Theta = -2 sqrt(V) H_original_sym sqrt(V). Let L be its leading normalized bounded self-adjoint operator on the full growing actual trace graph with every angular slot retained. Every elementary term changes occupied-arc grade by at most two: the Euclidean E creates/removes one genuine arc, T and T' create/remove two. There are only finitely many allowed old wedges per node, normalized angular amplitudes, and finite operator norm uniform in grade. Thus pick a strict rational M > ||L||. One can obtain such M from the finite original append-word coefficient norms and their adjoints (twice the sum of absolute local coefficient norms, including their finite angular dimensions). No four-mode projections occur in this definition.

Let X be the genuine leading microscopic inner area-square contrast at a fixed real old ray r, not an assigned geometric marker:
    X = 2 F_r · sum_(actual occupied endpoints on r) S_endpoint.
It preserves occupied topology and grade, and has norm <= c n on grade n. On finitely supported true graph/angular states D0, C=[L,X] is bounded: because old angular factors are unchanged by leading append shifts, [X, creation] consists only of the action on the newly created one/two endpoint factors. In particular each E/T/T' contribution gives a finite coefficient norm times at most two spin-1/2 constants; its adjoint has the same bound. The preceding actual inner-area-current packet proves this for the physical endpoint operator. Fix a rigorous rational B >= ||C|| from those finitely many append commutator coefficients. C extends by density to the whole full leading chart. D0 is a core for X's block-diagonal self-adjoint realization (finite graph grade has finite angular dimension).

P_R projects onto ALL allowed actual grades through R, retaining every angular channel. It commutes with X exactly, so
    [P_R L P_R, X_R] = P_R [L,X] P_R,
where X_R=P_R X P_R. This equality is exact, including near the cutoff: no omitted intermediate angular sector or commutator boundary term is needed. The Lean leaf checks the precise compression-product identities from P_R^2=P_R and P_R X=X P_R.

For finite-support normalized u,v whose maximal grades are d_u,d_v, and real polynomial filters p,q of degrees n_p,n_q, choose R >= max(d_u+2 n_p, d_v+2 n_q).
Then p(L)u=p(L_R)u and q(L)v=q(L_R)v, embedded as actual full vectors: each L multiplication advances grade by at most two and all inner paths remain available. Consequently the FULL matrix element
    W= <p(L)u,C q(L)v>
equals EXACTLY
    W_R=<p(L_R)u,[L_R,X_R] q(L_R)v>.
There is no R approximation in this W coefficient once the indicated finite path budget is obeyed. In particular this is fundamentally distinct from taking four arbitrary eigenmodes and diagonalizing only their matrix compression.

## Explicit real polynomial positive-frequency filters and certified error

Take any two strict positive compact intervals I=[a,b], J=[c,d] inside (0,M). Overlap is ALLOWED. Choose smoothness exponent m>=5 and a real piecewise-polynomial bump, with rational a,b, supported on I:
    f(x) = [4 (x-a)(b-x)/(b-a)^2]^m  for a<=x<=b,
    f(x)=0 outside I.
Then 0<=f<=1 and f is C^(m-1) on R, with Lipschitz constant K_f <= 4m/(b-a). Define g similarly for J. The degree-n Bernstein polynomial on [-M,M] is
    x_t=-M+2Mt, z=(x+M)/(2M),
    p_n(x)=sum_(k=0)^n f(x_(k/n)) binom(n,k) z^k (1-z)^(n-k).
All polynomial coefficients are rational for rational endpoints and M. There are no unknown numerical spectral eigenvalues in the filtering coefficients. Since the binomial law has mean nz and variance nz(1-z), for x in [-M,M]
    |p_n(x)-f(x)| <= 2 M K_f E|Bin(n,z)/n-z|
                   <= 2 M K_f sqrt(z(1-z)/n) <= M K_f/sqrt(n).
This is uniform on the complete true L spectrum. The Bernstein weights are nonnegative and sum to 1, so 0<=p_n<=1 on that entire interval. Similarly define q_n for g. Let e_f=M K_f/sqrt(n_p), e_g=M K_g/sqrt(n_q), or any rational upward bounds on these errors. The spectral calculus gives norms <=1 for p_n(L), f(L), q_n(L), g(L).

Consequently for C bounded by B, normalized actual u,v, and true full f,g,
    |<f(L)u,C g(L)v> - W_R| <= B(e_f+e_g).
This follows by replacing one filter at a time; the fact that both approximating polynomials themselves have norm <=1 eliminates a product-of-errors term. The same estimate holds on EVERY all-channel finite depth R' >= R, independently of R'. For exact evaluation of W_R the known finite angular coefficients can be enclosed by rigorous rational intervals; use a lower bound w <= |W_R| accounting for their arithmetic uncertainty. The strict test
    w > B(e_f+e_g)
proves nonzero positive-frequency full gravitational squared-clock current with lower bound w-B(e_f+e_g). The certificate uses only finitely many actual full graph paths, rational polynomial filter coefficients, and a priori norm/interval bounds on true local amplitudes.

## From squared clock to positive-frequency physical square-root current

Let H_+=sqrt(L_+) using the positive part, and E_I,E_J spectral projections. Both I and J are away from zero. In the two positive bands H_I, H_J have lower bounds sqrt(a), sqrt(c) and upper bounds sqrt(b), sqrt(d). Define the bounded filtered physical-clock current block
    C_fg = f(L) C g(L),
    D_fg = integral_0^infinity exp(-t H_I) C_fg exp(-t H_J) dt
on the two band spaces. It is norm convergent, with norm <= ||C_fg||/(sqrt(a)+sqrt(c)), and integration of the exponential derivative gives the exact Sylvester identity
    H_I D_fg + D_fg H_J = C_fg.
The bounded solution is unique by the same exponentially decaying semigroup identity. Thus
    ||D_fg|| >= (w-B(e_f+e_g))/(sqrt(b)+sqrt(d)) > 0.
This is the actual positive square-root clock current, not the naïve replacement [L,X]/(2 sqrt(L)). For finite support u,v, both f(L)u and g(L)v are in Dom X: write the C^(m-1) periodic functions f(M cos θ), g(M cos θ) in their Chebyshev/Fourier series; truncation error O(n^-(m-2)) follows by integration by parts m-1 times. Polynomial approximants have maximal grade d+2n, and dyadic shell norms O(2^(-(m-2)k)); hence the grade-weighted square sum is finite for m>=5. The same argument applies to H_+f(L), H_+g(L) and the band heat factors for any fixed t, since their supports are strictly positive. On such smooth band vectors the algebra [H_+²,X]=H_+[H_+,X]+[H_+,X]H_+ is valid as a sesquilinear form; integration of the decaying heat factors identifies D_fg with f(L)[H_+,X]g(L) in that form. Domain control in the heat identity is polynomial in t times a decaying positive-band exponential (derivative of the band multipliers), so its boundary term vanishes.

The physical implication if the strict finite witness succeeds is that the actual full positive-frequency true inner-area mean need not be stationary. One can take two smooth positively supported preparations with nonzero cross matrix element of the Hermitian current i[H_+,X], vary their relative complex phase, and obtain at least one nonzero initial area-square drift. Actual all-angular finite depth charts with R' >= R inherit the same lower witness, because the compression and filter error hold uniformly. Their true finite-j actual matrices converge at fixed R' under the previous audited regular coherent chart, so a strict margin also persists for sufficiently large finite j at each such fixed R'. This does NOT itself establish the same nonzero uniform at proportional R~j at fixed j-dependent physical time.

The test is complete as a SEMIDECISION for nonzero full positive-frequency C: if P_+ C P_+ ≠ 0, choose a rational compact subinterval of (0,M) with smooth bump f positive on an increasingly large interior interval I; these filtered ranges exhaust the positive spectral support in the sense of density (equivalently approximate compact positive spectral windows). Thus at least one f(L) C g(L) block is nonzero. Finite-support full graph/angular vectors are dense, hence some such u,v have nonzero element. Uniform polynomial convergence and finite grade support ensure the strict certificate eventually succeeds for adequate n_p,n_q and arithmetic precision. Allowing overlapping supports matters: an operator commutator in continuous spectrum can have spectral-diagonal contributions that disjoint bands alone fail to detect. Failure at any finite degree is NOT proof of vanishing.

## What is and is not resolved

This replaces unknown full positive-frequency sign with an exact finite-path criterion and quantitative truncation error using the original full leading L and actual geometric X. One does NOT need to diagonalize the infinite graph operator or trust a small matrix compression. The necessary missing execution is explicit full original Lorentzian angular coefficient evaluation for mixed and vector-vector modes, including all actual directions and orientations, then certified all-path calculation of W_R against the bound. The already verified four-mode witness alone does not establish a nonzero W_R here. It is not claimed that P_+ C P_+ ≠0 now. No expansion of the scalar-clock model, original proper-time GR claim, or general LQG physical-space result is inferred.

**Status:** Lean leaf checks exact grade-preserving cutoff algebra, two-term root-current identity, grade budget and strict certificate margins. The full bounded operator norm, binomial approximation, smooth-vector domain, Sylvester integral and dense exhaustion are analytical proofs based on the previously audited actual leading original append matrix and actual endpoint area contrast. No kernel claim for infinite spectral calculus.
