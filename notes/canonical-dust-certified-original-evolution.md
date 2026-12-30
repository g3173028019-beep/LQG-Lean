[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual finite-matrix a posteriori certification of original physical free evolution and common form-domain resolvent preparation, with no unproved simultaneous form core

The preceding two-sided actual original aggregate resolvent enclosure furnished finite bounds on true regular low-spectrum overlap. Its gap gives more than an expectation in a finite block: it rigorously bounds the *whole Hilbert-space norm and original joint form error* of a concrete finite matrix resolvent preparation. From this one obtains a direct finite, a posteriori certificate of the actual original unrestricted physical positive clock unitary on a specified initial finite spin vector over a fixed real proper-time interval, using only positive real resolvents and finite polynomials. The true operator/physical evolution is never replaced by a square spin cap. An inadequate numerical certificate remains inadequate; convergence or efficiency of all finite sections is not asserted without additional core control.

## Full actual form norm error from the two finite positive resolvent bounds

At fixed original physical graph and h use the actual positive self-adjoint K of the previous common form sum, or use either physical original H_G,H_B alone as a positive form sum when certifying its actual physical dynamics. Denote its actual closed form by q_K. The previous result supplies genuine finite upper trial form K_J^up on input P_J and genuine lower finite-rank comparison K_L^lo on the whole Hilbert space. All signed primitive input columns include their true enlarged outputs; all output rows include their true enlarged formal adjoint inputs. In particular the local fractional roots are included in the correct inequality directions, and the natural regular ε>0 weighted master may be included with its original actual output ordering. Let

    B=s(K+s)^(-1),      B_J=s(K_J^up+s I_J)^(-1),
    B_L^lo=s(K_L^lo+s I)^(-1),       s>0.

Extend B_J by zero outside the finite input cap. These are norm ≤1 positive contractions in their specified spaces; B_L^lo is identity off its support. On finite f∈P_J the preceding enclosure gives 〈f,B_J f〉≤〈f,B f〉≤〈f,B_L^lo f〉. Define the exactly computable finite nonnegative gap quadratic form

    g_(J,L)(f)=〈f,(B_L^lo−B_J)f〉≥0   for f∈P_J.

Consider the true resolvent state u_*=B f and the concrete finite trial state u=B_J f. The normalized resolvent source is s f. Its true variational identity on the actual form domain is

    ||(K+s)^(1/2)(u−u_*)||²
      = s〈f,B f〉 − [2s Re〈f,u〉−q_K(u)−s||u||²].

Indeed u_* is the actual represented resolvent in Dom K and all cross terms are the exact form pairings against the true source s f. The finite u also lies in the genuine common form domain. Its exact original q_K(u) is ≤〈u,K_J^up u〉. The same finite resolvent variational identity says its finite trial objective with K_J^up is precisely s〈f,B_J f〉. Hence the actual inequality on the FULL Hilbert space is

    q_K(u−u_*) + s||u−u_*||² ≤ s g_(J,L)(f).             (1)

In particular ||u−u_*||≤sqrt(g_(J,L)(f)), without discarding any true u_* spin tail. If K is the actual common aggregate, every constituent is nonnegative, so the norm error in every original weighted form (both original positive clock half-powers, all actual C,D signed word images, or genuine weighted Z_ε words) is bounded independently by (1), with the stipulated positive coefficients. The actual resolvent u_* lies in the common form domain automatically. Thus a small finite gap certifies more than a bounded-observable state error: the actual common-domain physical positive form error of the trial resolvent vector is controlled on the whole original graph. Normalization can also be paid using the explicit lower bound ||u_*||≥||u||−sqrt(g) whenever the right side is positive. No joint form-core assumption or unknown unbounded operator acting on an unchecked small vector is used.

## Finite polynomial calculus with rigorously bounded error on the true unrestricted original generator

Now K is one chosen genuine physical H_G or H_B (or another actual positive smeared-root physical generator whose nonnegative fixed weights have been specified). The exact physical unitary is U(T)=exp(−i T K/h). Use the same strictly positive s and contractions B,B_J. For any finite input f∈P_J and any monomial degree k≥1, the noncommuting product difference identity gives

    (B^k−B_J^k) f = Σ_(j=0)^(k−1) B^(k−1−j)(B−B_J) B_J^j f.

All B_J^j f are genuine KNOWN finite vectors in the input cap, even though none of the true B^j f is assumed finite. Apply (1) to these source vectors and the norm bound ||B||≤1. The direct whole-state bound is

    ||(B^k−B_J^k) f|| ≤ Σ_(j=0)^(k−1) sqrt(g_(J,L)(B_J^j f)).

For p(x)=Σ_(k=0)^d a_k x^k (possibly complex), this gives an explicit finite error

    E_p = Σ_(k=1)^d |a_k| Σ_(j=0)^(k−1) sqrt(g_(J,L)(B_J^j f)),
    ||[p(B)−p(B_J)]f|| ≤ E_p.                           (2)

Importantly one need not make the resolvent gap small on the ENTIRE input cap including its spin boundary. Its known finite cyclic source list can have far better certificates, so it suffices to evaluate the actual gap matrix on those vectors. The lower finite-output support and formal adjoints can be enlarged independently from the upper input cap. The finite output inverse, the relevant gap quadratic values and coefficient absolute values can be bounded rigorously by finite interval arithmetic with proper error margins. Equality of square truncations and root expressions is not required. This is a finite a posteriori bound using the actual original positive generator, not a chosen finite-dimensional dynamics in place of it.

## Explicit continuous bounded spectral approximation to finite real proper time

Assume normalized finite f. Its true original positive initial energy form q_K(f) is bounded by the finite true upper trial form e=〈f,K_J^up f〉. For a chosen energy cutoff E>0,

    ||1_(E,∞)(K) f|| ≤ sqrt(e/E)

by the actual spectral theorem. No assertion about the total state being supported in a physical finite-spin cap is made. The normalized resolvent coordinate x=s/(K+s) maps energies ≤E into x≥b=s/(s+E)>0. On [b,1] the actual physical unitary is the spectral function

    g_T(x)=exp[−i(T/h) s (1/x−1)].

Extend it constantly by g_T(b) on [0,b], to a continuous function \tilde g_T with absolute value one and uniform Lipschitz bound L_T=|T| s/(h b²). Then the spectral theorem and the original high-energy probability bound give

    ||U(T)f−\tilde g_T(B)f|| ≤ 2 sqrt(e/E).

A completely explicit polynomial option is the Bernstein polynomial of degree d of \tilde g_T,

    p_d(x)=Σ_(k=0)^d \tilde g_T(k/d) binom(d,k) x^k (1−x)^(d−k).

Its global uniform approximation error is ≤ L_T/(2√d): regard the sum as the binomial expectation of \tilde g_T(K_d/d) with K_d∼Bin(d,x); the Lipschitz norm times the expected deviation is bounded by the square root of the variance x(1−x)/d≤1/(4d). This works for the complex phase by the same absolute-value inequality. Its finite coefficients are explicitly calculable, but the Bernstein representation is not itself an asserted efficiently well-conditioned algorithm for large d. Any better verified uniform polynomial approximation can be substituted with its proven uniform error. Converting to finite monomial coefficients and applying (2) supplies the fully rigorous actual physical-time inequality

    || exp(−i T K/h) f − p_d(B_J) f ||
       ≤ 2 sqrt(e/E) + L_T/(2√d) + E_(p_d).              (3)

The vector p_d(B_J)f is a concrete finite trial approximation to the ACTUAL original whole-space positive-root unitary at genuine physical time T; it need not be norm one. The explicit error controls its normalization if desired. For a compact real physical time interval |T|≤T_max the first two bounds use the same E,d and L≤T_max s/(h b²); the polynomial coefficients are continuous explicitly known functions of T and can be bounded uniformly (or the finite list of observed times certified separately). The same interval certificate applies to successive independently specified original positive physical generators by telescoping, if the finite initial trial vectors and their errors are verified at each step, since true full-space unitaries preserve norm. For a genuine bounded geometric observable O the error of the expectation of two normalized states is at most 2||O|| times their norm distance, and the analogous true spectral projection probabilities are controlled. Thus (3) can certify actual finite-time bounded physical geometry or constraint probability transfer without a semiclassical approximation of the generator.

This procedure supplies an explicit stopping/error criterion: choose E,d with the analytic tails small and compute the finite input/output enclosure gap on the actual cyclic source list until the bound in (3) is satisfactory, or report that the available finite matrices did not achieve it. It is not promised that large enough caps achieve any demanded accuracy on all states, since the actual minimal/maximal and joint physical form-core issues remain and the monomial coefficient error can be expensive. It also does not claim that measuring one finite-spin spectrum is measuring the true full physical one. Nevertheless every achieved small bound is a rigorous finite certificate of the real original quantum evolution, independent of any unproved outer-root commutation or simultaneous exact constraint kernel. Combined with (1) it offers both an unbounded genuine original common form-state comparison for resolvent preparations and a bounded full unitary comparison for physical propagation, which the prior eigenvalue-only and strong-limit statements did not supply as a finite test.

**Proof scope:** Lean verifies the exact variational completion and form/norm error separation, constituent form bounds, normalized spectral coordinate cutoff and expectation inequality. The actual closed positive form and finite operator enclosure, true resolvent state error, noncommuting telescoping and genuine physical unitary polynomial spectral certificate are the analytical proof above.
