[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact fixed-cutoff projected generator: late-time factorization and unitarity test

CP13 analytical result on the actual alternative dressed-metric projection of Kamiński, Kolanowski, Lewandowski arXiv:1912.02556 Eq.17–21. Unlike the separate result about the printed Eq.23 lapse, this one directly uses the pre-factorization projection Eq.19 and the cut-off operator the source itself selects. It therefore does not depend on any possible lapse typo. The source explicitly recognizes that at generic states these expectations may be complex and the projected evolution nonunitary, while expecting semiclassical factorization to suppress this. We give the actual physical late-time asymptotics for a normalized class of exact background states, including small low-k perturbations of high-frequency packets. We do not claim a contradiction for a state satisfying the full factorization hypothesis at that late time; rather, we show the hypothesis fails for these cutoff observables.

## Exact projected coefficients and actual domain

Use the same physical epsilon=0 sLQC sector, clock s, smooth rapidly decreasing f(k), f(0)≠0, H_o(k)=h_* k>0, h_*>0, and any fixed finite A>0. Let psi_s denote the exact evolving quantum geometry and F_A(a)=A⁴/(a²+A²)² the source's particular smooth cutoff. This section uses the Schrödinger picture for geometry at clock s, equivalent to the source's Heisenberg picture since H_o commutes its own evolution.

Their Eq.19 chooses Ahat=F_A(a) H_o^(1/2), and the bracketed coefficients of the projected test-field evolution are
```
a_s = <psi_s,F_A(a) H_o^(1/2) psi_s>,
b_s = <psi_s,F_A(a) H_o^(-1/2) psi_s>,
c_s = <psi_s,F_A(a) a⁴ H_o^(-1/2) psi_s>.
```
The last is exactly their stated closure interpretation following Eq.21, rather than assuming the unregulated ordered product is well defined. Since F_A and F_A a⁴ are bounded, and f smooth decaying with physical spectral weight w(k)=8k³/sinh(pi k), H_o^±1/2 psi_s are genuine physical vectors. There is no unresolved domain assumption in these three bracketed quantities. The coefficient ratios in the actual projected generator Eq.19 are b_s/a_s for p_mode² and c_s/a_s for k_mode² Q_mode², times the fixed fiducial factors.

The approximate Eq.21 would factor these brackets as respectively d_A(s) <H_o>^1/2, d_A(s) <H_o>^-1/2, j_A(s) <H_o>^-1/2, with d_A=<F_A>, j_A=<F_A a⁴>. This gives real nonzero fixed kinetic ratio 1/<H_o> and real potential ratio j_A/(d_A <H_o>). We now compute the actual bracketed expectations without this factorization.

## Fractional endpoint asymptotic on actual Bohr volume modes

Reuse the exact quantile formula from slqc-dressed-finite-cutoff-future.md, grounded in the existing formal physical row:
```
rawMode(N,k)=4 k/(pi sqrt(N)) E_v sin(k T_N(v)),
T_N(v)=log coth(v/(4N)), v~exp(-v)dv.
```
The moments E T_N^r≤C_r(1+log(4N))^r are established there directly. Write
```
B_N=4 E T_N/(pi sqrt(N)), b_N=B_N f(0).
```
Then the original physical coefficient before Fourier evolution is b_N k²+O(k³) at k=0. For p in {-1/2,0,1/2} define actual spectral-inserted vector amplitude
```
psi_{p,N}(s)=<N, H_o^p psi_s>
 = h_*^p int_0^infty k^p rawMode(N,k) f(k) exp(i s k) dk.
```
Its threshold is b_N k^(p+2). We prove, with a uniform-in-N bound useful for weighted sums,
```
s^(p+3) psi_{p,N}(s)
 -> h_*^p b_N Gamma(p+3) exp(i pi (p+3)/2),
|s^(p+3) psi_{p,N}(s)|<= C N^-1/2 (1+log(4N))^M
```
for s≥1 and some fixed finite M.

For the details, write
```
rawMode f = (4/(pi sqrt(N))) k² B_N^loc(k),
B_N^loc(k)= f(k) E[T_N int_0^1 cos(k T_N v') dv'].
```
The identity sin(kT)=kT int_0^1 cos(kTv')dv' is exact. B_N^loc is smooth and its derivatives are bounded by products of decaying derivatives of f and moments E T_N^(r+1), with finite logarithmic powers uniformly in N. At zero B_N^loc(0)=f(0) E T_N. Subtract that coefficient times exp(-k) from B_N^loc(k). The difference is O(k) near zero and remains rapidly decaying at infinity with all required derivatives, with constants carrying only fixed powers of log N. The leading fractional integral is exact:
```
int_0^infty k^(p+2) exp(-k) exp(i s k) dk
 = Gamma(p+3)/(1-is)^(p+3).
```
For p=+1/2 the subtracted remainder has threshold O(k^(7/2)) and its fourth derivative is integrable near zero (O(k^-1/2)); all lower endpoint derivatives vanish. Four integrations by parts give O(s^-4)=o(s^-7/2). For p=-1/2 its threshold is O(k^(5/2)), third derivative O(k^-1/2) integrable, giving O(s^-3)=o(s^-5/2). The derivative L¹ constants are bounded by N^-1/2 times fixed logarithmic powers from the T_N estimates at zero and the rapidly decreasing f tails. For p=0 use the previous integer threshold proof. This gives both the claimed complex phase and the uniform bound for all three insertions.

## Actual mixed cutoff correlations

For any positive position weight W_N decaying like a fixed negative power of N, the product of the uniform estimates is summable. Dominated convergence therefore gives
```
s^(6+p) <psi_s, W(a) H_o^p psi_s>
 -> h_*^p Gamma(3) Gamma(p+3) exp(i pi p/2) sum_N W_N |b_N|² .
```
This is an actual correlation of the background quantum state, not the product of two marginal moments. In particular for W=F_A(a), since d_* = Gamma(3)² sum F_A |b_N|²>0 as in the previous note,
```
< F_A H_o^p > ~ d_* (h_*^p Gamma(p+3)/2) exp(i pi p/2) s^(-6-p).
```
All operators here are in the closures and domains specified above. For p=+1/2 the expectation is of order s^-13/2 with limiting phase +pi/4. For p=-1/2 it is order s^-11/2 with limiting phase -pi/4. Relative to d_A(s)~d_* s^-6, one tends to zero as s^-1/2 and the other grows as s^1/2, with nonreal phase. The ordinary marginal H_o moments are constant because H_o generates the clock. Thus the proposed factorization in Eq.21 is not an asymptotically controlled replacement for these cutoff correlations on this actual class of states.

For the potential numerator, F_A(a_N) a_N⁴→A⁴ and its complement W_N=A⁴-F_A a_N⁴=O(N^-2/3), nonnegative. Apply the same mixed-correlation asymptotic to this decaying W_N with p=-1/2. It gives
```
c_s = A⁴ <H_o^-1/2> - <(A⁴-F_A a⁴) H_o^-1/2>
    = A⁴ <H_o^-1/2> + O(s^-11/2),
```
with positive real limiting constant independent of s. This equality uses the actual bounded cutoff numerator, so no illegitimate unbounded positive volume moment occurs.

## Actual projected-generator ratios, not just the printed metric lapse

The first coefficient a_s is nonzero for sufficiently late s by the nonzero leading coefficient. The original kinetic projection ratio is
```
b_s/a_s ~ (Gamma(5/2)/Gamma(7/2)) h_*^-1 exp(-i pi/2) s
        = -i (2/(5 h_*)) s .
```
The potential ratio is
```
c_s/a_s ~ (2 A⁴ <H_o^-1/2> /(d_* h_*^(1/2) Gamma(7/2)))
            exp(-i pi/4) s^(13/2).
```
Both have asymptotic imaginary parts of leading order. A finite-measure time-dependent oscillator Schrödinger generator with these two complex scalar coefficients is not symmetric on its usual common Schwartz oscillator domain (the independent p² and Q² forms have the stated complex coefficients). In particular in the late-time regime the imaginary part is not a small correction relative to the retained kinetic coefficient; that coefficient is predominantly imaginary growing linearly, whereas the Eq.21 factorized ratio is a real constant.

The potential ratio's complex leading term grows as s^(13/2), in contrast to the real s^6 predicted by j_A/(d_A<H_o>) using the previously derived d_A tail. These statements apply to the actual projected expression Eq.19 with its specified multiplier and closure. They do not require using the extra d_A lapse printed in Eq.23.

The source itself describes Eq.19 as a nonunique projected Born–Oppenheimer-like dynamics, acknowledges general lack of symmetry and expects the imaginary terms to disappear with semiclassical factorization. Our result gives a definite mechanism by which a cutoff conditioned on rare low-volume tails selects the threshold k≈0 even when the full state is predominantly high momentum. Its exact cutoff correlations need not behave like the unconditioned H_o expectation. It does not prove that the exact full coupled tensor/background constrained theory has nonunitary evolution.

## Stability qualification and physical scope

For any normalized smooth compact-supported high-momentum packet f_sc away from zero (e.g. supported in a relatively narrow interval around arbitrarily large k), add an arbitrarily small fixed smooth low-k component f_ir with f_ir(0)≠0 and renormalize. The resulting f_eps can be arbitrarily close in physical Hilbert norm and scalar-momentum moments to f_sc: both have finite polynomial H_o moments and the difference tends to zero in each fixed graph norm needed here. The observable expectations of every bounded physical geometry probe remain uniformly close even after unitary clock evolution. Yet for every fixed nonzero epsilon its actual cutoff-conditioned late-time ratios have the asymptotics above. In that sense the late-time factorization is not stable under physically small low-k perturbations of an otherwise high-frequency profile.

This does not establish that the prepared states obey all of the source's chosen semiclassical factorization assumptions at all times; indeed it explicitly falsifies those particular assumptions for the cutoff-conditioned coefficients at late time. There may be useful intermediate time intervals and carefully chosen cutoff/threshold states where the approximation is accurate. The exact full gravity-perturbation Hamiltonian, correlated test field evolution and backreaction remain separate problems. The result is a quantified limitation of one specific published projected prescription, not a declaration that LQC or the full dressed-metric program has no valid phenomenology.
