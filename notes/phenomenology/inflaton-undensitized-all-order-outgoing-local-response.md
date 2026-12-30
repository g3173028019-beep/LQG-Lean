[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual original undensitized massive homogeneous constraint: all-order outgoing lattice modifier and strong local retarded zero-energy response

Use the exact original massive source arXiv:1307.5222v2 Eqs. (39),(41)–(46), the unique self-adjoint undensitized C, and the genuine fixed-vector outgoing/incoming comparison wave operators W_± constructed in inflaton-undensitized-physical-wave-channel.md. The previous first modification cancels the actual long-range mixing (c/(2x))K_y∂_x and gives norm Cook tail O(1/|t|). Here exploit the exact analytic large-volume source rows to construct arbitrary-order modifiers on the same fixed outgoing probes. The original physical wave operators do not change. This yields superpolynomial escape from any fixed original volume, including its scalar graph norms, and a genuine smooth local **one-sided** resolvent response at zero energy. It avoids inferring continuity of the true two-sided local zero-shell kernel from almost-everywhere smooth scalar fibres; the latter remains separate.

## 1. Actual all-order large-volume row expansion

Recall x=√n, D_n scalar unitary y=√(V_n)φ, central point weight w_n=(2√n)^−1/2, c=a/V_* and H_y=p_y²+m²y². For smooth reference f(x,y) define the actual point-sample map I_pt f at the original n by w_n D_n f(√n,·). It is used only on smooth rapidly decaying reference profiles; boundedness as an arbitrary L² sampling map is not assumed. The previously established exact row has upper/lower hopping c(n±1/2)(1+O(n^-2)), diagonal −2cn+O(n^-1), and scalar diagonal B_n V_n H_y with B_n V_n=1+O(n^-2), where B_n is the actual source inverse volume. Neighbor profiles are shifted by
```
h_±=√(n±1)−√n=x[√(1±x^-2)−1],
σ_±=(1/2)log(1±x^-2),
```
and acted on by exp(σ_±K_y), K_y=y∂_y+1/2. All geometry coefficients after extracting the central w_n have genuine asymptotic expansions in 1/x to any prescribed finite order, from their exact square roots and B_n difference-of-cube-roots formula. In particular B_n and its shifted values use convergent analytic expansions in x^-2 for sufficiently large x, with the known overall power from B_n~V_*^-1 n^-1. No nonanalytic tail has been discarded.

For finite scalar oscillator level reference profiles and their x derivatives, expand the actual shifted/dilated profile by finite Taylor of exp(h_±∂_x) exp(σ_±K_y). The coefficients are scalar differential polynomials in ∂_x and K_y. Uniform Taylor remainders in any given finite scalar oscillator graph follow by the ordinary derivative-integral remainder and the explicit dilation graph comparability on small σ. Multiplication by the actual polynomial-in-x row amplitudes costs at most x², so expanding sufficiently far at each chosen order controls every desired power of 1/x. Terms of powers x² and x cancel in the two neighbor sum and diagonal exactly at their leading orders; the zeroth power is the previously proved J=(c/4)∂_x²+H_y, and the first remaining inverse power is the known actual mixed source term. Thus for each integer N≥1 one has an exact asymptotic row expansion of the point kernel
```
(C I_pt f)_n = w_n D_n [ J f + Σ_(j=1)^N x^-j R_j(∂_x) f + Rem_N(f)](x_n),
R_1=(c/2)K_y ∂_x.
```
Each R_j is a finite polynomial in ∂_x with scalar oscillator-polynomial coefficients (including H_y terms from B_n V_n); their matrix entries in the actual massive oscillator basis have only finitely many diagonals by the ladder formulas. Their coefficients are fixed by the exact original source, not free comparison data. The remainder in any fixed scalar oscillator norm is bounded for x large by
```
C_{N,k} x^(-N-1) Σ_(j≤L_{N,k})
 sup_(|x'−x|≤C/x) ||∂_(x')^j f(x',·)||_(H_y^{K_{N,k}}),
```
with finite orders L,K sufficient from the finite Taylor expansion, same volume weight w_n on the outside. On finitely many original low-volume nodes one uses ordinary finite row bounds, not the 1/x asymptotic expression. This follows directly by expanding the exact source coefficients and true h_±,σ_±, not replacing their row geometry by continuum derivatives at small x.

We use point sampling because this makes the all-order expansion explicit. On outgoing smooth fixed compact momentum packets I_pt and the previous cell-average I differ in Hilbert norm by o(1): in the large-x travel cone each cell size is O(1/x) and their squared point-vs-cell-average error is bounded by a constant times the squared cell length times the local x derivative energy (plus the O(x^-4) relative central weight change); the remaining regions are rapidly nonstationary. Thus they give the same fixed wave operator when their modifiers themselves vanish in norm on the outgoing packet. No new source representation is introduced.

## 2. Original massive oscillator gap and diagonal transport resolve every inverse order

Work on reference vectors finite in actual scalar oscillator levels with smooth compact Fourier momentum support in one sign interval separated from zero. Allow differential/Fourier operators made of finite Laurent polynomials in ∂_x (inverse ∂_x is the true multiplier 1/(ip) on this support) with scalar finite-band oscillator-polynomial coefficients. They preserve compact momentum support, map finite oscillator-level profiles into finite levels, and are smooth in p on these supports.

In the true scalar oscillator write H_y=m(2b†b+1). Its finite normal-ordered polynomial monomial (b†)^r b^s is diagonal iff r=s; otherwise its commutator with H_y is exactly 2m(r−s) times itself. Thus define the diagonal/off-diagonal split throughout this algebra and invert [H_y,·] explicitly on the off-diagonal part, dividing each monomial by its genuine nonzero mass gap. The mass is strictly positive; we do not extend the construction to the massless scalar case. The first R₁=(c/2)K_y∂ is entirely off diagonal, since K_y=(b²−b†²)/2. This is the key source-specific absence of a first-order diagonal long-range phase.

Seek an asymptotic comparison modifier
```
T_N = 1 + Σ_(j=1)^N χ_j(x) x^-j A_j(∂_x),
```
where the common smooth cutoffs can be chosen identical, zero for x≤1 and one for x≥2; A_j in the finite-band Laurent algebra. For the formal large-x equation, compute
```
(J+Σ x^-j R_j) T_N − T_N J .
```
Use [H_y, x^-j A_j]=x^-j[H_y,A_j] and
```
[(c/4)∂_x², x^-j A_j]
 = −(c j/2) x^(-j-1) A_j ∂_x
     + (c j(j+1)/4) x^(-j-2) A_j,
```
since A_j commutes with ∂_x. Composition by any R_m uses the ordinary finite Leibniz rule on x^-j and the finite scalar-operator ordering, with leading x^(-m-j) R_m A_j. No commutation between different scalar coefficient polynomials is presumed.

At order one the equation is R₁+[H_y,A₁]=0. Choose the unique off-diagonal inverse of the gap; equivalently the earlier proven A₁=(c/2)Q_y∂ with Q_y=(b²+b†²)/(8m), [H_y,Q_y]=−K_y. Its diagonal part is initially left free.

Proceed inductively at order m≥2. Suppose all orders <m vanish and off-diagonal part of A_(m−1) has been fixed, its diagonal part still unchosen. Let F_m be the remaining order-m coefficient computed from current chosen data (set that free part and A_m temporarily zero). Adding any diagonal Z to A_(m−1) does not change lower orders, since it commutes with H_y. At order m the change is exactly
```
−(c(m−1)/2) Z ∂_x + R₁ Z.
```
The second term is entirely off-diagonal: the actual mixed R₁ couples levels and Z acts diagonally. Thus the diagonal order-m coefficient can be canceled **without** solving an unbounded zero-gap inverse. Choose the allowed Laurent multiplier
```
(A_(m−1))_diag = [2/(c(m−1))] (F_m)_diag ∂_x^(-1).
```
After this choice the remaining order-m expression F'_m is off diagonal, and choosing (A_m)_off=−ad_(H_y)^−1(F'_m) cancels it by the exact original oscillator gap. Leave (A_m)_diag available for the next step; at the requested final N set it zero. Every step involves finitely many scalar ladder monomials and finitely many p powers/inverse powers, so it is well defined on the actual fixed momentum sign support. This explicitly resolves the diagonal obstruction at higher orders; a naïve iteration using only [H_y,·] would fail on those diagonal terms.

For these T_N the actual row estimate of §1 and the finite Leibniz/Taylor expansion show
```
C I_pt T_N − I_pt T_N J = E_N ,
```
whose local large-x sampled kernel has decay x^(-N-1) with finitely many reference derivatives and scalar graph seminorms applied to the finite Laurent Fourier multipliers of f. One can see this by applying §1 to each x^-j A_j f, expanding its x derivatives, and collecting all coefficients through N using the recursion above; the remaining rows carry an inverse power at least N+1. Terms differentiating the smooth cutoff are supported only at fixed bounded x, where the same ordinary finite source row action applies. This is an actual finite-order identity with controlled remainder for each fixed N; it does not assert convergence of an infinite symbolic sum or an exact pseudodifferential diagonalization.

## 3. Same true wave operator and arbitrary-order actual propagation estimate

For a fixed reference u in the actual W_+ test class (finite oscillator levels, p<0 compact smooth support away zero), the free reference wave e^(-itJ)u goes to x≈v t, v∈[v_min,v_max]⊂(0,∞) as t→+∞. Every allowed finite Laurent momentum multiplier above is smooth on its fixed compact support, so the same direct oscillatory-integral estimates as in the previous Cook proof hold: O(t^-1/2) on a slightly enlarged travel cone, arbitrarily rapid decay with all fixed derivatives away from it. This applies to finite oscillator graph vectors after applying A_j and all R_j. Hence
```
||E_N e^(-itJ)u|| ≤ C_(N,u) t^(-N-1),   t≥1.
```
Indeed square sum in the cone has x mesh ∼1/(2x) and weight w_n²=1/(2x), so the cone length O(t) times pointwise t^-1 gives O(1), then the actual x^-2(N+1) squared remainder gives the rate; off-cone polynomial rows are dominated by sufficiently rapid nonstationary estimates. All sampled states at each fixed time and their finite source powers are legitimate domain vectors by rapid n-tail decay with finite scalar seminorms, as in the earlier exact homogeneous core proof.

Each I_pt T_N e^(-itJ)u differs from the previous first-order sampled modifier by o(1) in true Hilbert norm on those same packets. This follows from the previous point/cell averaging comparison and O(t^-j) decay of each higher correction on the travel cone, off-cone negligible. Consequently its Cook limit is the **same actual fixed-source W_+**, not a newly chosen different asymptotic wave operator. Integrating the improved actual remainder along t→∞ gives
```
||e^(-itC)W_+u − I_pt T_N e^(-itJ)u|| ≤ C_(N,u) t^-N .
```
The source wave operator and physical raw zero pairings already established are therefore unchanged while the outgoing comparison is now available to arbitrary inverse power.

More strongly the difference satisfies arbitrarily high fixed source graph norms with any target power, by potentially increasing N. To see this rigorously, apply a fixed number ℓ of actual C rows to E_N e^(-itJ)u. Each finite-band original row has coefficients at most O(x²), including scalar differential factors controlled by an appropriately larger finite oscillator graph. At neighboring n the x coordinates differ by O(1/x), so the same local remainder estimate yields the crude sufficient bound
```
||C^ℓ E_N e^(-itJ)u|| ≤ C_(N,u,ℓ)t^(-N-1+2ℓ)
```
for fixed ℓ, with off-cone rapid bounds chosen to absorb these finitely many powers. The true sampled vectors are in these graph domains by the source polynomial growth and their rapid fixed-time n tails. The exact telescoping identity on this dense test space is
```
C^j I_pt T_N − I_pt T_N J^j = Σ_(ℓ=0)^(j-1) C^ℓ E_N J^(j-1-ℓ).
```
Actual W_+ intertwines C^j with J^j on our reference spectral tests; apply the improved Cook estimate to J^j u and combine with the telescoping bound. Therefore for any specified finite q,M one can choose N sufficiently large (e.g. N≥M+2q+1) that
```
Σ_(j≤q) || C^j [e^(-itC)W_+u−I_pt T_N e^(-itJ)u] || = O(t^-M).
```
No universal high-order expansion uniform across arbitrary oscillator level/momentum or an all-order norm statement on arbitrary H is claimed. The true incoming W_- has the corresponding result for t→−∞ and p>0.

## 4. Arbitrarily rapid true fixed-volume scalar readout

Let E_n be extraction of the original fixed volume row n, with its ordinary original scalar coordinate (D_n a fixed unitary there). The exact homogeneous undensitized row proved earlier has scalar onsite harmonic O_n and bounded neighbor coefficients. For any fixed n and integer k, the same local graph smoothing argument from the actual spectral initial dictionary extends from energy band vectors to the source graph powers:
```
||E_n F||_(H_osc^(2k)) ≤ C_(n,k) Σ_(j≤k) ||C^j F||,  F∈D(C^k).
```
Proof by induction: k=0 trivial. On D(C) test the true row and use self-adjoint onsite O_n to obtain the local row. After shift O_n+d_n≥1 at this fixed n, its inverse improves two scalar oscillator orders. The exact row for F∈D(C^(k+1)) expresses (O_n+d_n)E_n F using E_n C F, the neighboring fixed volume slices of F, and d_n E_n F. The induction hypothesis bounds these in H_osc^(2k) by the stated finite source powers. Consequently E_n F has the stronger oscillator graph and the inequality. This does not require globally polynomial moments in volume.

For the original fixed outgoing probe W_+u, choose the modifier order N large enough for this graph bound and any desired M. At any fixed n the sampled free modified profile itself decays faster than any inverse time power in every scalar graph because it is far outside the positive-velocity travel cone; the finite multipliers and D_n are harmless there. Combine the actual graph propagation estimate with the local graph smoothing:
```
||E_n e^(-itC) W_+u||_(H_osc^(2k)) ≤ C_(n,k,M,u)(1+t)^(-M),  t≥0,
```
for every integer k,M. At bounded t the same local graph inequality for true W_+ spectral probes controls the norm; no singularity at t=0. This is a real statement about fixed original Hilbert probes and every fixed actual finite volume scalar readout. The speed of outgoing physical large-volume escape is not merely an approximate sample assertion. The result is one-sided in lapse time: for W_- the proof yields t≤0 instead.

## 5. Strong local zero-energy retarded Green response on the true wave channel

For a genuine fixed outgoing smooth probe W_+u (its reference spectral support may include the actual simple zero-energy roots), define at each original n and real E
```
F_n^ret(E;u)= i∫_0^∞ e^(it E) E_n e^(-itC) W_+u dt .
```
The previous arbitrary-order local decay proves absolute Bochner integration in every fixed original scalar oscillator graph norm, and allows differentiating with respect to E any finite number of times, inserting (it)^j. In particular F_n^ret is C∞ as an actual scalar Hilbert/Schwartz-valued energy function. For η>0 the genuine self-adjoint resolvent identity (Laplace transform of its unitary group) gives
```
E_n (C−E−iη)^−1 W_+u
   = i∫_0^∞ e^(itE−ηt) E_n e^(-itC) W_+u dt .
```
For any fixed graph order k and E derivative order j, the difference from F_n^ret and its derivative is O_{n,k,j,u}(η), uniformly for E on real compact sets (indeed the bound uses |e^(-ηt)−1|≤ηt and the same integrable time moments). Thus the original local retarded resolvent has a strong smooth boundary at all those energies, specifically the actual constraint zero, on these fixed source wave probes. This is a concrete local driven zero-energy response of the original C, not a formal comparison resolvent or a moving large-volume probe.

Passing η→0 in the actual finite volume row of (C−E−iη)^−1 W_+u is now justified in every fixed scalar graph, including those required by O_n and adjacent slices. The actual response solves
```
t_n F_(n+1)^ret + t_(n-1)F_(n-1)^ret +(O_n−E) F_n^ret
      = E_n W_+u
```
with the true row coefficients t_n,O_n, missing lower term at the true first-volume boundary. The extra iη F_n vanishes in the local row. Thus finite-volume scalar observables/readouts can be applied to this genuine smooth retarded response at zero without fitting arbitrary initial data or asserting an instantaneous scalar clock. For W_- one obtains the analogous advanced boundary by integrating backwards in t.

If a fixed actual probe were known to belong to both W_+ and W_- ranges with smooth compact reference momentum amplitudes, these two one-sided arbitrary-decay results would together yield a smooth two-sided local zero spectral kernel on that probe by Fourier inversion and permit direct comparison of the actual physical initial slice. Such two-sided membership/smoothness of the wave ranges, or an independent advanced estimate for a W_+ smooth probe, is **not** proved here. The previously established raw positive zero pairing of fixed W-channel probes remains exact by spectral intertwining, but its ordinary local initial-volume zero kernel and full initial-volume norm identification are not inferred merely from one retarded boundary value or an almost-everywhere density.

## Scope

The exact original undensitized massive source now has a recursively constructible arbitrary-order outgoing lattice modifier (true neighbor dilation and oscillator gap retained), superpolynomial fixed-volume scalar escape in every fixed graph norm of the same actual physical wave channel, and a strong smooth local **retarded** true zero-energy Green response with explicit regulator error and original driven volume recurrence. No new scattering extension or physical vacuum choice. Scattering completeness, relation of incoming/outgoing ranges, the needed other-side control for ordinary local zero density, equivalence to the original volume-initial-data physical norm and the full noncommuting inhomogeneous constraint remain open. Lean checks source mixed/diagonal coefficient cancellation, oscillator gap and finite commutator telescoping; the all-order actual row estimates, propagation and resolvent boundaries are analytic.
