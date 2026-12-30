[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual undensitized massive LQC: simultaneous physical zero-shell resolution and large-volume lapse clock measurement

The original undensitized massive homogeneous constraint C has its unique self-adjoint closure, actual massive rescaled scalar oscillator channels and genuine fixed-vector wave isometries W_±. The earlier theorem yields original ordinary zero spectral rigging and the actual large-volume velocity when the long-clock limit is taken at a *fixed* spectral packet, and then the shell width is narrowed. Here prove a concrete **joint** clock/shell-resolution estimate from the same exact source mixed-dilation compensation. This controls normalized actual near-zero states prepared by a fixed physical probe, while the clock duration increases as the energy width tends to zero. It is not a new clock quantization or an assumed factorization of the original inter-volume scalar coupling.

## 1. Actual near-zero packets from one physical channel

Use the outgoing W_+ branch p<0, c=a/V_*, reference energy E=E_k−c p²/4, E_k=m(2k+1), p_k(E)=−2√((E_k−E)/c), j_k(E)=√[c(E_k−E)]. Fix finitely many actual scalar oscillator levels S and a unit vector v=(v_k) supported on S. As in the previous exact spectral probe representation define U=W_+ F^-1, with reference unitary F u(E)_k=û_k(p_k(E))/√j_k(E). Choose I about zero strictly below m, a smooth scalar cutoff η(E) supported inside I and equal to one near zero, and the fixed genuine source vector Ψ=U[η(E)v]. Its raw physical zero amplitude is v. For g∈C_c^∞((-1,1)) with ∫|g|²=1 and sufficiently small ε>0, the actual normalized near-zero source packet is exactly
```
Ψ_ε= ε^-1/2 g(C/ε) Ψ
    = U[f_ε(E)], f_ε(E)=ε^-1/2 g(E/ε) v.
```
Thus ||Ψ_ε||=1 and its real constraint energy support is |E|≤ε. In reference momentum variables u_ε=F^-1 f_ε has
```
û_(ε,k)(p)=√j_k(E(p)) ε^-1/2 g(E(p)/ε) v_k
```
on the actual p<0 branch and zero elsewhere. The compact support is away from p=0 for this fixed finite S. On all its support |p−p_k(0)|≤C ε. Direct differentiation and change of variables give, for any fixed integer j,
```
||∂_p^j û_(ε,k)||_1 ≤ C_j |v_k| ε^(1/2−j),
||∂_p^j û_(ε,k)||_2 ≤ C_j |v_k| ε^-j .
```
Indeed smooth Jacobian factors and E'(p) are uniformly nonzero/bounded on these fixed compact momentum neighborhoods, the support has length O(ε), and each differentiation of g costs at most ε^-1. Constants are uniform as ε→0 (for the chosen S, v, g, parameter values). All additional finite scalar oscillator graph norms of the reference packet are uniformly controlled because only finitely many levels are excited.

## 2. Uniform actual Cook comparison

Use the proven source identification I by original cells x_n=√n and scalar dilation D_n, and its mixed-dilation corrected map I_mod=I(1+W), W=(χ(x)/x) B_y ∂_x, with [H_y,B_y]=−(c/2)K_y. The earlier exact row proof gives R=C I_mod−I_mod J, whose original n-row after its cell weight has x^-2 times finitely many scalar graph and local x-derivative suprema for x=√n large, and fixed small-x bounds. This is the true short-range remainder after the required original mixed 1/x term cancellation, not an assumed free source row.

Let u_ε(t)=exp(−itJ)u_ε. There is a positive velocity cone a t≤x≤b t containing all stationary velocities −c p/2 for all sufficiently small ε, with 0<a<b finite. On its complement (enlarge the cone slightly for neighboring actual cells), the genuine quadratic reference phase φ(p)=px+cp²t/4−E_k t has |φ'|≥C(t+|x|), and ∂_pφ'=ct/2. Repeated integration by parts in compact momentum support therefore gives, for all N and each fixed x derivative j or finite scalar graph order, the uniform estimate
```
||∂_x^j u_ε(t,x)||_(H_y^K) ≤ C_(N,j,K) ε^(1/2−N) (t+|x|)^−N
```
outside the cone, t≥1. Explicitly each derivative of 1/φ' also has bound C_l/(t+|x|) because its numerator contains at most t^l and denominator order l+1; the L¹ bounds of section 1 control the differentiated packet. No t^-1/2 stationary approximation is required inside the cone: the exact reference L² norms of every fixed x derivative and scalar graph order are bounded uniformly in t,ε by compact momentum and finite level support.

The interior cone part of the actual weighted remainder thus satisfies ||R u_ε(t)||_cone≤C t^-2, uniformly. To pass from the row local suprema to that estimate, on each mesh interval length l_n~1/x_n with enlarged adjacent interval, use
```
l_n sup ||h||² ≤ C∫_adj ||h||² + C l_n²∫_adj ||h'||².
```
The enlarged intervals have uniformly bounded overlap, and all needed next derivatives of the finite reference packet are L² bounded. The short-range x^-2 bound on the cone gives t^-2. Outside the cone the row bound and the nonstationary supremum estimate above combine into
```
||R u_ε(t)||_outside ≤ C_N ε^(1/2−N)t^-N
```
because the squared source weights times (1+x_n)^-4 are summable, with only finitely many fixed small rows. This includes the correction's compact spatial cutoff. Both estimates refer to actual source rows.

By the actual Cook wave operator construction and unitarity of original source propagation, for T≥1 and N>1,
```
||e^-iTC W_+u_ε−I_mod e^-iTJ u_ε||
 ≤ ∫_T^∞ ||R u_ε(t)|| dt
 ≤ C/T+C_N ε^-1/2 (ε T)^(1−N).
```
The difference I_mod−I on the outgoing reference packet is O(T^-1) on the cone (its explicit modifier is derivative times 1/x), and outside the cone at most C_N ε^(1/2−N)T^-N from the same nonstationary bound and L² integrability of χ/x. Consequently the **unmodified actual cell sample** approximates the actual source state with the same displayed error. This is a uniform in ε,T comparison, unlike Cook convergence for one fixed packet.

For the measurement comparison, I* is the exact isometric embedding of the actual source into cell-constant reference functions after its actual scalar dilation; I*I is the orthogonal cell-averaging projector on the positive half-line. The sample error ||I*I u_ε(T)−u_ε(T)||≤C/T+C_N(εT)^(1/2−N): on the enlarged cone the mesh ≤C/T and usual cell averaging error is bounded by mesh times the L² x derivative; outside, including inaccessible negative x, the square integral of the nonstationary estimate is bounded by C_N ε^(1−2N)T^(1−2N). Boundary cells are dealt with by enlarging the cone. Thus the embedded true original state differs from the full reference packet by at most
```
δ_(ε,T) = C/T + C_N ε^-1/2(εT)^(1−N)+C_N(εT)^(1/2−N).
```
All quantities are in the Hilbert norms of actual or isometric reference states. No exchange of two unquantified limits is used.

## 3. True clock-speed and scalar-level joint readout

The reference j=k wave has exact Heisenberg x(t)=x−(c/2)p t because J=E_k−c p²/4. Put v_k^0=√(cE_k). Then
```
||(x/T−v_k^0) u_(ε,k)(T)||
 ≤ C_k |v_k| [ε+(ε T)^−1].
```
The velocity error follows from |p−p_k(0)|≤Cε, and the initial position contribution from ||x u_(ε,k)||=||∂_p û_(ε,k)||≤C ε^-1 |v_k|. More intrinsically the exact finite-energy relation is (−cp/2)²=c(E_k−E). This establishes the finite-resolution/reference clock localization, including the actual inverse-width term. It is not a deterministic zero mode at finite lapse time.

In the original source the joint actual geometric/oscillator measurement is x_n/T and the harmonic level of y=√V_n φ; its spectral projections commute since the scalar oscillator at each fixed n is restored by the true D_n. Under I* this is exactly multiplicative x_n/T on each cell and the standard harmonic basis. The cell value differs from x/T by at most C/T uniformly. Consequently for any bounded function h(s,k) with ||h||∞≤1 and uniformly Lipschitz s dependence with constant L, the actual expectation in e^-iTC Ψ_ε obeys
```
|⟨h(x_n/T,k)⟩_actual − ∑_(k∈S)|v_k|² h(v_k^0,k)|
 ≤ 2 δ_(ε,T) + C L [T^-1+ε+(εT)^−1].
```
The norm comparison costs at most twice the state-vector error for bounded effects, the cell approximation costs L/T, and exact reference RMS bounds imply the Lipschitz comparison. This is a quantitative joint physical readout for arbitrary such bounded detector resolution. Similarly a probability event |x_n/T−v_k^0|>d or k∉S has upper bound 2δ_(ε,T)+C d^-2[ε+(εT)^−1]² for T large enough that the cell error is <d/2, by the original/reference projection comparison and Chebyshev. Nothing here asserts bounded errors for unbounded velocity moments of the original state from mere norm convergence.

In particular choose T(ε)≥ε^(-1−a), any fixed a>0. Then choose N>1+1/(2a), so ε^-1/2(εT)^(1−N)→0; all other errors vanish. The actual normalized zero-shell-filtered states therefore have a simultaneous operational limit with physical joint velocities v_k^0 and probabilities |v_k|². Their zero-shell profile is precisely the fixed physical u(0)=v by construction. This gives the original asymptotic quantity x/τ a concrete spectral-resolution duration guarantee, not just a sequential limit.

The same simultaneous **bounded-detector convergence** in fact extends to every vector v in the full selected physical ell² zero-shell fibre, although not with a single state-independent rate. For arbitrary v take its truncation v_M onto the first M true oscillator levels. Both the normalized shell preparation map v↦ε^-1/2 g(C/ε) U[ηv] and exact source evolution are isometries, so replacing v by v_M changes the actual (potentially unnormalized truncated) vector by ||v−v_M||, independently of ε,T. The bounded-detector expectation error is at most 2||h||∞||v−v_M|| for unit v; the limiting reference mixture changes by at most ||h||∞∑_{k>M}|v_k|². At any prescribed simultaneous path T≥ε^(-1−a) apply the finite-level result first for fixed M, then let M tend to infinity. This proves the full countable-channel limit for every bounded detector continuous in the velocity argument (uniform Lipschitz is sufficient; bounded continuous per level follows by approximating on each fixed finite set of velocities). It does not yield a state-independent quantitative rate or uncontrolled unbounded speed moments at infinite scalar level.

The argument is unchanged for τ negative on the actual W_- incoming branch with |τ| and p>0. It does not assert that τ is effective proper time or that all states outside the proved wave ranges are captured; the inverse-width time estimate also does not establish a necessary minimum duration for the full interacting source in a different preparation. Direct rates concern fixed finite-level smooth zero-shell amplitudes, uniform only over the chosen finite support. Extending uniform estimates to infinitely many growing oscillator levels or proving both wave ranges complete remains separate.

Lean checks finite true dispersion/velocity readout, quadratic reference phase and cell/normalization algebra; uniform derivative/nonstationary bounds, exact source Cook comparison and joint spectral probability estimates are analytical.
