[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The smallest physical volume remembers every on-shell wave on a scalar interval, but very unstably

Here volume means the original discrete n≥1; no momentum or high-volume truncation is substituted. Let J be a fixed bounded scalar-time interval with interior. In the regular U family every state in the calibrated physical K has the [true constraint waveform](lqc-physical-wave-from-true-signed-spectrum.md) V_J x with actual signed spectral approximants. Its **complex amplitude**, measured at just the smallest volume n=1 throughout J, determines the state x uniquely. More generally two neighboring complex volume curves at any site determine the full wave, even without choosing a reflection first. This is noiseless phase-sensitive observability; intensity measurements alone do not supply complex phases. The inverse from the smallest-volume time series in the ordinary L² norm is necessarily severely ill-conditioned.

## The actual recurrence and analytic time traces

Set s=c²>0 and w(t)=q exp(2at) in the unrescaled scalar clock t=φ. For each of the genuine integer volume rows, including n=1 with u₀≡0,

    s n(2n+1) u_{n+1} + s n(2n−1) u_{n−1}
       = 2 u_n'' + 2(2s+w(t)) n² u_n.

Here u_n is the original unnormalized-in-n sequence coefficient, whose Hilbert weight is 1/n. All coefficients coupling adjacent sites are nonzero. A weak Cauchy solution in K⊕K₋₁ has continuous first derivative in each individual site; the row then gives twice differentiability there, and iteration gives all scalar derivatives at every fixed site. Knowing u₁ as a function yields first u₂, then every u_n; in particular u_n needs derivatives of u₁ only through order 2(n−1). More generally either neighbor is recovered from the other one and the center curve by the same true row. Thus any two adjacent complex curves determine the entire weak wave on J, hence its finite Cauchy pair and both soft traces by reversible propagation. The constraint energy is fixed to zero, not fitted as part of this reconstruction.

In fact all these single-site traces are *real analytic*, uniformly in the physical input unit ball on any fixed finite clock interval. To see this directly without assuming that the full high-volume Hilbert trajectory is analytic, use the weak first-order pair Z=(u,N⁻¹u'), expressed in the original K⊕K (with the harmless constant d omitted). Its actual generator is

    B(t) = [(0,N); (−N⁻¹Θ−w(t)N,0)].

In the orthonormal volume basis each nonzero entry of B(t) at a site n is bounded by C(n+1) on a fixed small complex neighborhood of J: the shifts have range one and neighboring positive volume weights have ratio at most two. Thus acting on the right by B sends a bounded test row supported at n≤m to one supported at n≤m+1 with norm at most C(m+1) times its original norm, by the finite number of diagonals. This holds uniformly at complex arguments because only w depends on time and w is entire. For any scalar center in J, the time-ordered expansion of such a finite observation row has kth term bounded by

    C_J ||Z(t₀)|| binom(m+k,k) (C|t−t₀|)^k.

The k factors cost C^k (m+k)!/m!, and the integration simplex supplies 1/k!. For real times the iterated remainder obeys the same bound with sup||Z|| on a fixed real collar, finite uniformly by the genuine weak propagation estimate. This proves equality locally with the true real output, not merely a formal Dyson series. On complex straight segments within the disk C|t−t₀|<1 the same bound yields a holomorphic series. Choose a uniform smaller radius and the extension is bounded by C_{J,m}||x|| for every x as above; it also works for independently chosen two-sign inputs. Consequently equality of the specified measured amplitudes on any set inside J with an interior accumulation point already forces equality of the curves on J, for exact data. This statement permits neither reconstruction from finitely many samples nor stable analytic continuation from noisy counts.

## Spectrum of finite-volume detection, and a uniform tail that cannot be removed by preparing a different reflection

For all independent weak right traces let V be their full observation on J. By finite-clock observability H=V*V≥c_J I. The same bound holds on the matched embedding x↦(L_U* x,x). After conditioning by the clock norm H, the effect for the actual finite low-volume detector n≤M is

    E_M=H⁻¹ᐟ² V* 1_{n≤M} V H⁻¹ᐟ².

This is positive compact: the map P_{≤M}V into L²(J;ℂ^M) is already Hilbert-Schmidt, by integrating the sum of the first M pointwise squared row norms of the bounded weak position propagator. Stronger, its singular values decay at least exponentially at fixed J,M. Cover J by a finite partition of L pieces of radius at most half the uniform complex disk radius just established. On each piece use the bounded linear map taking the first k+1 Taylor coefficients of every observed component at its center. This yields rank ≤ML(k+1) and L² operator-norm error ≤C_{J,M}2^{-k} by Cauchy's estimate. Hence s_j(P_{≤M}V H⁻¹ᐟ²)≤C_{J,M}exp(−c_{J,M} j). Constants are not asserted uniform as M or J changes; no paper's claimed stability bound is being refuted here.

A nonzero full wave cannot vanish in all first M volumes on J: its n=1 curve and zero ghost would force all rows to vanish. It cannot be confined to the first M either: the two zero curves at M+1,M+2 and backwards recurrence force the same contradiction. Thus for every nonzero state 0<P(n≤M|J)<1. More sharply, the compact positive E_M has norm **strictly less than one** (if it were one its norm would be attained); it is injective but has eigenvalues tending to zero on the infinite-dimensional trace space. Applying this first to the space of *all* weak sign pairs shows there exists δ_{J,M}>0 such that

    ∫_J ||1_{n>M}Ψ||² dt ≥ δ_{J,M} ∫_J ||Ψ||² dt

for every genuine zero wave, hence uniformly for *all* compatible matched reflections. The value is not computed here. Conversely, for each fixed regular U the infimum probability of the low-volume detector over its physical states is zero, but no nonzero state attains it. Its ordered eigenvalues are bounded above by C exp(−c j); in particular its inverse is not bounded. As M→∞ at fixed wave its probability tends to one; no fixed quantitative leak survives this other limit. These statements are about conditioning over a finite scalar interval, not about excluding an instantaneous finite-volume projection of Cauchy data.

For any fixed physical state the same probabilities are approached by genuine [signed auxiliary packets](lqc-physical-wave-from-true-signed-spectrum.md). The stability distinction matters: observing all geometric volumes on J has a bounded inversion, whereas the smallest volume alone still contains phase-sensitive information about the whole state but suppresses some directions at least exponentially. This is a property of the true gravitational hopping and physical volume endpoint, not a toy bandlimit.

Lean 4.37.1 LQCExponentialSmallestVolumeTomography.lean checks the exact row coefficients, neighbor positivity, forward/backward reconstruction, and arbitrary-site and smallest-volume uniqueness by induction with no terminal volume. The Hilbert estimates, analytic continuation, approximate ranks and strict detector-spectrum gap are analytic proofs.
