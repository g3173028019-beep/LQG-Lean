[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual full signed UV-renormalized longitudinal cutoff: exact fourth-order volume recurrence, dense initial-slice construction and full initial spectral generation

Keep the **full** source longitudinal quadratic expression (arXiv:1307.5222v2 Eqs. (43)–(48),(51),(52)), not just the perturbative-inhomogeneous recurrence of Sec. IV.B. Use the specified established UV-renormalization convention of the preceding full graph construction: normalize by M^-1/2, keep all original free-energy spectators, retain actual source mode terms at a sharp finite frequency R, and add the genuine operator-valued subtraction a² k_R with fixed high threshold W and k_R=Σ_(W<w≤R)w^-3>0 for R beyond W. This is the actual finite-cutoff expression whose moving dressed graph was used in the full uncompressed renormalization. It still has a finite true volume bandwidth, even though the cutoff-dependent dressing U_R itself is nonlocal in geometry. Here derive its exact original finite-cutoff volume equation and true dense two-initial-slice solution domain, retaining the massive scalar and all cutoff Fock degrees. No self-adjoint signed extension or total spectral zero density is assumed.

## 1. Exact highest volume block from the two genuine source terms

Use v=4n, n≥1, V_n=4Ln, L=2πγG√Δ, and b_n>0 the actual original inverse-volume eigenvalue. On the original positive semilattice the previous exact source row gives
```
γ^-2 Ω₀² = 16π²G² J₀,
(J₀ f)_n=2n² f_n−t_n f_(n+1)−t_(n-1)f_(n-1),
t_n=(n+1/2)√[n(n+1)], t₀=0.
```
The actual Λ₀ of Eq. (48), on this positive orientation, has precisely
```
(Λ₀ f)_n = i ℓ_n f_(n+1)−i ℓ_(n-1) f_(n-1),
ℓ_n=√(V_n V_(n+1))/(4√Δ)=2πγG√[n(n+1)], ℓ₀=0.
```
Since each positive-volume edge has sign anticommutator two, the factor 1/(8i√Δ) in Eq. (48) yields raising coefficient −iℓ_n and row upper +iℓ_n, with zero lower edge at v=4. Thus the upper second-neighbor coefficient of Λ₀² is −ℓ_nℓ_(n+1), not positive.

Use the exact normalized coefficient a=F_∞^+/4 as before. Its upper nearest-neighbor coefficient is
```
α_n=2π²G² t_n b_n^(2/3)b_(n+1)^(2/3)>0.
```
Write C=4πG b^(4/3)L_src² b^(4/3), d=4πG b^(4/3)π_φ², L_src=(2/γ)Λ₀π_φ+m²V²φ. All these are the actual ordered source coefficients. The only upper second-neighbor term in C comes from two Λ₀π_φ factors; its coefficient is exactly
```
C_(n,n+2) = −(16πG/γ²) ℓ_nℓ_(n+1)
                    b_n^(4/3)b_(n+2)^(4/3) π_φ².
```
Indeed a single Λ₀ factor followed by a volume-diagonal scalar factor can only shift by one n. The original G_op=−b{L_src,π_φ}b has at most one shift, as do a and the homogeneous part (Ω₀²). The d term is diagonal. M^(±1/2) is positive volume multiplication and does not change bandwidth. The source normalized residual contains exactly −C Σ_(w≤R)(2N+X⁺)/(4w³), and the specified subtraction a² k_R contributes a second-neighbor term α_nα_(n+1)k_R. No commuting approximation of background factors is used.

Take the actual scalar momentum representation π=π_φ, so φ=i∂_π. For the finitely many retained real oscillator modes use their original canonical dimensionless Schrödinger quadrature q_m, p_m=−i∂_(q_m), so 2N_m+X_m^+=2q_m²−1. Put
```
Q_R(q)=Σ_(w_m≤R) (2q_m²−1)/w_m³,
A_n=α_nα_(n+1)>0,
B_n=(4πG/γ²) ℓ_nℓ_(n+1) b_n^(4/3) b_(n+2)^(4/3)>0.
```
Then the **exact highest forward block** of the actual normalized full renormalized cutoff, as a multiplication operator in π and these q's, is
```
D_(R;n,n+2) = T_(n,R)(π,q) = A_n k_R + B_n π² Q_R(q).
```
The lower corresponding block is its adjoint, the same real multiplier T_(n,R) in the n+2 row. All other source blocks are genuine polynomial differential operators in the same scalar and finitely retained perturbation variables, with coefficients given by the actual finite geometry shifts, and with at most one volume step (plus the other contributions to diagonal/nearest neighbor from a²). The free spectator modes above R are still present in the actual full cutoff; they only supply their diagonal H₀ term, so each fixed finite spectator occupation is a reducing subspace and can be carried along as its exact scalar energy. None of the retained actual oscillators or homogeneous scalar degrees is truncated in occupation or geometry.

For later domain use the ratio simplifies exactly:
```
r_n=A_n/B_n=(πG/4) (n+1/2)(n+3/2)
        (b_(n+1)²/(b_n b_(n+2)))^(2/3).
```
This follows by substituting α_n,ℓ_n and t_n into the displayed formulas, cancellation of their √[n(n+1)] factors and collecting volume powers. The actual inverse-volume eigenvalues satisfy b_n=(4Ln)^-1(1+O(n^-2)) by the original Eq.(42) formula already proved. Hence r_n~(πG/4)n²→+∞ and inf_n r_n>0. In particular no finite accumulation of the numbers r_n occurs except possible finite repetitions.

## 2. True highest block domains and full-measure smooth data

For fixed R with k_R>0, each T_(n,R) is a real polynomial multiplier with its usual maximal multiplication domain; on compact smooth source tests it is the original highest shift block. It has zero set
```
Z_(n,R)={π² Q_R(q)=−r_n k_R}.
```
Since −r_n k_R<0, at any zero π≠0 and Q_R<0. The derivative in π is 2π Q_R≠0, so these zeros are closed smooth hypersurfaces of Lebesgue measure zero (when nonempty). In fact every r_n root hypersurface is nonempty because Q_R has both negative and positive ranges. At q=0, Q_R=−Σ_(w≤R)w^-3<0, and choosing π² gives that value; small perturbations reach either side. The multiplier has essential range all R: Q_R takes values on open sets below and above zero, and π² is unbounded. Thus T_(n,R) has trivial kernel and dense range, but its inverse as a Hilbert multiplier is not bounded or defined on every Hilbert vector. These are exact actual highest blocks, not chosen resolvent boundary prescriptions.

Let
```
O_R = (R_π × R^(#retained_modes)_q) \ (⋃_{n≥1} Z_(n,R)).
```
The union of zero sets is locally finite, since the continuous π²Q_R is bounded on any compact set but r_n k_R→∞. Therefore O_R is open and has full measure. The dense true source test space C_c∞(O_R) consists of wavefunctions in all original scalar and finite-mode oscillator graphs (ordinary Schwartz, in these representations). On any compact K⊂O_R, each highest block's reciprocal is smooth and bounded along with all its finitely many derivatives on K. No uniform-in-n estimate is claimed for a growing family of compacts or geometry volumes.

The domain and its full-measure property do not depend on an imposed large perturbation amplitude: even the region of small q,π avoiding the actual surfaces is dense in each local open part; one simple common safe region is Q_R>0, or π²Q_R>−k_R inf_n r_n. The claim is not that an arbitrary initial L² wavefunction can be divided by the highest multiplier in the ordinary Hilbert norm. Instead there is an explicit dense true smooth class on which every such division is legitimate.

## 3. Exact finite-cutoff full signed weak solutions from two independent original volume slices

Fix any allowed spectator finite occupation; most simply the original high spectator vacuum. Write the normalized full signed cutoff row as
```
T_(n,R) Ψ_(n+2)+L_(n,R) Ψ_(n+1)+O_(n,R) Ψ_n
 +L_(n-1,R)^* Ψ_(n-1)+T_(n-2,R) Ψ_(n-2)=0 ,
```
where L,O are the actual lower-band finite polynomial differential operators just described and missing terms below n=1 are zero by the genuine original volume decoupling. The same formula can incorporate a real constraint spectral parameter E by replacing O_n with O_n−E. For any two independent prescribed initial f₁,f₂∈C_c∞(O_R), set Ψ₁=f₁, Ψ₂=f₂. The row n=1 determines Ψ₃ by division by the actual T_(1,R); the row n=2 determines Ψ₄, and induction gives all later actual volume slices uniquely.

This is a genuine weak solution of the entire specified cutoff expression, not the separate second-order perturbative recurrence of Sec. IV.B. Every output slice is smooth compactly supported within the same K=supp f₁∪supp f₂⊂O_R: the true L,O and lower blocks are local differential-polynomial operators in π,q, so they preserve supports; division by the actual T on O_R is smooth and preserves them too. At each fixed finite n the transfer maps are continuous in all fixed K Schwartz/differential seminorms, by finite composition and the true reciprocal bounds. There is no imposed Fock mode compression beyond the specified actual frequency cutoff, no scalar momentum eigenstate, no freezing geometry, and no additional mutation of the UV subtraction. The solution is weak in volume (not claimed summable as n→∞). Because M^(1/2) is positive diagonal at each fixed volume and the normalized/original source congruence is exact, the original unnormalized cutoff zero equation is solved by M^-1/2 Ψ on its actual volume slices with the same smooth support.

The actual physical spatial translation constraint can be imposed exactly in this construction. Each original sine/cos pair rotation preserves Q_R and hence O_R; the true remaining cutoff source blocks and spectator choice (vacuum) preserve the rotations and original net momentum. Average the test wavefunctions over the compact physical translation torus: the support remains a compact union of rotations in O_R, smoothness persists, and the resulting invariant C_c∞ tests are dense in the invariant initial-data subspace by bounded averaging. Thus choosing the two initial wavefunctions in this true invariant dense class gives actual full-cutoff weak solutions in the original translation-zero sector. The previously established exact individual angular charge sectors can be imposed likewise by their compact rotation Fourier projections, respecting the total translation constraint.

Four consecutive later volume slices recover the original two independent initial slices uniquely on this class by the true backward recurrence: for n≥3 the lower multiplier T_(n-2,R) in row n is invertible on O_R. Given four successive slices, use the next adjacent row to solve one earlier slice at a time with the genuine lower block (=same real multiplier), preserving compact support and smooth topology. This backward reconstruction is continuous on the fixed K smooth topology, as is the forward transfer. No ordinary later L² norm-isometry is asserted. Initial two-slice norm on this constructed class would be one possible positive initial-data assignment for the full cutoff weak equation; unlike the source's original second-order perturbative initial-data prescription, we have not identified a reality-condition or signed spectral physical inner product for this *full* cutoff weak solution class.

## 4. Actual original two-slice cyclicity for every full signed self-adjoint cutoff realization

There is a more extension-independent Hilbert consequence. Let S_R be the genuine symmetric minimal normalized finite-cutoff operator of the earlier full graph construction (or equivalently its finite-source polynomial tests as included in that graph) and A_R any self-adjoint realization extending it. The original finite-volume smooth compact retained-mode tests above, tensored with finite spectator occupancies, belong to the symmetric minimal graph with actual displayed finite-cutoff action. To justify this assertion, their ordinary scalar/retained-mode Schwartz vectors can be approximated by finite scalar Hermite and retained-mode Fock occupation sums, with every finite polynomial graph norm; their source action on finitely many volumes is a finite collection of such operators. For the moving-cutoff test graph convention U_R E used previously, the same finite-cutoff Schwartz test graph is included by the following argument. On any actual finite cutoff the controlled squeeze of the finitely many modes is not a polynomial in a, but the original finite-cutoff full expression has the basic symmetric polynomial core of finite-volume scalar Schwartz × finite-occupation Fock, to which any finite-cutoff realization in the preceding source spectral construction was required to agree. The present cyclic conclusion is made for any self-adjoint extension of that genuine polynomial source core; it does not assume without proof that an independently restricted finite-cutoff moving test graph is equal to that minimal polynomial graph. On the polynomial source core the above density suffices, and all such extensions exist by actual real symmetry as proved earlier.

Let K_R be the smallest reducing subspace for such an actual A_R containing the entire Hilbert fibers at original volumes n=1,2. By definition it contains those full two site spaces, including all spectator occupations. Suppose by induction it contains all volumes through n+1. Choose an ordinary test supported at volume n with q,π function f∈C_c∞(O_R) and one finite spectator occupation. It belongs to D(A_R) and K_R, so its true A_R action belongs to K_R by reduction. All components of that action except possibly volume n+2 already lie in K_R by the induction hypothesis. The remaining component is the actual reverse top multiplier T_(n,R) f at volume n+2. Since division by T_(n,R) maps C_c∞(O_R) to itself, this component ranges over the whole compact smooth test space there. Those are dense in the true local Hilbert space for the fixed spectator occupation, and such occupancy vectors are total in the spectator Fock space. Thus K_R contains the entire n+2 volume fiber. Starting at the known first two fibers, induction proves K_R=H.

This holds also in the true translation-invariant restriction: choose invariant C_c∞ tests with spectator vacuum or finite charge-compatible spectators; more generally the compact torus averaging of all local tests across both retained and spectator rotations is dense in the invariant fiber, and the top T commutes with that averaging. Division on O_R preserves this class. Hence the true first two volume fibers generate the entire original finite-cutoff signed physical-residual translation sector spectrally for every admissible self-adjoint polynomial-source extension. In particular no nonzero Hilbert eigenstate of any such extension can vanish in both initial volume fibers (cyclicity, or directly test the actual forward row and zero-a.e. highest multipliers). The initial spectral matrix measure must encode the actual extension rather than an arbitrary scalar initial-domain convention. This is actual source spectral initial-data generation, without any assertion that the zero shell is an atom or has a positive regular density.

## 5. Why these finite-cutoff equations do not simply furnish the full dressed UV zero shell

Use the original bare real-mode Fock vacuum Schrödinger coordinate representation: relative to the product of normalized vacuum probability measures each q_m is an independent centered Gaussian with E q_m²=1/2 and Var(2q_m²−1)=2. The ordinary infinite Fock Hilbert space has the usual isometric product Gaussian realization (Hermite polynomial basis) with these independent coordinates. The genuine
```
Q_R=Σ_(w_m≤R) (2q_m²−1)/w_m³
```
converges in L² of this product measure and almost surely to Q as R→∞, since its independent centered summands have total variance 2Σw_m^-6<∞ in actual 3d lattice counting (sum in order of nondecreasing frequencies, using the L² martingale convergence theorem). In this representation the finite-cutoff highest block is just the real multiplication already proved. Meanwhile k_R=(1/(2π²))log R+O(1) diverges. For each fixed n the normalized multiplier T_(n,R)/k_R tends almost surely to A_n>0 for product Gaussian coordinates and scalar π Lebesgue measure. Hence its real multiplication resolvents converge strongly to that of the constant A_n, by pointwise convergence and the dominated nonreal resolvent bound. This is a true bare-coordinate highest-step asymptotic despite the actual T_(n,R) at every finite R having essential spectrum R and an unbounded inverse.

The unregulated full renormalized graph previously required the moving controlled U_R(a), which is a nonlocal operator in volume and scalar momentum, rather than holding these bare highest-block coordinates fixed. Its original Hilbert action has finite limits on those moving graphs, not on arbitrary bare cutoff weak solutions. Neither the strong resolvent statement for this one highest multiplication block, nor the exact finite-cutoff recurrence/cyclicity, licenses exchanging division by T_(n,R) with U_R and passing to the full zero shell. Thus we have actual dense finite-cutoff signed volume solutions and complete initial-slice spectral generation, and a concrete reason the previous original second-order bare weak initial-data construction and the full dressed UV spectral construction cannot be silently identified. The full uncompressed signed closed graph domain, unique self-adjoint selection and ordinary zero-shell physical density remain open. No full cutoff evolution on arbitrary Hilbert initial data or interchange of UV and constraint spectral limits is asserted.

Lean checks the finite true highest-step algebra and exact ratio, forward/backward row inversion, and finite multiplication identities. Smooth common domain, source Schwartz graph approximations, finite-cutoff solutions, cyclicity and bare Gaussian ultraviolet limit are analytic.
