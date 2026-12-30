[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine crossed frozen-seam Lorentz maps have a nonzero common local product for every fixed positive b and sufficiently large a

Macro-seam-frozen-interior.md reduced one original exact shared datum between two full uniform colour caps to genuine local maps, in particular the three crossed matched-side products H_e(2B,3B,2B) H_e(2B,B,2B)^dagger with B=2b. We now prove a strict full uncut nonzero result for exactly this crossed local product in the fixed-b, a→infinity regime, at any prescribed finite real gamma (including ordinary physical gamma). This is not the full comparable-spin b∼a result: the proof relies on bounded low-sector representation derivatives for fixed b. It does isolate the exact local noncompact mechanism and eliminate the possibility that the two different saturated radial triangles are intrinsically disjoint at all physical spins. The original local EPRL integrals and all compact tags are retained; no q-deformed, Euclidean, or virtual-cutoff substitution.

## 1. Original true local tensors and an exact positive low-sector Gram

Write A,B for the actual two cap nodes, C for the matched-side node, D,E for the two nonmatched-side nodes of one original K5 vertex. Its three actual edges AB,AC,BC have the SAME high spin a. The four connections AD,BD,AE,BE each have the physical cap star spin b. For either of the crossed types, the two radial links CD,CE have the SAME r=2B=4b, whereas DE has t=B or t=3B. At BOTH D and E the four compact labels are (b,b,r,t) with one largest label exactly the sum of the other three. Thus their true invariant spaces are lines, as computed in the preceding frozen-cut proof. Choose the ordinary normalized invariant I_t at D and its actual role-ordered dual at E. All spins are integers in this construction; constant overall orientation phases can be fixed and do not affect the nonzero result.

At each cap A,B use the genuine ordinary unit physical tag given by the separate normalized singlets of its two a legs and its two b legs. This is one normalized state in the true invariant of (a,a,b,b), not a change to the local map. Let Y_t be the resulting output C-side tensor (equivalently H_e(2B,t,2B)^dagger on that product cap tag, with the ordinary dual conventions). Because C has labels (a,a,r,r), its invariant space identifies unitarily with the rotation-invariant part of End(V_a tensor V_r), using the actual compact dual on each pair of equal legs. The two a cup factors at A and B give the product d_a^-1, and their high triangle reduces to the two genuine minimum-K projectors as in the previous exact matched-return crossing calculation. The two b cup factors similarly convert the paired D/E links at each of A,B into an ordinary Gram contraction through the genuine physical b projection. These fixed positive dimension factors depending only on b can be absorbed into the following low kernel.

Anchor C at o in H3. At fixed actual normal sites A=p, B=q write

    W_t(p,q) = integral_(H3) dy
       [T_b(p,y) tensor T_b(q,y) tensor T_r(o,y) tensor E_y^t] I_t.

Here E_y^j is the actual isometric minimal-K carrier embedding, T_j(x,y)=E_x^(j dagger) E_y^j, and all integrations use the original curvature -1 Lorentz quotient Haar normalization. The three finite factors return into V_b at p,V_b at q,V_r at o, and the last lies in the actual unitary principal carrier of t. The Bochner integral is legitimate because the product of three true scalar transfers phi(d(p,y)) phi(d(q,y)) phi(d(o,y)) gives integrable exponential tail at fixed p,q, using the usual K-finite bound. Since D/E's tags are true duals, their physical DE contraction plus the two b cups gives exactly

    K_t(p,q) = c_b Tr_(V_b,V_b,carrier_t) |W_t(p,q)><W_t(p,q)|

on the genuine radial carrier V_r at C, with c_b>0 the fixed normalized cup factor. In particular K_t(p,q) is POSITIVE SEMIDEFINITE for every actual p,q. This is an exact Gram of the complete D/E integrations at this local vertex, not a pointwise positivity assumption on original Lorentz integrands. The K5 graph retains all seven physical low links: four b links, the two r links, and DE carrying t. The last is a genuine principal-series contraction even at nonzero physical gamma.

At p=q=o, projecting the last carrier of W_t(o,o) onto its genuine minimal K type gives exactly the actual four-leg Lorentz rigging Gram G_(b,b,r,t) I_t, whose strict finite-label positivity for all admissible spin lists and real principal labels was proved in full-radial-zero-principal-support.md via the actual free-orbit contact integral. This is nonzero. Hence W_t(o,o)!=0 and the trace of K_t(o,o) is strictly positive. At coincident roots the full integral and the actual normalized I_t are SU2 invariant, so K_t(o,o) commutes with the irreducible spin-r action. By Schur it is a strictly positive scalar multiple of I_(V_r). Ordinary compact-site continuity of W (dominated convergence on bounded p,q) therefore yields

    K_t(p,q) >= k_(b,t,gamma) I_r > 0

for p,q in a sufficiently small physical ball about o. These constants may depend on b,t and the fixed real gamma, but NOT on a. Notice that this establishes more than nonzero on a single low-sector tag; it is a matrix Gram lower in the true C radial space.

## 2. Apply the true high-triangle Fourier law with this matrix-valued joint weight

The complete ordered C-vector now has, up to a fixed harmless unit phase, the exact form

    Y_t = d_a^-1 Tw_(a,r) integral dp dq
             (E_o^(a dagger) P_p^a P_q^a E_o^a) tensor K_t(p,q).

Tw is simultaneous compact conjugation, equivalently actual normalized invariant projection on C under the paired-leg identification. No relative sign between the t=B and t=3B cases matters since we prove a nonzero modulus of their inner product. Crucially the abelian-looking high triangle is PRECISELY the previously treated two high-side projector loop, and the low factor is the exact original positive matrix Gram just described, not an arbitrary scalar renormalization.

We extend the compact-support two-projector CP1 trace-norm law of matched-return-sharp-pressure-coefficient.md to this matrix-valued joint weight, with the complete noncompact restoration. At fixed b,t,r, K_t is smooth in local normal coordinates. Each coefficient derivative of any finite order has an actual positive envelope bounded by a fixed constant (depending on b and derivative order) times

    F(p,q)= integral dy dz
       phi(dp,y) phi(dq,y) phi(do,y)
       phi(dp,z) phi(dq,z) phi(do,z) phi(dy,z).

Here e.g. phi(dp,y) denotes phi(d(p,y)); this is the physical seven-edge graph itself. To justify derivative bounds, choose left-translated bounded local H3 charts with frames g_center exp(xi). Differentiating a transfer with respect to a chart variable inserts finitely many derived representation vectors into one of the fixed low-spin principal-series carriers. Those are finite K-type combinations: action of Lie algebra generators changes compact angular types only finitely many times at each finite order. Their coefficient absolute bounds retain C phi(distance), since in the actual ray realization each such finite K-type function is bounded on the compact unit ray sphere and the principal-series modulus cocycle has spherical integral phi. The D/E double integral of the physical tensor and its derivatives is therefore bounded by the stated F using the actual DE minimal-K contraction, not the weaker product of two separately bounded W vectors. Uniform chart size and scalar phi comparability on unit cells apply. The physical pointwise PSD of K itself remains from section 1, independent of derivative signs.

Partition p,q into ordinary smooth unit normal cells i,k. On each product cell expand the compactly supported matrix-entry weight K_t times the two cutoff factors in a smooth periodic coordinate Fourier expansion, extending the local chart patch with a slightly larger compact cutoff. This gives an exact absolutely convergent sum of separated terms f_(i,mu)(p) g_(k,nu)(q) C_(mu,nu), where C are fixed matrices on the finite V_r. By taking sufficiently many derivatives in the six real local coordinates, the coefficient norms have arbitrarily fast inverse-polynomial decay in the mode indices, times C_b F(i,k). In particular their trace norms have bounded sum C_b F(i,k); if needed it still holds with any fixed finite polynomial derivative-mode cost by taking more derivatives. Each f,g has uniformly bounded sup norm and compact cell support.

For any such separated f,g the prior exact compact law for the actual high principal-series loop proves

    A_a(f,g) := d_a E_o^(a dagger) M_f^a M_g^a E_o^a
        -> c_gamma Q_a(X_f X_g) in trace norm (difference),

where M_f^a=integral f(p) P_p^a dp, X_f(n)=integral_R f(exp_o(s n)) ds, and Q_a(F)=integral P_(a,n) F(n) dOmega(n). Here convergence means the difference of two matrices on the same varying true V_a tends to zero. The actual mixed cell bounds, also used in uniform-crossing-star-spectrum.md, give

    ||A_a(f,g)||_1 <= C a0,    ||A_a(f,g)||_op <= C/d_a,
    a0=phi(d(o,i)) phi(d(o,k)),

with the same bounds for its scalar symbol quantization (fixed cell weight factors restored as above). Therefore the scaled HS difference sqrt(d_a)||A_a-c_gamma Q_a||_HS tends to zero for each fixed term, and both terms have bound C sqrt(a0) in that scaled HS norm. The finite C matrices multiply this bound by their HS norms, which are bounded by their trace norms. Absolutely summing the smooth Fourier expansion thus gives the same result for the full matrix-valued compact two-site weight, without assuming K separable.

For global restoration the resulting cell majorant is

    C_b F(i,k) sqrt(phi(d(o,i)) phi(d(o,k))).

After integrating the two true low cells D,E this is the weighted five-site complete physical graph with OA,OB exponent 1/2, and AD,BD,OD,AE,BE,OE,DE exponent 1. Every nonempty proper five-site cut has total weight at least 5/2>2 (finite exact check in the Lean leaf). The ordinary H3 approximate-tree/unit-net weighted cut summability already proved in the original transfer notes applies to this actual graph. All spin-dependent prefactors concern only the fixed low spins. Thus the majorant is summable, and dominated convergence applies to the full uncut Lorentzian integrals. No cutoff in a-dependent group distances or virtual spins has been introduced.

The same weighted cells give a scalar/matrix L2 domination: the true geodesic product X_f(n) X_g(n) has uniform sup and angular L1 bound C a0 by the actual projected unit-cell angular aperture. Its L2 norm is thus <=C sqrt(a0), and multiply by the same summable Fourier coefficient majorant. Consequently the matrix symbol

    mathcal K_t(n) = integral_R^2 K_t(exp_o(s n),exp_o(v n)) ds dv

exists as a matrix-valued L2 function (finite-dimensional V_r) with the absolute convergence of the cell restorations. It is the actual positive direct geodesic integral almost everywhere: take nonnegative ordinary compact partitions increasing through the cells in the original K_t, and their integrated PSD matrices converge in L2 to this symbol, hence a subsequence converges almost everywhere; positive monotone sums give the same pointwise integral. In particular it is PSD, and the uniform small-ball K lower gives mathcal K_t(n)>=k'_b I_r for almost every n, independent of angular direction. It inherits simultaneous compact rotational equivariance. Extending Q_a to this matrix symbol by tensoring P_(a,n), the exact coherent identity gives Q_a(mathcal K_t)>=k'_b I_(V_a x V_r)/d_a. The true coherent Berezin Markov kernel also gives sqrt(d_a)||Q_a(mathcal K_t)||_HS<=||mathcal K_t||_L2. The invariant Tw leaves this equivariant target unchanged and is contractive in HS norm.

We have therefore proved the full globally restored actual local limit

    sqrt(d_a) || d_a² Y_t - c_gamma Q_a(mathcal K_t) ||_HS ->0

as a→infinity with fixed b,t,r, up to the fixed normalized dual phases. This is a matrix-valued low-sector extension of the previous two-projector symbol theorem, retaining the genuine seven-edge low Lorentzian contraction and its strict positive local Gram.

## 3. Strict full crossed product at ordinary fixed gamma and fixed low b

Apply this result at t_-=B and t_+=3B, at the same r=2B and both caps prepared in the same genuine unit double-singlet tags. Their two true C symbol quantizations are PSD with uniform lower c_b/d_a times actual identity and scaled HS upper independent of a. Hence

    d_a Tr[ Q_a(mathcal K_+) Q_a(mathcal K_-) ]
         >= k'_+ k'_- d_r >0.

Indeed each is at least its scalar lower and the trace of a product of two positive operators is nonnegative. Their HS errors after multiplying by sqrt(d_a) tend to zero, so Cauchy-Schwarz shows that the real positive leading overlap cannot be canceled by the error terms at large a. Restoring the d_a² scales in the two true local tensors yields

    |< Y_(3B), Y_B >| >= c_(b,gamma) d_a^(-5) >0

for all sufficiently large a at this fixed b. This scalar is the actual tested matrix element of H_e(2B,3B,2B) H_e(2B,B,2B)^dagger on the chosen physical pair of unit cap shape tags (or its dual). Therefore the actual crossed matching matrix is NONZERO. In particular this settles the three crossed edge types of the frozen seam if b is held fixed and all their actual a_e tend to infinity. There is no inference from an arbitrary diagonal positive local tensor or from an isolated summand inside a canceled actual D/E integral.

This result does NOT settle the fixed-geometry macroscopic ratio b∼a required by the 36/36 macro regular family: the smooth low-sector bounds, positive Gram lower, and convergence used here are not uniform as b also grows. It also does not establish nonzero for the two remaining unequal-radial homogeneous/cut local maps of macro-seam-frozen-interior.md, so it is a genuine partial completion of the exact full local-product reduction, not an assertion of the entire one-band dual macro amplitude. It shows precisely that the two different saturated middle radial values can have a common actual full integrated matched-side direction, at any fixed ordinary real gamma, and identifies the next necessary joint-scale uniform estimate.

Verification: FrozenCrossFixedSpin.lean audits the precise physical weighted five-site cut bound (minimum 5/2 in half-exponent units) and the genuine crossed product scaling ledger. The exact physical Gram, matrix-valued extension, absolute weighted restoration and positivity arguments are given above, using the earlier true high-loop CP1 theorem and strict finite-label Lorentz rigging proof. Stock Lean check pending in this read-only lane. No full build, new numerical booster cutoff or external paper-correction.
