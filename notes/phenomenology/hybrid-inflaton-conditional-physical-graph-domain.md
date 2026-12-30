[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual full noncommuting massive longitudinal source minimal domain contains compact-spectral exact stable conditional Fock states

The previous genuine background theorem established polynomial weighted geometry/scalar graph growth under the actual self-adjoint a and consequent smooth compact spectral localization in its original source graph. The full normalized and unnormalized interacting renormalized source C_min was previously closed from products of Gaussian-analytic background vectors and finite bare Fock excitations followed by the actual high-tail linear dressing U. Here enlarge this **same actual minimal graph** to a precise class of vector-valued compact spectral sections with all Fock number moments, including the true exact conditional stable vacuum and finite occupied modes of the larger commuting source. This resolves a genuine Hilbert-domain interface: exact source spectral-channel probes are not merely states of a separate commuting approximation but are in the full signed interacting minimal domain. It does not make them full-source eigenstates or establish essential self-adjointness.

## 1. Vector-valued compact spectral test and original graph

Use the true homogeneous self-adjoint a with graph weights Q_(p,k) from the previous polynomial propagation theorem. Fix f0 original finite-volume×scalar Schwartz. For a Hilbert-valued Fock function g(ξ) smooth with compact ξ support, define its actual spectral-section vector in the original background×Fock space by

    ψ_g=(2π)^−1/2 ∫ e^(it a) f0 ⊗ ĝ(t) dt.

In the spectral representation of a this is exactly f0(ξ)⊗g(ξ), including the true background multiplicity. For a precise Fock test class let Y_∞ be the intersection of D((N+1)^l(H0+1)), l≥0, where N is actual total original Fock number and H0 the true free weighted energy. They commute by the occupation basis. Require g∈C_c∞(J;Y_∞) in every one of these Hilbert graph seminorms, for a fixed compact ξ interval J (choose support inside a neighborhood). The polynomial Q propagation proof implies for each Q and each graph-valued Fourier seminorm

    ||Q (1⊗(N+1)^l(H0+1))ψ_g||
       ≤ C_(Q,f0) ∫ (1+|t|)^m ||(N+1)^l(H0+1)ĝ(t)|| dt.

Indeed it applies to the original finite-volume×Schwartz f0, and the Fock graph factors commute with a. Repeated Fourier integration by parts bounds the right side by finitely many uniform derivatives of g on its compact support in the specified graph, so both convergence and continuity hold in the compact-spectral smooth-section topology. The closed source weights identify the vector integral with the true graph vector. The same reasoning applies to functions valued merely in ∩D((N+1)^l) when H0 is not needed.

For each proper profile cutoff, the original normalized linear pair dressing is U_R(ξ)=exp(i ξ K_R) on Fock, with exact generator K_R from the previous full graph proof (coefficients λ_R,m/w² on the high modes). The uncut U(ξ)=exp(iξK). The pair estimate and number shift by at most two give for every integer l≥0

    ||(N+1)^l (K_R−K)ν||
          ≤ C_l ||(λ_R−1)w^-2||_ell² ||(N+1)^(l+1)ν||,

and a similar uniform estimate for K_R and K separately. To see the weighted estimate, decompose into total number sectors, use the exact unweighted pair bound on each, and note that output number differs by at most two so the adjacent number weights are bounded in ratio; at most three such source sectors contribute to a given target sector. Consequently K_R^j→K^j on the fixed D((N+1)^j) graph, with uniform bounds (expand the difference of powers by telescoping with these weighted estimates). Strong resolvent of K_R implies U_R(ξ)→U(ξ) strongly uniformly for ξ on a compact interval.

For any compact-spectral smooth g_R(ξ) tending to g in the seminorms of ∩D((N+1)^l), the actual functions U_R(ξ)g_R(ξ) converge in C^M(J;Fock) for every finite M. Their derivatives are explicit finite sums U_R(ξ)(iK_R)^j ∂_ξ^(M−j)g_R(ξ); the weighted power estimates give convergence of these inner factors uniformly in ξ, and strong uniform U_R convergence applies uniformly on their compact vector ranges. This is a crucial alternative to estimating Q U_R on arbitrary exponentially controlled number sectors: here we instead apply the true polynomial background graph estimate to the entire smooth vector-valued multiplier after the actual conditional unitary. It avoids any additional choice of the original dressing threshold W.

## 2. All original noncommuting renormalized source terms on these sections

For w>W retain the previously established true linear dressing r=ξ λ_R/w². On compact ξ support, each exact transformed leading coefficient has the same uniform Taylor decay as in the original proof:

    A_(R,m)−w = O(w^-3),  P_(R,m)=O(w^-5),
    J_(R,m)=O(w^-7),

and the same orders for any fixed finite ξ derivative (different constants for the compact interval). The subtraction uses λ_R², so the zero quadratic scalar and zero linear pair coefficients cancel exactly; derivatives of those identically zero coefficients vanish too. The transformed H0 itself remains the single independent original leading graph term. The remaining true transformed Fock operators have coefficient arrays bounded in the same ways as previously: decaying number terms, ℓ² paired sums and absolutely summable normal-order scalar terms; their ξ derivatives obey the same respective summability on compact J. Equal sine/cos partners and the original translation symmetry are preserved. Fixed finite low modes and free cutoff spectators cause no additional convergence problem.

Apply each transformed cutoff Fock expression V_R^(O)(ξ)=U_R(ξ)^* O_R U_R(ξ) to g(ξ) (for the complete corrected leading expression include the H0 term and scalar subtraction as above). The resulting g_R^(O)(ξ) are smooth compact Fock functions with all polynomial number moments, converging with each finite number moment and every finite ξ derivative. For clarity number coefficient errors act boundedly via N+1 and their supremum coefficient tails tend to zero. Paired errors are bounded by their ℓ² coefficient norm times N+1 as above. Scalar coefficient tails converge absolutely. The one true H0 term needs the Y_∞ input graph, while all other transformed terms need only number moments. Domination and pointwise profile convergence give the same limit as before; differentiating the true coefficient formulas preserves the stated bounds. This proves vector-valued convergence, not just convergence of finite occupied mode matrix elements.

Then by section 1, U_R(ξ)g_R^(O)(ξ) converges in every needed smooth compact Fock seminorm. Applying its spectral vector map to the actual f0 gives convergence in every original Q graph, by the polynomial propagation theorem. **Only after** this convergence apply each genuine background coefficient L_O to the resulting vector (or M^(1/2)L_O for the actual undensitized normalization reversal). The established actual Q graph bounds control this step exactly, without commuting L_O through a or U_R. The same argument with O=1 handles normalized homogeneous source action. Summing proves existence of the full original Hilbert graph limit on the lifted sections

    f_R=M^-1/2 U_R ψ_g,    f=M^-1/2 U ψ_g,

with f_R→f and actual C_R^ren f_R convergent, and similarly normalized without M^-1/2. Each finite-cutoff action is legitimate: all transformed occupied-mode/free-spectator graph terms are controlled by the exact tests above, and source background coefficients by Q. This construction uses the same exact profiles and subtraction as the original minimal graph.

It remains to show membership of its closure, rather than a new graph extension. Choose original orthogonal finite Fock projections P_M onto modes ≤M and total occupation ≤M (respecting the translation sector when g does). They commute with N,H0 and converge strongly in every corresponding graph. Because g and each finite derivative have compact image in each such graph, P_M g→g uniformly in all the required finite derivative seminorms. Each P_M g has finite-dimensional Fock values; it is a finite sum of compact smooth scalar spectral multipliers times finite original Fock occupations. By the preceding compact-spectral test theorem its actual dressed vector lies in D(C_min), with the same source graph limit. The continuous seminorm estimates of the present proof show those vectors and their full renormalized actions converge to f and its displayed action. Closedness of C_min proves actual original minimal-domain membership. This is stronger than merely proving the formal operator acts on the new section.

## 3. Actual exact stable commuting-vacuum and occupied sections are in this class

Take now compact spectral support J strictly inside the true augmented commuting operator's stable region ξ>−w_min²/4. Its exact stable per-mode squeeze is

    r_aug,m(ξ)=(1/4) log(1+4ξ/w_m²)

with the same sign convention as the original linear tail. Write S_aug(ξ) for the full product unitary. Compare with the old fixed high linear disguise U(ξ). Their relative squeeze parameters on w>W are

    Δr_m(ξ)=r_aug,m(ξ)−ξ/w_m²=O_J(w_m^-4),

while on the finitely many low modes use r_aug,m itself. All fixed ξ derivatives of the high Δr have order O_J(w^-4); the exact cancellation of the linear term is essential. The equal sine/cos pair generators agree, so V(ξ)=U(ξ)* S_aug(ξ) is exactly the product of these relative squeezes, with bounded low factors. This better high tail preserves the free-energy graph of each specified finite occupation vector.

For rigor, fix any finite Fock occupation ν and show ξ↦V(ξ)ν is smooth locally into Y_∞. On a small complex neighborhood of the compact stable real interval, the logarithms have an analytic branch, high Δr and all needed bounds hold uniformly, and the finitely many low squeezes remain away from singular vacuum coefficients. The squeezed-vacuum vector for a real or suitably complex r is given by the convergent analytic series

    (cosh r)^(-1/2) Σ_l [√((2l)!)/(2^l l!)] (−tanh r)^l |2l>.

Choose b>0 small enough that e^(2b)|tanh r|<1 uniformly for finite low modes and the high tails. For high O(w^-4) r, its mode norm squared weighted by e^(bN) is 1+O(|r|²), and its normalized first and second weighted number moments are O(|r|²). This follows directly from the above geometric/binomial series inside a common disk |e^(2b)tanh r|≤1/2 for sufficiently high modes. The true 3d sums Σ (1+w²)|Δr_m|² converge. Therefore the product of high weighted mode states converges in the norm ||e^(bN)(H0+1)ν|| uniformly on that complex parameter neighborhood: products of the norms are bounded by exp(CΣ|r|²), the first weighted energy moments by Σ w|r|², the second by their square plus Σ w²|r|². Tail differences to the vacuum vanish in this same graph (the tail vacuum coefficient product tends to one and the excited tail is bounded by its vanishing weighted moments). This is a direct Hilbert-valued holomorphic limit of finite oscillator products, with all derivatives converging uniformly on smaller real compact subsets by the Cauchy formula. A finite occupation ν differing from vacuum only in finitely many modes is a finite polynomial applied to the corresponding low transformed oscillator states, analytic on the same smaller neighborhood, and costs at most a slightly smaller positive exponential number weight. Since an exponential number norm dominates every polynomial number graph, the claimed C∞ smoothness into Y_∞ follows. Even if several lowest modes are strongly squeezed, any compact J away from the singular stability endpoint allows a strictly positive b.

Now take g(ξ)=χ(ξ)V(ξ)ν, for χ∈C_c∞ supported in the regular stable interval. It belongs to the section class of sections 1–2. Its **actual full-source domain** vector is therefore

    f = M^-1/2 U ψ_g
      = M^-1/2 S_aug(a) [χ(a) f0 ⊗ ν] ∈ D(C_min).

The normalized version without M^-1/2 belongs to the corresponding normalized minimal graph. Thus exact stable conditional eigen-occupation sections (including the true vacuum) of the enlarged commuting block, with compact smooth spectral background amplitude from the genuine source, are admissible for the actual original full signed renormalized microscopic action. Translation invariance is preserved if ν is balanced because all squeezes are equal on sine/cos partners. The construction is not freezing a and does not discard the true high Fock tail. In the normalized representation the commuting block acts on its actual eigen-occupation section by its exact spectral energy e_ν(a); the remaining genuinely noncommuting source terms act as legitimate Hilbert vectors on the same domain by section 2. This supplies a concrete full-source action on these genuine conditional spectral probes, not a proof that they solve the whole constraint.

## Scope

The original full renormalized minimal graph has been enlarged by constructive closure, not by an independent extension: actual compact spectral smooth background fields f0⊗g(a) with controlled number/free-energy graph are in it, and exact stable conditional vacuum/finite-excitation Fock sections of the larger true commuting source are a physically relevant subclass. The key high relative squeeze is O(w^-4), avoiding the O(w^-2) free-energy graph failure of the bare stable vacuum itself. The proof depends on the actual polynomial weighted spectral-functional estimates, full noncommuting source coefficients and true profile-independent moving graph; it does not establish a relative full-action bound by the commuting spectral energy or any full signed-source zero spectral measure. Unstable conditional sections with other spectral multiplicities, the critical oscillator boundary and equality to a uniquely selected self-adjoint physical constraint remain separate. Lean checks finite relative squeeze and coefficient arithmetic; the vector-valued functional calculus, graph convergence, analytic Fock product and original-domain closure are analytical.
