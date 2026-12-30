[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Incorrectly signed radial block of the original Gambini–Olmedo–Pullin expectation-value metric for admissible mass-fluctuating states

Source: Gambini, Olmedo and Pullin, *Spherically symmetric loop quantum gravity: analysis of improved dynamics*, [arXiv:2006.01513](https://arxiv.org/html/2006.01513), Eqs.22–40 and App.B. The source constructs a specific physical family with sharp spin-network labels and a compact cosine mass profile, defining its effective metric as the expectation value of the parametrized quantum metric components (Eq.40). We prove that, for a fully admissible sequence of that very family with arbitrarily small relative mass dispersion, this **specific averaged metric** becomes positive definite in a fixed inner radial band at large mass, although every individual mass-eigenvalue metric is strictly Lorentzian. The issue is the exact cancellation in the radial determinant, and the nonuniformity of that cancellation under metric-component expectation, not a curvature estimate or an ambiguity in the line-element cross-term convention. The derivation uses the actual Eq.40 component operator rather than the potentially different cross-term factor in the printed line element Eq.41. No assertion is made that the original Dirac quantum Hamiltonian fails or that alternative dressed/effective metric prescriptions must show this pathology.

## 1. Actual physical mass eigenstates and exact determinant

The source's physical states are |M,k_vec>, with ADM mass and sphere areas diagonal, <M,k|M',k'>=δ(M−M')δ_(k,k'). In a single fixed spin graph the areal radius R=√E^x=ℓ_Pl √k at a vertex and its prescribed discrete derivative are independent of M. Set
    Δ_* = Δ/(4π), u=2GM/R, W_R=R²/Δ_*,
    C_R=(E^x)'/(2R)>0,
    Q(u,R)=1−u²/[W_R(1+u)], A_u=1+u, B_u=u√Q.
The radial metric components of the actual Eq.40 for its horizon-penetrating slicing are exactly
    g_tt(M)=(B_u²−1)/A_u,
    g_tx(M)=−C_R B_u,
    g_xx(M)=C_R² A_u.
Indeed the source g_tt is −[1−u+u⁴/(W_R(1+u)²)], which equals the displayed formula since B²=u²−u⁴/[W_R(1+u)]. These expressions use the actual g_tx as the matrix entry (i.e. line-element cross coefficient 2g_tx). For each M with Q≥0, A_u>0,
    det(g_ab(M))_(t,x)=g_tt g_xx−g_tx²=−C_R²
exactly. Hence every such quantum metric eigenvalue corresponds to a Lorentzian radial block, with or without being inside the effective horizon. This exact identity is not assumed after quantization or after taking averages.

Now consider the original source's definition g_ab^av=<g_ab(M)> in its physical mass state, with expectation ε_μ under the normalized mass probability μ. As R,C_R are fixed by the one graph,
    det(g_ab^av)/C_R²
      = ε_μ(A_u) ε_μ(B_u²/A_u)−[ε_μ(B_u)]²
           − ε_μ(A_u) ε_μ(1/A_u).
Tilt the normalized positive measure to dμ_A=A_u dμ/ε_μ(A_u). The exact determinant identity is
    D_av:=det(g_ab^av)/C_R²
      =[ε_μ(A_u)]² Var_(μ_A)(B_u/A_u)− ε_μ(A_u) ε_μ(1/A_u).
The first term is a nonnegative variance generated only by the mass superposition. Crucially it competes with the O(1) negative determinant, which depends on cancellation of much larger metric component products. Componentwise small relative corrections do not imply small determinant corrections. This is a true signature test of the actual operator average.

## 2. A fully admissible family of actual single-graph physical mass states

Let the smallest positive graph radius be R₀=ℓ_Pl √k₀ with k₀=n², n→∞ integer, so the source's actual lattice δx=ℓ_Pl, j₀=n, k_j=(n+j)² is allowed. Put W=R₀²/Δ_* = C_Δ k₀, C_Δ=ℓ_Pl²/Δ_*. Fix constants d₀>b>0 with d₀+b<d_*=(3/2)C_Δ. Choose mass as the actual continuous physical label
    u₀=2GM/R₀=W−d, d∈[d₀−b,d₀+b].
Take the normalized source cosine mass profile of Eq.36/App.B, with mean M₀=R₀(W−d₀)/(2G), half-width ΔM₀=bR₀/(2G), and arbitrary fixed phase e^(iMP₀/ħ). The associated d distribution is exactly z=(d−d₀)/b∈[−1,1] with probability density cos²(π z/2) dz (unit integral); the amplitude normalization is 1/√ΔM₀ so the squared mass measure is the source's stated normalized cosine shape. In particular
    Var(d)=b²(1/3−2/π²)=σ_d²>0,
and its distribution is independent of n.

This is not an arbitrary mass spread beyond the allowed graph support. The source's τilde k₀ from Eq.31 satisfies
    τilde k₀/k₀=(u₀/W)^(2/3)=(1−d/W)^(2/3).
Hence k₀−τilde k₀→(2/3)d/C_Δ, uniformly on that fixed support. Since d stays strictly inside (0,d_*), for every sufficiently large n, τilde k₀ lies strictly between k₀−1 and k₀ for all masses. Therefore the same k₀ is the source's first integer strictly greater than τilde k₀, as its text after Eq.31 prescribes. We use that text and the exact Eq.30 condition, not an assumed ambiguous rounding convention for 'Int' in Eq.34. In fact Eq.30 is satisfied strictly by 1+W−u₀=1+d>0. All masses also admit the source's Eq.39 EF gauge: Q at R₀ equals (1+d)/W−1/[W(1+u₀)]>0, and the quantity subtracted from one in Q decreases for increasing R. Positivity of Eq.29 itself is immediate in that gauge: its denominator is 1/(1+u)>0. Thus every mass in the actual support lies in the original admissible graph and metric domain. Relative mass dispersion is O(W^-1)→0, with absolute half-width O(R₀)=O(M₀^(1/3)), and the phase P₀ can be chosen nonzero so its relative dispersion is likewise small. This is a real single-graph semiclassical mass family of the stated source kind, not an artificial mixture of incompatible k-labels.

## 3. Fixed macroscopic inner radial fraction: exact averaged signature limit

Fix a radial ratio y>1 and evaluate at original graph vertices R_j/R₀=y_n→y. Such vertices exist by rounding j/(n)=y−1, since δx=ℓ_Pl remains fixed and R₀→∞. Let R=y_n R₀ and write y_n as y' below; all expansions are uniform for y' in a compact neighborhood of the fixed y>1. Then
    u=(W−d)/y', W_R=W(y')²,
    Q_0(y')=1−(y')^-3>0,
    Q=Q_0 + [d/(y')³+1/(y')²]/W+O(W^-2).
This follows directly from u²/(1+u)=u−1+1/(1+u). Also
    A_u=W/y'+1−d/y',
    B_u/A_u = [u/(1+u)]√Q
             = √Q_0 + 1/W [
                   d/(2(y')³√Q_0) + 1/(2(y')²√Q_0)
                   − y'√Q_0] + O(W^-2).
The remainders are uniform on the bounded d support. The tilted measure μ_A tends to μ in total variation at O(W^-1) since A_u=W/y'+O(1). Consequently
    Var_(μ_A)(B_u/A_u)
       = σ_d²/[4(y')⁶ Q_0 W²]+O(W^-3),
    ε_μ(A_u)² = W²/(y')²+O(W),
    ε_μ(A_u)ε_μ(1/A_u)=1+O(W^-2).
Here the variance estimate follows by subtracting the constant leading term and using the uniform O(W^-2) error; the variance of the affine d coefficient remains σ_d²+O(W^-1) under the tilted measure. Insert these exact asymptotic algebraic statements in the determinant identity. The normalized averaged determinant has the crucial finite limit
    lim_(n→∞) D_av(y_n)=−1+σ_d²/[4 y⁸(1−y^-3)]
                     =−1+σ_d²/[4(y⁸−y⁵)].
Because σ_d²>0, the right-hand side is **strictly positive** for every fixed y sufficiently close to one but greater than one. More precisely there is a unique y_*>1 satisfying y_*⁸−y_*⁵=σ_d²/4 (the function is strictly increasing on (1,∞)), and the whole fixed interval 1<y<y_* has positive limiting determinant. For any closed subinterval strictly inside this open band, the expansions are uniform and all corresponding actual original vertices have strictly positive determinant for sufficiently large n. The radial spatial entry g_xx^av=C_R² ε(A_u)>0, so a positive determinant means the entire t,x block is positive definite; the two angular metric entries are also positive (away from the ordinary polar coordinate singularities). Thus the averaged metric is **Riemannian/Euclidean in signature**, lacking the Lorentzian light cone, even though each original mass eigenmetric has exactly determinant −C_R². This is not just a failure at the discrete first vertex or an attempt to use continuum curvature beyond its validity: the radial width (y_*−1)R₀ grows without bound in Planck length as n increases, and any fixed smaller closed radial fraction interval contains macroscopically many of the original vertices.

For an explicit source-normalized choice, take Δ=4π√3 ℓ_Pl² (their γ=1) so C_Δ=1/√3, d_* = √3/2>3/4; d₀=1/3, b=1/6 yields [1/6,1/2] strictly admissible. Since π>3, σ_d²>(1/6)²(1/3−2/9)=1/324. A concrete rational radius ratio y=10001/10000 satisfies y⁸−y⁵<1/1296 (verified by finite rational algebra in GOPMassMetricSignature). Thus at that fixed radial fraction the limit is strictly positive already from a conservative analytic variance bound. No arbitrary mass distribution or numerical cancellation was used.

For completeness at the true smallest graph radius y=1 itself one obtains Q=(d+1)/W+O(W^-2), B_u/A_u=√(d+1)/√W+O(W^-3/2), hence D_av=W Var_μ(√(1+d))+O(1)>0 for the nondegenerate profile. This is a stronger core divergence but is not needed for the fixed-radius-band claim above. The root phenomenon at any y>1 in the derived band is a finite invariant signature disagreement, detectable on the original quantum expectation construction before any curvature derivative is taken.

## 4. A specific alternative metric completion preserves Lorentzian signature

This pathology is pinned to the source's componentwise expectation-value definition, which it explicitly distinguishes from other possible dressed/quantum curvature constructions. For example retain the actual averaged radial spatial and cross entries g_xx^av=C_R² ε(A_u), g_tx^av=−C_R ε(B_u), but define the lapse square as the positive expectation of the true eigen-lapse N²=1/A_u and reconstruct the time coefficient algebraically:
    g_tt^comp=[ε(B_u)]²/ε(A_u)−ε(1/A_u).
Then the original matrix determinant is −C_R² ε(A_u)ε(1/A_u)<0 exactly. This is a distinct Lorentzian metric prescription with the same two averaged components. The difference from the source g_tt^av is ε(A_u) Var_(μ_A)(B_u/A_u), exactly the term responsible for the signature change. At fixed y>1 it is O(1/W) in a g_tt component otherwise O(W), but its contribution to the determinant is finite because g_xx is O(W). Thus even a seemingly small absolute metric component correction can change its causal character under nearly lightlike cancellation. We do not claim this alternative is uniquely adapted to quantum gauge transformations or derives from their chosen expectation definition; it illustrates a concrete physically meaningful repair and why their precise averaging operation matters.

## 5. Physical scope, source and verification status

The source states that mass fluctuation corrections to **components** are small for its selected family in App.B; the above asymptotics are compatible with that limited dimensional statement, and show why it is insufficient for causal-signature robustness in the large-mass inner region. The central result does not use the source's potentially inconsistent factor of two in the line-element cross term Eq.41 or challenge the Eq.40 operators individually, which are used exactly. Their eigenmetrics retain Lorentzian signature, the ADM/Dirac data and bounded core-area cutoff are not refuted, and our construction is not a proof of signature change for all LQG or all possible expectation prescriptions. It is a rigorous counterexample to automatic Lorentzian validity of their **explicit averaged effective metric** for an admissible sharply mass-peaked single-graph state family; it exposes a physically relevant limitation of neglecting mass fluctuations at component rather than determinant level. The fixed-band result deliberately avoids the first-site discretization/continuum ambiguity.

The accompanying Lean leaf GOPMassMetricSignature verifies exact determinant and completion identities with explicit inverse products and the concrete rational radius threshold. The original-state admissibility and large-mass ensemble limit are analytical. No full Lean proof of the continuum limit and no overextended paper refutation.
