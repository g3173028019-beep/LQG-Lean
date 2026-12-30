[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine quantum shape mismatch in the intermediate area window

The four globally dual-sewn Gauss intertwiners of the twisted-ring construction are unit quantum states, not eigenstates of a length. On precisely these states, actual *quantum* squared lengths for the common AC side concentrate with ratios 1 : 4/3 : 8/3 : 3. In particular, two macroscopic shape outcomes are distinguishable on a single preparation with probability tending to one. This statement is for the selected physical-intertwiner channel inside the four-vertex EPRL construction, not a probability assigned to it by the signed spin-foam path integral.

## Specify the operator and units

Set flux units to one. Let T=n³, J=T/2, and let h lie in n^(2+ε) ≤ h ≤ n^(5/2−ε). Corners have integer s=s_i(n)~n sqrt(1+y_i²)/2. Assume this band nonempty. On each copy of Inv(V_J⊗V_J⊗V_s⊗V_h), put Q=(J_A×J_C)·J_s, the RAW triple with V²=2|Q|/9 at the classical symbol. Let K=J_h·J_s and define the positive grasp X=Σ_a((J_h×J_s)_a)²=C_h C_s−K²−K, with C_j=j(j+1). The minus K is the commutator correction; replacing it by zero needlessly changes the exact operator. Take the positive symmetric squared-length observable

    L² = 2 |Q|_+^(-1/2) X |Q|_+^(-1/2).

The inverse acts by zero at the zero eigenspace and by the genuine inverse square root on every nonzero eigenvalue. There is no n-dependent discarded spectral window. This is one explicit quantization of the Euclidean face-pair edge length 2|A_h×A_s|²/|Q|, not an assertion that every quantum length prescription agrees.

## A uniform genuine spectral gap justifies using the inverse

Recouple the two heavy spins and the two light spins through the common ℓ=h+m, −s≤m≤s. The imaginary, antisymmetric zero-diagonal Jacobi matrix for Q, up to basis signs, has adjacent magnitude

    a_ℓ = sqrt([ (T+1)²−ℓ² ] ℓ² [ (h+s+1)²−ℓ² ] [ ℓ²−(h−s)² ]) / (4 sqrt(4ℓ²−1)).

This is the two-Heron angular-momentum recursion (see [Bianchi and Haggard, Appendix A](https://arxiv.org/pdf/1208.2228)); here the convention is fixed independently by Q=(i/4)[(J_A+J_C)²,(J_C+J_s)²], whose four-half-spin matrix element has magnitude sqrt(3)/4. Do not include the extra 2/9 squared-volume normalization in this Q. Dividing a_ℓ by (Th/4) sqrt((s+m)(s−m+1)) gives the exact product

    sqrt((T+1)²−ℓ²)/T × (2ℓ)/sqrt(4ℓ²−1)
      × sqrt((2h+s+1+m)(2h+m−s))/(2h).

Every factor differs from one by O(1/T+h²/T²+(s+1)/h). By the two-diagonal row sum, in the identified (2s+1)-space, ||Q/(Th/2)−J_y^(s)|| ≤ C s (1/T+h²/T²+(s+1)/h)=o(1), in ABSOLUTE spin units, uniformly over this subband. The endpoint errors s²/h and s h²/T² go to zero by the strict exponents in the statement. The matrix has odd size, nonzero Jacobi edges, and anticommutes with alternating signs: its zero is exact and simple. The nonzero absolute spectrum therefore starts at least at (1−o(1))Th/2 by the finite-dimensional min-max principle. This bound, rather than an assumption about near-zero volume levels, controls the true inverse.

## Uniform concentration despite the noncommuting sandwich

Fix a corner. Write ψ for its four-spin coherent product before group averaging, P for compact Gauss averaging, and Ψ=Pψ/||Pψ||. The preceding exact closure construction bounds ||Pψ||² above and below by constants times 1/(T sqrt(h)). Let q=Q/(Thn), C=X/(h²n²), with real classically evaluated q_*, c_* from the unit normals, using j rather than sqrt(C_j) for their oriented area. Thus |q_*|→y_i/4 and c_*→y_i²/4, uniformly. Set f(q)=|q|_+^(-1/2). On the invariant space the spectral result gives ||f(q)||=O(sqrt(n)), while ||C||=O(1). Globally q has at most polynomial norm.

For clarity, the estimates survive the projection. In the local pole basis at a coherent direction u, a bounded word of centered components J_a−ju_a takes the at-most-k-excitation space into the at-most-(k+1) space with norm O_k(sqrt(j+1)), by the exact ladder coefficients. Expand each occurrence of q−q_* and C−c_* on these spaces. Terms in q with only the small-spin component centered use the ACTUAL heavy cross, |J²u_A×u_C|=O(Th), not O(T²). Terms with a heavy fluctuation cost at worst O_k(sqrt(T)/h), and the former cost O_k(1/sqrt(n)). For C expand K and K²; the Casimir shifts and the extra K are smaller than this error. Each centered factor thus gives O_k(n^(-1/2)) on bounded excitation levels, each uncentered C or q stays bounded there. In particular any fixed noncommutative word containing r centered factors has norm ≤C_word n^(-r/2) on ψ. All invariant factors commute with P, so on Ψ the same estimate loses at most ONE common polynomial factor (T sqrt(h))^(1/2), regardless of word length. Taking arbitrarily high fixed moments and using spectral interpolation gives ||(q−q_*)Ψ||+||(C−c_*)Ψ||=O_δ(n^(-1/2+δ)) for every δ>0.

It remains necessary to control the OUTER inverse after the noncommuting X insertion. Choose a small fixed a>0 such that |q_*|>3a at all four corners, and bounded Lipschitz g equal to f for |q|≥a; smooth it on |q|<a only. The norm of (f−g)Ψ is smaller than any specified inverse polynomial by the high q-moments, the fixed separation from zero, and ||f||=O(sqrt(n)). To bound (f−g)C gΨ, first approximate gΨ by P_d(q)Ψ, the Taylor polynomial around q_* of arbitrary fixed high degree. On the near spectral interval g=f is analytic with uniformly bounded fixed-order derivatives. The remainder is bounded by a fixed constant times |q−q_*|^(d+1); outside that interval use q's global polynomial norm and an arbitrarily high moment. The norm error can thus be made O(n^(-M)) for each M by first choosing d and then the tail moment. For the low interval E=1_{|q|<a}, spectral calculus gives

    ||E C P_d(q)Ψ|| ≤ (2a)^(-r) ||(q−q_*)^r C P_d(q)Ψ||
                     ≤ C_(r,d) (T sqrt(h))^(1/2) n^(-r/2).

Polynomial coefficients are uniformly bounded in n, as |q_*| stays in a compact set disjoint from zero. Arbitrarily large r absorbs both the projector loss and the inverse growth. Hence replacing BOTH inverses by g in f C f acting on Ψ changes the vector by O(n^(-M)) for arbitrary M. Boundedness, Lipschitz control and the individual concentration now yield

    || [L² / (2hn/T) − c_*/|q_*|] Ψ || = O_δ(n^(-1/2+δ)).

This is RMS control of a single positive observable, not an attempted joint measurement of noncommuting Q and X. Inserting the exact twisted-ring normals gives L²/(2hn/T)→y_i in probability, y=(1/4,1/3,2/3,3/4). Separate commuting corner meters then give the limiting ratio 3 between the fourth and first reconstructions of the same central side (the first denominator stays away from zero with probability tending to one). The conclusion requires s integer as here and the strict window stated. It neither discards the central exact zero mode nor proves dominance, absence, or stationary integration of these twisted histories in the unrestricted foam.

The Lean file checks the elementary Heron factorization, normalization and limiting ratios, not the operator-norm estimates. The independent small-matrix numerical replay checks the actual recoupling spectrum against the uniform Jacobi comparison, not the four-vertex amplitude.
