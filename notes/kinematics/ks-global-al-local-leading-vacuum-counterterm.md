[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine local leading vacuum counterterm on growing AL geometry, beyond homogeneous shape tests

The previous scalar vacuum phase result showed the leading coordinate-lattice vacuum divergence depends on homogeneous shape, not volume alone, and can survive as relative coherent geometry phase while reduced matter converges. To address the obstruction rather than merely diagnose it, construct the actual leading local energy-density function of measured commuting geometry operators on the entire growing graph. For any smooth nondegenerate diagonal triad in the prior Gauss-compatible connection class, the scalar ground energy satisfies a rigorous local principal-symbol trace law; the local shape counterterm removes its leading h⁻⁴ contribution. Subleading spatial-gradient counterterms remain open.

## Physical inhomogeneous scalar normal-mode matrix

Use the exact full growing cubic graph, genuine geometry area A_e and vertex volume V_v as in the scalar Hamiltonian. On any good joint geometry outcome they are positive, and the quadratic form is
 H_G=(1/2)π^T A π+(1/2)φ^T B φ,
 A_vv=1/V_v, B=m² diag V+ graph link form ∑ A_e²/sqrt(V_s V_t)(φ_t−φ_s)².
The exact positive oscillator frequency matrix is sqrt(A^(1/2) B A^(1/2)). Define K_h=h² A^(1/2) B A^(1/2), so E_vac=(1/(2h))Tr sqrt(K_h). On the smooth diagonal geometry a_i(x), true AL samples have uniformly A_(v,i)/h²→a_j(x)a_k(x), V_v/h³→a_1a_2a_3. The same is true for any joint spectral outcome uniformly close to the calibrated symbols, including the high-probability geometry windows of the actual quantum packets. Hence K_h is the genuine nearest-neighbor real symmetric positive matrix with coefficients
 diagonal =2Σ_i a_i(x)⁻²+o(1), neighbors in direction ±i =−a_i(x)⁻²+o(1),
uniformly as h→0. For the exact smooth geometry the errors are O(h), and m²h² enters the diagonal with negligible leading weight. All matrices have spectrum in a fixed [0,M] by the uniform positive triad bounds. This formula does not put classical metric values in place of spectral operators before evaluating the actual conditional ground energy.

## Local trace law on the growing graph

For a fixed polynomial P and fixed degree n, diagonal entries (K_h^n)_(v,v) are sums over actual closed paths of length n of the seven-point stencil (the zero-length step represents the diagonal). Each nonzero weight is a product of n bounded coefficients at cells within n lattice steps of v; freezing them at the central smooth a(v) changes each by O_n(h)+o(1), uniformly in v. There are at most 7^n paths, independent of graph dimension. On the finitely translated frozen stencil, return paths are exactly the zero-displacement terms of its n-fold Laurent polynomial
        F_a(θ)=2Σ a_i⁻²(1−cos θ_i),
hence their sum equals (2π)^(-3)∫ F_a(θ)^n dθ. The finite Lean core checks the literal first nontrivial returning path list and count (the second and third moments; no triangular loop hidden in the cubic lattice), and the actual coefficient signs/polynomial. For any fixed n sufficiently fine periodic side lengths prevent wrap alias in these local paths.

It follows by Riemann sums that
   h³ Tr P(K_h) → (2π)^(-3)∫_T³ dx∫_BZ P(F_(a(x))(θ)) d³θ .
The polynomial approximation theorem on compact [0,M] gives the same for sqrt: the eigenvalue trace error in replacing sqrt by P is at most N³ sup error, so after h³ normalization it is uniformly small; the right side obeys the same bound. Therefore the actual full scalar ground energy has the local leading limit
   h⁴ E_vac → ∫_T³ C₀(a(x)) dx ,
   C₀(a)=1/[2(2π)^3]∫_BZ sqrt(4Σ_i a_i⁻² sin²(θ_i/2)) d³θ .
This result requires neither a Fourier-diagonal inhomogeneous background nor a smooth exact covariance of its quantum scalar vacuum. It remains valid uniformly for any family of geometry outcomes whose uniform relative error →0, by the same path-coefficient/freezing argument. Alternatively relative quadratic-form comparison with the true smooth coefficient matrices directly bounds the error in the normalized trace.

## Actual operator leading counterterm and its scope

Define at each vertex local effective positive lengths
     â_i(v)=V̂_v/(h Â_(v,i)),
where the outgoing positive edge areas are calibrated and V is calibrated. These commuting spectral functions approach a_i(x) uniformly on the good geometry windows, since V~h³ a_prod and A_i~h² a_j a_k. Off the good windows use smooth positive floors/clips in a fixed metric compact class to keep the functions globally bounded at each h (their exact choice is immaterial for the good-window assertion). The leading geometry energy operator is the actual local spectral function
       Ĥ_ct^(0)=h⁻¹ Σ_v C₀(â(v)) .
Subtract it from the positive conditional matter Hamiltonian if one chooses this regulator-specific vacuum energy prescription. Because C₀ is continuous on the compact positive metric class and the previous trace limit is uniform on good geometry outcomes,
        h⁴ (E_vac(G)−H_ct^(0)(G)) →0
in probability for the actual growing AL geometry states as well as the true smooth classical spectral sample. This is a local geometric shape-dependent counterterm, not a coordinate-independent constant assigned by hand. In the exactly homogeneous family it reduces to h⁻⁴ C₀(a), and the previously proved m² h⁻² C₂(a) and −m⁴ a_prod log(1/h)/(32π²) terms can likewise be represented by local sums of the same actual spectral lengths, giving O(1) subtracted conditional ground energy for homogeneous data. For varying a(x), those subleading terms cannot yet be asserted sufficient: derivatives of metric/lapse and graph sampling enter additional UV contributions at lower orders.

The point is a constructive partial resolution of the prior obstruction: total volume is not enough across shape changes for this fixed-coordinate regulator, but the leading local vacuum shape density can be read directly from the genuine quantum areas/volumes of the same graph. It does not by itself preserve a nonlinear gravitational constraint algebra or establish a unique physical counterterm. The leading normalized trace limit is a statement on the massive scalar oscillator ground energy; controlling the actual coherent geometric phase after all subleading counterterms would require sharper trace expansions (and choice of physical state/renormalization) rather than merely E_vac/h⁻⁴ convergence.

**Grade:** finite return-path and local coefficient moment certificates in Lean, actual positive matrix/smooth trace approximation and spectral counterterm limit analytical. No full graph build, no claim of solved coupled Hamiltonian anomaly.
