[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual uncompressed renormalized hybrid inflaton: real self-adjoint realizations and positive UV cutoff spectral completion

This follows the dense all-mode uncompressed dressed domain and true original densitization of hybrid-inflaton-full-dressed-domain.md. Work with a symmetric placement of the source coefficients in the stipulated factor-ordering convention, or explicitly the symmetric part of the displayed ordered expression if a displayed nonsymmetric product is read literally. We do not alter the already fixed leading/number pair coefficients or the derived ultraviolet subtraction. On this stated symmetric realization, the result gives self-adjoint extensions in the original Hilbert space, and a generalized positive spectral-measure completion obtainable from the true finite-cutoff Hamiltonians on the full noncompact background. It does not assume the extensions are unique or the cutoff limit is a PVM on the original Hilbert space.

## 1. Real structure of the complete renormalized source domain

Use complex conjugation J in the actual geometry basis, homogeneous scalar coordinate representation and real-mode Fock occupation basis. The normalized actual leading a=F_infty^+/4 is real (Ω0² is real; πφ² and φ² real). It is essentially self-adjoint, so its closure commutes with J. The original exact M factors are positive real volume multiplication. The finite and all-mode linear high squeeze generators K_R,K of the preceding proof are pure imaginary in the real Fock basis, so J K_R J=−K_R and J K J=−K. Consequently the actual controlled dressing U_R=e^(i a⊗K_R), U=e^(i a⊗K) commute with J (both the imaginary exponent sign and K sign reverse). The true background Gaussian spectral test space E_bg and finite occupations are J-invariant; the dressed dense domain and the returned original M^-1/2 dressed domain are therefore J-invariant.

The source full normalized/unnormalized coefficient expression has real matrix in this basis when its symmetric ordering is used: the Λ0 shift is pure imaginary, πφ pure imaginary, their product in the squared bracket in (52a) is real; the (52b) bracket has odd imaginary factor, compensated by the explicit iX^- pair coefficient (X^- real). The other source coefficients and counterterm a² or A M^-1 A are real. Any symmetrization of a displayed formal product preserves this reality. The full cutoff and the dense cutoff action limits of the previous packet therefore commute with J on their proven dressed domains. They are symmetric there for the chosen symmetric placement, with genuine Hilbert action, not just weak forms.

It follows for each finite-cutoff closure and for the full densely defined renormalized closure that the deficiency spaces ker(C*∓i) are antiunitarily identified by J. Equal deficiency indices give self-adjoint extensions in the original uncompressed geometry×scalar×Fock Hilbert space. Real extensions exist by choosing an orthonormal basis e_j of the positive defect and the linear unitary e_j↦J e_j on its defect pairing; this makes the extension domain J-invariant. This argument does not show the defects vanish. It also preserves the real torus-invariant scalar-perturbation translation sector by first restricting to it (J reverses translation momentum, leaving the zero subspace invariant, and the equal pair coefficients and controlled squeeze commute with translations).

The result applies to both original and normalized densitization operators independently. It is not an assumption that unbounded congruence automatically maps every self-adjoint extension to another.

## 2. Exact moving-core approximation gives spectral tightness for the full uncompressed cutoff operators

Let C_R be any real self-adjoint realization extending the actual symmetric renormalized finite-cutoff expression, with true free spectators and full noncompact background. Let C denote the full renormalized symmetric operator on the dense actual original dressed domain D of the preceding packet. For each f=M^-1/2 U ψ∈D there is the proven moving core f_R=M^-1/2 U_R ψ in the actual finite-cutoff domain, with
```
f_R→f,  C_R f_R→C f
```
in the original uncompressed Hilbert norm. These limits only use the explicit source cutoff action, so hold for every chosen extension C_R. In particular ||C_R f_R|| is bounded, and for its spectral projector E_R on a tail we have
```
||E_R({|λ|>L}) f|| ≤ ||f−f_R|| + L^-1 ||C_R f_R||.
```
Thus fixed f∈D has uniformly tight actual cutoff spectral measures at late R; each finite collection of earlier R also has tight measures. By Hilbert density and spectral projection contractions, the same tightness holds for every original Hilbert vector f (approximate it once by f'∈D). This is stronger than merely a formal weak limit of resolvents that could lose spectral mass. It uses the real UV subtraction and dressed-domain proof; bare source probes did not have the corresponding uniform graph action.

Take a countable dense complex rational linear subspace of the separable true Hilbert space H. By tightness and weak compactness of scalar finite measures (use the positive diagonal measures, then polarization), select a single sequence R_j→∞ along which all its actual cutoff spectral pairing measures converge weakly. Boundedness of the total pairing variations by ||f||||g|| extends their limit to every pair f,g∈H. The resulting weak measure defines a normalized positive operator-valued measure F on R by Riesz representation of each bounded positive sesquilinear pairing:
```
〈f,F(B)g〉 = lim weak-measure pairings 〈f,E_(R_j)(·)g〉(B).
```
Here the limit means the measure determined by weak convergence; pointwise convergence on B is only asserted at continuity sets of the limiting pairing measure, not for arbitrary B. Positivity, countable weak additivity and F(R)=1 follow from the scalar limits and polarization. Reality persists because the actual cutoff extensions are real. The same proof can be made within the original zero translation momentum sector. F is a genuine positive spectral readout on the true original Hilbert space after removal of the ultraviolet cutoff along this sequence. Nothing so far shows it is a projection-valued measure.

## 3. Dilation extends the exact full renormalized operator, not just its low moments

Use the minimal Naimark dilation of normalized F: an isometry I:H→K and a PVM P on K with F(B)=I*P(B)I, whose range-generated continuous spectral vectors g(P)Ih are total. Define the self-adjoint operator Ĉ=∫ λ P(dλ). We prove the dilation contains the exact full uncompressed renormalized graph, not just a moment resemblance.

For f∈D choose the moving actual f_R above. Weak convergence of the scalar spectral measures of f_R to those of f holds for every bounded continuous multiplier (uniform norm bound, f_R−f→0), so by lower semicontinuity of the second moment,
```
∫ λ² 〈f,F(dλ)f〉 ≤ liminf ||C_(R_j) f_(R_j)||² = ||C f||².
```
Hence If∈D(Ĉ). For every h∈H and continuous compactly supported bounded g, the actual cutoff pairing identities give
```
〈h, ∫ λ g(λ) F(dλ) f〉
 = lim_j 〈h, g(C_(R_j)) C_(R_j) f_(R_j)〉
 = 〈h, ∫ g(λ) F(dλ) C f〉.
```
The first equality uses the bounded continuous multiplier λg(λ) and f_R→f; the second is the genuine source vector convergence C_R f_R→C f and weak spectral pairing convergence for g. In the dilation this reads
〈conj(g)(Ĉ) I h, Ĉ I f−I C f〉=0.
The indicated spectral vectors are total in the minimal dilation (approximate its projection-generated span by bounded continuous spectral functions with respect to their scalar measures). Therefore
```
Ĉ I f=I C f   for every f∈D.
```
This proves the dilation extends the entire actual uncompressed renormalized operator graph. It also implies equality of the second moment above after the fact, not just a lower semicontinuity inequality.

The original cutoff unitary matrix elements converge to the compressed true unitary of the dilation:
```
〈f, exp(-iτ C_(R_j))g〉 → 〈I f, exp(-iτ Ĉ) I g〉
```
for every fixed τ, and uniformly on compact τ intervals. The latter follows from tightness, truncate spectral measures to |λ|≤L then the functions exp(-iτλ) are equicontinuous in τ there; a finite τ mesh and tail control give the uniform result. Thus a bona-fide positive spectral completion of the entire uncompressed original UV-renormalized expression is obtained from actual symmetric cutoff extensions, including full normalized/unnormalized alternative constructions if selected separately. This does not claim an autonomous unitary on H when the compressed generalized measure is not projection-valued.

## 4. Physical zero-shell use and remaining decision

For every positive bounded zero-energy window r_ε(E) (e.g. spectral hard window or Abel/Gaussian), matrix pairings from the actual cutoff sequence converge to those of F at continuity sets (always for bounded continuous Abel/Gaussian, hard window if limiting endpoints have zero atom). At each finite resolution the result is a positive physically interpretable spectral readout of the original complete normalized or unnormalized renormalized source, with original-domain graph compatibility proved above. If a selected limiting scalar spectral sector has a finite continuous density at E=0, the ordinary raw normalized windows give its positive associated zero pairing; such density/existence is not established here. A subsequence, any selected extensions and their generalized limit can affect the exact zero rigging. No equality of all such positive generalized spectral completions or projection property is proved.

The main new closure is thus beyond finite background approximations: full-renormalized true densely defined graph, existence of self-adjoint realizations, and a positive cutoff-compatible spectral dilation that exactly extends that graph, with no loss of mass in the UV removal. Essential self-adjointness, convergence of the entire cutoff family in the original Hilbert space, physically preferred realization and raw zero spectral density of the actual inflationary constraint remain to be decided.

Lean boundary: HybridInflatonFullRenormalizedSpectralCompletion.lean checks finite symmetric-placement, original inverse-congruence, spectral source-image and positive-tail identities. Equal deficiency, tightness, POVM extraction, minimal Naimark dilation and vector graph extension are analytic proofs.
