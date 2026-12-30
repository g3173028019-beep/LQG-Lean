[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massless homogeneous LQC: true undensitized threshold Weyl function, momentum-integrated ordinary zero rigging and precise densitized equivalence

Use the m=0 specialization of the genuine original homogeneous LQC constraint in Fernández-Méndez–Mena Marugán–Olmedo, arXiv:1307.5222v2 Eqs. (39),(41)–(46), on its actual positive v=4n volume semilattice. The massless specialization is an actual model of that quantization; no inhomogeneous perturbation or new matter potential is inserted. The preceding massive result supplied ordinary raw zero spectral rigging of fixed actual large-volume wave channels but not its equivalence to the original densitized physical norm. Here solve a different genuine massless threshold problem, keeping the exact regularized inverse-volume eigenvalues. At fixed nonzero scalar momentum the undensitized real signed zero threshold is log-periodic; ordinary group averaging of genuine scalar momentum wave packets nevertheless has a regular positive zero density, exactly matching the densitized physical pairing on a precise dense class by the original inverse-congruence map.

## 1. Original operators and exact scalar Fourier/volume row

In these units the common overall 8πG factor in the original source constraint is divided out. Put a=12πG, V_n=V_* n, V_*=4·2πγG√Δ and B_n=the actual original positive regularized inverse-volume eigenvalue, B_n=(V_* n)^−1[1+O(n^-2)] with full analytic inverse-power expansion from Eq. (42). Write c=a/V_*. The genuine original homogeneous geometry row is
```
(J₀ f)_n=2n² f_n−t_n f_(n+1)−t_(n-1)f_(n-1),
t_n=(n+1/2)√[n(n+1)],   t_0=0 .
```
Take scalar Fourier momentum p real. The original densitized and undensitized operators are respectively
```
D(p)=p²−a J₀ ,
C(p)=B^(1/2) [p²−a J₀] B^(1/2).
```
For C(p) the actual off-diagonal Jacobi coefficient is h_n=a t_n√(B_n B_(n+1))=c(n+1/2)(1+O(n^-2)), positive, and h₀=0. It is essentially self-adjoint on finite-support sequences by the same original block deficiency/current proof (here scalar one-dimensional): summing imaginary current through N and divergence of Σ1/h_n for h_n=O(n) excludes a nonzero nonreal square-summable defect with left row satisfied. Denote its unique closure by the same symbol. The direct integral over scalar p is the actual full massless undensitized closure. Indeed on compact p intervals C(p)=C(0)+p²B with uniformly bounded perturbation hence common graph norm equivalent to that of C(0); first truncate p to compacts and then use the scalar Fourier smooth functions times finite-support volume graph approximation to obtain the actual original finite-volume×scalar-Schwartz core. In particular no p-dependent choice of reflecting domain is made.

In the following p is in any fixed compact subset of R excluding 0; ν=|p|/√a>0. Convert the actual spectral equation (C(p)−E)ψ=0 on the tail by
```
χ_n=√n B_n^(1/2) ψ_n .
```
The genuine exact row is
```
L_ν χ_n := (n+1/2)χ_(n+1)+(n−1/2)χ_(n-1)−2nχ_n+(ν²/n)χ_n
          = E χ_n/(a n B_n).
```
At n=1 the absent lower term means χ₀=0. This follows by substituting B^(1/2)ψ=χ/√n into the exact J₀ row; in particular the lower step at n=1 remains zero and all actual B factors are retained. If applying the approximate equation to an arbitrary sequence χ, deletion of the right side yields the true original Hilbert residual multiplied by the bounded positive scalar a√(nB_n). Thus residual estimates in this exact transformed row control actual original Hilbert residuals directly.

## 2. Actual fixed-momentum zero tail and true regular boundary basis

For E=0 the transformed equation contains the genuine inverse-square term in its exact difference form. The approximate columns χ_n^±=n^(±iν) have residual O(n^-3):
```
n[(n+1)^s+(n−1)^s−2n^s]
  + ((n+1)^s−(n−1)^s)/2 +ν² n^(s−1)
 = (s²+ν²)n^(s−1)+O(n^(Re s−3)),
```
by the true coefficients and ordinary Taylor; the leading term vanishes for s=±iν. The estimates are uniform on compact ν away from 0. The approximate two-row basis with columns (χ_n^±,χ_(n-1)^±) has inverse norm O(n) (determinant magnitude 2ν/n+O(n^-2)). Conjugate the real source companion transfer by this basis; the residual divided by n+1/2 is O(n^-4), so the resulting transfer is I+O(n^-3). Its tail product converges invertibly and uniformly in the compact parameter. Thus there are true normalized zero solutions u_± for the original Hilbert coordinate ψ, with
```
u_±(n)=n^(±iν)[1+O(n^-2)],    u_-=conj(u_+).
```
We used B_n^-1/2 n^-1/2=√V_*[1+O(n^-2)] and chose constant amplitude one in ψ. More precisely in χ the tail coefficients relative to n^(±iν) differ from their limits by O(n^-2) and vary from n to n+1 by O(n^-3), so the error from each leading column has neighboring difference O(n^-3). The normalization also ensures, for the actual positive-link boundary form W_n(f,g)=h_n[f_n g_(n+1)−f_(n+1)g_n],
```
W(u_-,u_+)=2i cν =2iγ_p .
```
Indeed this W is exactly constant on the real zero solutions and its asymptotic limit is h_n~cn times 2iν/n. γ_p>0. The construction gives actual continuous p dependence, since each finite row and the uniformly absolutely summable corrected transfer products have this dependence.

Let f(p,n),g(p,n) be the genuine real zero-energy fundamental columns normalized by f₁=1 and the true left row for f, and g₁=0,g₂=1/h₁. Then C(p)f=0 and C(p)g=e₁, in finite-row distributional sense, and W(f,g)=1. In the exact tail basis write
```
f=A(p) u_+ + conj(A(p))u_-,
g=Bc(p) u_+ + conj(Bc(p))u_- .
```
Here Bc is a scalar coefficient, distinct from the volume inverse eigenvalue B_n. The nonzero f gives A≠0. The real source current implies
```
1=W(f,g)=−4γ_p Im[conj(A) Bc],
b(p)=Bc/A=b_R(p)−i d(p),    d(p)=1/(4γ_p |A|²)>0 .
```
All these functions are continuous in p on each chosen compact, with d strictly positive and finite there. The true fixed-p source has no Hilbert zero eigenvector: its real regular solution has nonzero oscillatory coefficients n^(±iν), and its square sum diverges (on successive intervals of fixed multiplicative length in n, the phases vary by an entire period and a definite fraction of the sequence has nonzero mean square). The same holds for any nontrivial complex combination of the two tail columns; no square-summable zero solution is omitted.

## 3. Genuine nonreal soft-threshold matching to the original regular boundary

Let E=r z with r↓0 and fixed Im z>0. The transformed leading differential comparison in the actual large-volume variable x=√n is
```
n χ''(n)+χ'(n)+(ν²/n)χ(n) = (E/c)χ(n),
equivalently χ_xx+(1/x)χ_x+(4ν²/x²)χ=(4E/c)χ .
```
Its decaying nonreal exterior solution is K_(2iν)(2√(E/c)√n), where the principal √ has strictly positive real part. We use it only to build a controlled trial for the **exact** original discrete row. The standard I-series and K connection (NIST DLMF §§10.25,10.27,10.30, and the decaying integral representation §10.32) give the small-argument expansion, uniformly with ν on our compact:
```
K_(2iν)(2√(E/c)√n)
 = C_- n^(-iν)[1+O(rn)] + C_+ n^(iν)[1+O(rn)],
C_-=(1/2)Γ(2iν)(E/c)^(-iν),
C_+=(1/2)Γ(−2iν)(E/c)^(iν) .
```
The powers use the upper-half-plane logarithm of E. Both C_± have modulus bounded above and below on the compact parameter set and fixed ray. Their ratio
```
q=C_+/C_-=[Γ(−2iν)/Γ(2iν)](E/c)^(2iν)
```
has modulus exp(−2ν arg z)<1, uniformly below one.

The interior zero-source combination g+m_trial f matches this exterior ratio by choosing
```
m_trial=(q conj(Bc)−Bc)/(A−q conj(A)) .
```
Because A≠0 and |q|<1, it is uniformly bounded on the compact parameter set. Equivalently with R=q conj(A)/A, |R|<1,
```
m_trial=−b_R + i d (1+R)/(1−R).
```
Our normalization f₁=1,g₁=0 means its trial first component is exactly m_trial.

We justify the matching and its spectral error in the original discrete Hilbert space, not a scattering inference from the continuum comparison. Choose N=r^-1/2 (rounded to an integer) and a smooth fixed blending cutoff on n/N, zero for n≤N and one for n≥2N. Inside use ψ=g+m_trial f. Outside use the Bessel solution multiplied by B_n^-1/2 n^-1/2 and by the scalar factor that makes its transformed χ coefficients equal the tail coefficients of g+m_trial f: explicitly (conj(Bc)+m_trial conj(A))/(√V_* C_-). These coefficients and this normalization are uniformly bounded. In the shell N≤n≤2N their transformed χ difference is O(rN+N^-2), with adjacent difference O(r+N^-3), by the small-argument Bessel expansion including its derivative and the actual corrected zero-column tail difference established in §2. Denote the blended original sequence by y_trial. It is in the true C(p) domain: finite part arbitrary, exterior has exponential exp(−const_z√(rn)) decay at each fixed nonreal E so graph cutoff approximation on original sequences applies.

Here is the actual Hilbert residual estimate for r_trial=(C(p)−E)y_trial−e₁.

* In the interior the zero equation and source e₁ are exact, so residual is just −E y_trial and its norm up to 2N is O(r√N).
* Outside, replace the central symmetric differences in L_ν by nχ''+χ'. The exact Taylor remainder is bounded by C[n sup_near |χ''''|+sup_near |χ'''|]. Also E/(a nB_n)−E/c=O(r n^-2). For N≤n≤r^-1 the genuine nonreal small-argument Bessel solution has derivative bounds O_j(n^-j) and bounded amplitude from the I-series and its derivatives. Thus the exterior residual is O(n^-3+r n^-2), with squared-sum norm O(N^-5/2+rN^-3/2). For n≥r^-1 use argument 2√(z/c)√(rn), whose real part is positive; the integral representation of K gives every fixed derivative in rn bounded by a polynomial times exp(−c_z√(rn)) on rn≥1, uniformly over compact ν. Consequently χ^(j)(n)=O(r^j times that decaying factor) and the squared-sum residual in this far part is O(r^(5/2)). All estimates are in the true transformed difference row; its multiplication by a√(n B_n) is bounded, so these give the same true original Hilbert norm estimates.
* The commutator with the blending cutoff has actual coefficients proportional to n times first neighbor differences of the cutoff and of the matched difference, and n times its second cutoff difference (plus the order-one coefficient asymmetry). Using |Δcutoff|≤C/N, |Δ²cutoff|≤C/N², difference O(rN+N^-2) and adjacent difference O(r+N^-3), the shell pointwise bound is O(r+N^-3). Its norm is O(r√N+N^-5/2).

At N=r^-1/2 all these are o(√r), in fact the leading displayed bound is O(r^3/4). Integer rounding or using n±1 at the shell boundaries does not affect these estimates. They are uniform in p on compact nonzero supports.

Denote the actual local Weyl resolvent m_p(E)=⟨e₁,(C(p)−E)^−1 e₁⟩. Comparing actual resolvent vector and y_trial gives, by self-adjointness,
```
|m_p(E)−m_trial| ≤ ||(C(p)−conj E)^−1 e₁|| ||r_trial||
                = [Im m_p(E)/Im E]^(1/2) ||r_trial|| .
```
The equality uses the actual spectral theorem for the original unique Jacobi closure. Since m_trial bounded and ||r_trial||/√r=o(1), this inequality itself first bounds m_p uniformly (solve x≤C+o(1)√x), then proves m_p−m_trial=o(1). No prior local threshold density estimate or assumed resolvent bound O(r^-1/2) is needed. Therefore the exact original fixed-p Weyl asymptotic is
```
m_p(r z)=−b_R(p)+i d(p)[1+η_r(p) z^(2iν)]/[1−η_r(p) z^(2iν)]+o(1),
η_r(p)=[Γ(−2iν)/Γ(2iν)] c^(−2iν) [conj A(p)/A(p)] r^(2iν).
```
The error tends to zero uniformly on fixed compact nonzero p supports and fixed nonreal z. The phase rotates logarithmically as r→0; the ordinary single-fiber Weyl value on this ray generally has no limit. This is the true fixed-momentum massless spectral threshold of the original undensitized B-weighted source, not of a constant-coefficient model or a different self-adjoint extension.

## 4. Ordinary raw zero spectral density after actual scalar momentum integration

A physical normalizable scalar momentum probe in the full original massless model is not a single p eigenvector. Take first fixed probes F(p)=F₁(p)e₁ with F₁∈L² compactly supported away from p=0. The full original direct integral Stieltjes pairing is the integral of |F₁(p)|² m_p(E). In the previous exact asymptotic write η_r(p)=η₀(p) exp(2iν(p)log r). For fixed Im z>0 and compact support, the Cayley ratio expands in a uniformly absolutely convergent series
```
[1+η_r z^(2iν)]/[1−η_r z^(2iν)]
 = 1+2 Σ_(l≥1) [η₀(p) z^(2iν(p))]^l exp(2i l |p| log r/√a).
```
For each l≥1 the genuine p integral tends to zero by the ordinary Riemann-Lebesgue lemma: split the compact support into signs of p, ν is exactly linear on either half-line, and its coefficient function is integrable (continuity and uniform bounds of d,η₀). The series tail is bounded by a geometric ratio uniformly below one. Hence
```
⟨F,(C−r z)^−1 F⟩ →
 ∫ |F₁(p)|² [−b_R(p)+i d(p)] dp .
```
In particular the imaginary limit is independent of z. The oscillatory fixed-momentum threshold is averaged by the genuine normalizable physical scalar momentum wave packet, not by changing the original domain or manually averaging the energy resolution.

This extends to any actual finite-volume supported probe F_n(p)∈L²(dp) with joint compact p support away from zero. For each fixed p and nonreal E, let f_n(p,E),g_n(p,E) be the finite-row fundamental polynomials (f₁=1, g₁=0, g₂=1/h₁), real for real E. The exact Jacobi resolvent matrix is
```
R_p(E)_(n,m)= f_min(n,m)(p,E) [g_max(n,m)(p,E)+m_p(E) f_max(n,m)(p,E)] .
```
It follows directly from the true W(f,g)=1 and the source jump at n=m, with the square-summable tail fixed by the original resolvent first column. On a fixed finite set of volumes f_n(p,E),g_n(p,E) converge to their real zero values uniformly on compact p. The term independent of m_p approaches a real Hermitian matrix and does not contribute to the imaginary scalar pairing; boundedness of m_p proves convergence of the remaining finite coefficients. Apply the same momentum phase averaging to the weights
```
F_phys(p)=Σ_n f_n(p,0) F_n(p).
```
Thus for every such genuine F,
```
lim_(r↓0) Im⟨F,(C−r z)^−1 F⟩ = ∫ d(p)|F_phys(p)|² dp .
```
Polarization gives the corresponding positive sesquilinear form for two probes.

This proves the **ordinary normalized raw zero spectral-window** density, not just an Abel value. For μ_F the genuine spectral measure, the above bound at z=i gives μ_F([-r,r])≤2r Im⟨F,R(ir)F⟩=O(r). Rescale σ_r(S)=r^-1 μ_F(rS). Local vague compactness follows from this linear central mass bound. The positive Stieltjes kernel Im z/|x−z|² has uniformly negligible large-|x| tails in these rescaled measures: dyadic shells up to a fixed original small energy radius contribute O(1/L) beyond L, and outside that radius the original total mass contributes O(r). Every subsequential vague limit has imaginary Stieltjes transform the displayed constant for each Im z>0. Uniqueness of the Stieltjes transform with the finite ∫(1+x²)^−1 weight identifies the unique limit as Lebesgue measure with that constant divided by π (its Poisson kernel integral on the real line is π). Consequently the full σ_r converge vaguely to that constant-density measure, with the same tail control. This proves sharp symmetric and one-sided zero windows (no limiting boundary atoms), Gaussian and Abel, and other usual normalized positive bounded approximate identities with controlled tails. Their genuine unscaled raw zero pairing is
```
η_und(F,G)= (1/π) ∫ d(p) conj(F_phys(p)) G_phys(p) dp .
```
One may multiply by the common conventional 2π lapse-average normalization and restore the original 8πG scale equally for both constraints. This proof uses actual fixed original Hilbert probes, not a moving family of initial volume samples.

## 5. Exact densitized massless interior spectral density for the same physical fibers

Now compare with the original actual D(p)=p²−a J₀. Its tridiagonal operator J₀ on finite support is essentially self-adjoint. Here an elementary proof is available in the same actual χ coordinate: for a nonreal geometry spectral parameter near a fixed real κ>0 choose ν=√κ complex with sufficiently small nonzero imaginary part, and use the two approximate n^(±iν) columns exactly as above for the genuine J₀ row after f=χ/√n. The two-column inverse and residual transfer estimates become O(n^(1+η)), O(n^(-3+2η)) respectively for |Im ν|≤η<1/4. The tail corrections yield true basis asymptotic to n^(±iν) in χ and therefore n^(-1/2±iν) in the actual densitized Hilbert coordinate. Exactly one decays sufficiently for ℓ², the other is not ℓ², giving the limit-point property at infinity for a nonreal parameter. The regular lower row is fixed; hence J₀ has its unique self-adjoint closure. These corrected transfer estimates and basis solutions depend continuously on complex spectral parameter up to the positive real values in compact subsets away from zero, by the uniformly summable transfer products. The full D=p²−aJ₀ is then the genuine strongly commuting direct-integral self-adjoint operator, with ordinary original tests a graph core by spectral/compact p approximation.

At the real p≠0 zero of D(p) choose its regular left zero solution f^d with first component 1. The true original B-congruence at zero gives exactly
```
f_n^d = B_n^(1/2) f_n / B_1^(1/2).
```
Its coefficients in actual densitized tail basis u_±^d∼n^(-1/2±iν) are A_d=A/(√V_* √B_1) and its conjugate. The genuine D(p) positive-link Wronskian of these densitized zero columns is 2i aν=2i γ_p^d. As in §2, normalize the densitized source companion with W=1. Its negative imaginary coefficient ratio thus has magnitude
```
d_d(p)=1/(4 aν |A_d|²)= B_1/(4 cν |A|²)=B_1 d(p).
```
This is not yet a density until we take the actual resolvent boundary. For the D(p) spectral variable E in the upper half-plane near 0, the J₀ parameter is κ=(p²−E)/a in the lower half-plane. The genuine ℓ² Weyl tail is the n^(-1/2−i√κ) branch (Im√κ<0). By the uniformly convergent complex transfer construction just explained it tends continuously to the real outgoing minus-tail branch at E=0, with actual finite-volume Cauchy data. In the true f^d,g^d basis, ratio of plus/minus coefficients tends to zero. The same exact Weyl quotient thus gives m_d(p,0+i0)=−Re b_d(p)+i d_d(p). This boundary convergence is uniform on compact nonzero p sets (actual A_d≠0 there protects the boundary denominator). In particular the ordinary actual massless densitized source density at zero is d_d(p)/π times the rank-one regular zero column on any finite volume set, by the same Jacobi Green kernel formula. It holds uniformly for fixed nonreal scaling E=r z, and with the previous central-mass argument gives the genuine actual ordinary normalized zero filter pairing of fixed compact-support scalar/volume probes
```
η_d(F_d,G_d) = (1/π) ∫ d_d(p)
          conj[Σ_n f_n^d(p) F_(d,n)(p)]
                   [Σ_n f_n^d(p) G_(d,n)(p)] dp .
```
Thus the densitized construction is using its actual local interior spectral representation, not imposing a substitute norm. The zero threshold here is interior of the massless densitized gravitational spectrum at p²/a>0, while for the original undensitized fixed fiber it is a true endpoint with logarithmic phase; comparison of the two bare single-fiber spectral limits would be incorrect.

## 6. Actual ordinary physical zero norm equivalence and exact initial data readout on this dense class

For a genuine undensitized test F of the stated class, define the corresponding original densitized test by
```
F_d=B^(-1/2) F       (pointwise original volume multiplication).
```
This maps the finite-volume-supported compact scalar momentum class bijectively onto itself; no use of unbounded multiplication on arbitrary Hilbert vectors. Use the exact f^d relation and d_d=B_1 d to obtain literally
```
Σ f_n^d F_(d,n)=B_1^(-1/2) Σ f_n F_n,
η_d(B^(-1/2)F,B^(-1/2)G)=η_und(F,G).
```
Thus the ordinary raw group-averaged **full massless homogeneous** physical pairing agrees exactly under the precise original inverse-congruence map on this dense true test class, choosing the same common lapse normalization. The proof retains the actual original B eigenvalues, exact boundary volume and source transfer rather than identify formal continuum scattering modes. Momentum p may be restricted to positive or negative frequency; it is an exact original conserved Dirac observable. The positive completion of these classes is isometric to L² of the chosen nonzero p sign with measure d(p) dp/π, represented by the true regular first-row amplitudes F_phys(p). Density of such physical amplitudes follows since f₁=1 and arbitrary compactly supported L² scalar momentum probes on that first row appear. On the densitized side the analogous representative is B_1^-1/2 F_phys and the measure is B_1 d(p)/π. Multiplication by bounded functions of p gives identical physical matrix elements under the established isometry. The sign sectors can be combined orthogonally, or the usual single chosen scalar-frequency sign may be retained.

The zero-shell generalized volume solution at each p is the true regular column f(p,n) (respectively the exact transformed f^d), so the positive norm gives a genuine initial-volume dictionary for this solved massless model. No need to assign a separate arbitrary phase to each fixed-p undensitized oscillatory single-fiber threshold. The ordinary full scalar momentum averaging itself yields the equality. Compact supports may approach p=0 through the dense union of supports proved here; no additional threshold atom/physical sector concentrating solely at p=0 is proved or ruled out by this compact-away-from-zero calculation. Likewise this precise original test-class equivalence does not claim all imaginable distributional rigging prescriptions on every test space coincide. The final Hilbert completion meant here is of the demonstrated positive ordinary rigging.

## Scope

Actual original massless homogeneous LQC on the stated positive semilattice has the explicit nonreal fixed-momentum logarithmic threshold Weyl behavior, a genuine regular positive ordinary undensitized zero-shell spectral density for fixed normalizable scalar momentum probes, exact original local spectral initial-volume dictionary, and equality with the genuine densitized physical pairing on the stated dense nonzero-momentum class. No arbitrary energy-resolution phase average or signed operator extension is needed. This does not solve the distinct fully massive homogeneous local zero-kernel equality or the full noncommuting hybrid inhomogeneous signed UV constraint. Lean verifies exact original row conversion, finite Bessel/threshold phase and current arithmetic, trial matching normalization and physical pairing map; actual discrete asymptotic/transfer construction, residual Stieltjes estimates, ordinary rigging and spectral equivalence are analytic.
