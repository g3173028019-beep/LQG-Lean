[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massless LQC ordinary zero rigging through scalar momentum p=0: exact logarithmic endpoint and uniform densitized equivalence

Continue the genuine original massless homogeneous LQC result in lqc-massless-original-undensitized-momentum-zero-rigging.md (arXiv:1307.5222v2 Eqs. (39),(41)–(46)). That packet proved true fixed-nonzero-p undensitized logarithmic phase Weyl asymptotic, ordinary positive raw zero density after integrating normal scalar momentum probes, and exact equality with the actual densitized source positive pairing on compact momentum supports away from zero. Here resolve the zero-momentum degeneracy on the **same actual original quantization**, where the two n^(±iν) comparison columns coalesce and fixed-fiber inverse-square threshold becomes logarithmic. Obtain a uniform momentum-neighborhood Weyl bound, ordinary fixed-fiber p=0 threshold law, and extend the genuine physical norm equality to compact scalar momentum supports including 0. Do not add a new p=0 inner-product convention.

## 1. Exact original p=0 regular solution and a uniform real zero basis

Keep a=12πG, V_n=V_* n, c=a/V_*, original b_n>0 inverse-volume eigenvalues b_n=(V_* n)^−1(1+O(n^-2)), ν=|p|/√a, v=4n, n≥1, and the exact original undensitized fiber
```
C(p)=b^(1/2)(p²−aJ₀)b^(1/2),
(J₀ f)_n=2n² f_n−t_n f_(n+1)−t_(n-1)f_(n-1),
t_n=(n+1/2)√[n(n+1)], t₀=0 .
```
With actual χ_n=√(n b_n)ψ_n the genuine row is exactly
```
(n+1/2)χ_(n+1)+(n−1/2)χ_(n-1)−2nχ_n + (ν²/n)χ_n
       = E χ_n/(a n b_n),
```
with χ₀=0 under the original regular first row. At p=0,E=0 this becomes
```
(n+1/2)(χ_(n+1)−χ_n)=(n−1/2)(χ_n−χ_(n-1)).
```
For the **true regular original Hilbert** zero column f_1=1, one has χ₁=√b₁, χ₀=0, so
```
χ_n=√b₁ [1+(1/2) Σ_(j=1)^(n-1) 1/(j+1/2)] .
```
This is an exact solution of the original massless recurrence including its true lowest-volume boundary. In the original undensitized Hilbert coordinate ψ_n=χ_n/√(n b_n), its logarithmic coefficient is therefore
```
D= √(V_* b₁)/2 >0,     f_n = D log n + const + O(n^-1).
```
The sharper O(n^-1) here is harmless; using exact harmonic-number shift asymptotics the error can be improved but not needed for the slope. In particular the original p=0 regular zero solution is not square summable or a bounded constant resonance.

Construct a genuine **uniform** zero-tail basis on 0≤ν≤ν₀ in the transformed χ coordinate from the approximate columns
```
C_app(n,ν)=cos(ν log n),
S_app(n,ν)=sin(ν log n)/ν ,
```
with S_app(n,0)=log n. Their exact two-row determinant magnitude is
```
|sin(ν log[n/(n−1)])/ν| ∼ 1/n
```
uniformly, and inverse matrix entries O(n(1+log n)). On this compact ν parameter set the row residual of either column in the genuine E=0 recurrence is O(n^-3(1+log n)); this follows from the previous exact n^s expansion for s=±iν and its derivative difference quotient as ν→0, or directly Taylor-expand the stated cosine/sine functions and their derivatives. After dividing by n+1/2 and conjugating the true transfer by the approximate basis, the error is O(n^-3 (1+log n)^2), uniformly summable. Its tail product converges invertibly and continuously in ν up to zero. The resulting exact original Hilbert solutions U_C,U_S can be normalized with asymptotics
```
U_C(n,ν)=cos(ν log n)+O(n^-2(1+log n)^3),
U_S(n,ν)=sin(ν log n)/ν+O(n^-2(1+log n)^3),
```
including at ν=0, and their neighboring error differences are O(n^-3(1+log n)^3). Indeed in the approximate two-column coordinates the tail error is O(n^-2(1+log n)^2) and its step difference O(n^-3(1+log n)^2); multiplying by the approximate n functions and their step differences gives the displayed bounds. The extra factor conversion to ψ is constant asymptotically with a smooth O(n^-2) error. The exact Wronskian is W(U_C,U_S)=c, from the asymptotic current and h_n∼cn. At ν=0 U_C approaches 1, U_S approaches log n by this precise normalization.

Let f,g be the true real regular/companion zero columns for C(p) as before (f₁=1, g₁=0,g₂=1/h₁ and W(f,g)=1). Expand
```
f=A_C U_C+A_S U_S,   g=B_C U_C+B_S U_S,
c(A_C B_S−A_S B_C)=1.
```
These real coefficients are continuous at ν=0 (invert the exact two-row basis at fixed sufficiently large n). The actual explicit p=0 solution above gives A_S(0)=D>0. For ν>0 the old oscillatory tail coefficients are A=(A_C−i A_S/ν)/2, Bc=(B_C−i B_S/ν)/2. Hence the genuine fixed-p Weyl normalization from the preceding compact-away-from-zero theorem satisfies
```
d(p)=1/(4cν |A|²)
     = ν/[c(A_S²+ν² A_C²)]
     ~ ν/(c D²)=4|p|/(a^(3/2) b₁)  as p→0 .
```
This is the actual physical massless initial-volume spectral density factor, not an arbitrary measure imposed on p. It has a continuous vanishing extension d(0)=0. Also b_R=Re(Bc/A) remains bounded and continuous at zero, with limit B_S(0)/D; both numerator and denominator of that ratio have their explicitly controlled 1/ν term. We still need a **uniform nonreal threshold estimate** to interchange ordinary energy shrinking and integration over momentum neighborhoods of zero.

## 2. Uniform nonreal trial matching through the coalescing Bessel order

Take E=r z, fixed Im z>0, r↓0 and 0<ν≤ν₀ initially, selecting ν₀ sufficiently small that A_S stays bounded away from zero. The previous complex-ray cutoff trial matched the genuine zero basis to K_(2iν)(2√(E/c)√n) around N=r^-1/2. Use that exact construction, now proving its remainder estimates uniformly through ν=0.

For ν>0 its formal matching Weyl coefficient is
```
m_trial=−b_R(p)+ i d(p)(1+R)/(1−R),
R=q conj A/A,   q=[Γ(−2iν)/Γ(2iν)](E/c)^(2iν).
```
Here |R|=exp(−2ν arg z), and the new d(p)=O(ν) cancels the apparent 1/ν at the denominator:
```
| d(p)(1+R)/(1−R) | ≤ C ν/(1−exp(−2ν arg z)) ≤ C_z .
```
Together with b_R bounded this gives a genuine uniform bound on m_trial down to arbitrarily small nonzero ν, regardless of ν log r. Consequently the exact interior g+m_trial f has bounded coefficients in the uniform **real** U_C,U_S basis and grows no faster than C(1+log n). The exterior multiplicative normalization chosen in the previous oscillatory matching is also bounded: its numerator conj(Bc)+m_trial conj(A) is O(1/ν), and the magnitude of C_-=(1/2)Γ(2iν)(E/c)^(-iν) is comparable on this ray to 1/ν. This handles the potentially singular individual complex basis coefficients before threshold matching.

We record the Bessel uniform remainder carefully. For w=(E/c)n, the exact small argument series is
```
K_(2iν)(2√w)
 = (1/2)Γ(2iν) w^(-iν) Σ_(j≥0) w^j/[j! (1−2iν)_j]
   +(1/2)Γ(−2iν) w^(iν) Σ_(j≥0) w^j/[j! (1+2iν)_j].
```
This is the usual K connection using the I series (NIST DLMF §§10.25,10.27,10.30). For |w|≤1 on the fixed nonreal ray and ν≤ν₀ the series minus 1 are O(|w|), with ν derivatives also O(|w|), by the uniformly absolutely convergent series. The apparent opposite simple gamma poles at ν=0 cancel: separate Γ(±2iν)=±1/(2iν)+O(1) and compare the two error functions multiplied by w^(∓iν), whose ν derivatives are O(|w|(1+|log w|)). Therefore the remainder after the two leading powers is uniformly O(|w|(1+|log w|)), including the limit ν=0; differentiation with respect to n bounds its neighbor difference by O(r(1+|log(rn)|)) there by the same series. Likewise the full K solution and its fixed j-th n derivatives in n≤r^-1 are bounded by C_j n^-j(1+|log(rn)|). For rn≥1 use the integral in DLMF §10.32, K_(2iν)(ζ)=∫₀∞ exp(−ζ cosh u) cos(2νu)du with Re ζ>0; fixed derivatives in rn have the previous uniform exponential decay times polynomials, also uniform at ν=0. Thus nothing depends on a positive lower ν bound.

At the matching shell N≤n≤2N, combine the true real zero-basis tail error above with this Bessel remainder. The exterior two leading powers equal the interior zero combination by the actual m_trial equation; equivalently their sum in the nonsingular real cos/sin basis has bounded coefficients. The mismatch of values in transformed χ is now
```
O(r N (1+|log r|) + N^-2(1+log N)^3),
```
and neighbor differences O(r(1+|log r|)+N^-3(1+log N)^3). The genuine row residual proof from the previous theorem therefore works uniformly: the interior Eψ is O(r√N log(2N)); the exterior difference Taylor error (nχ''''+χ''') and actual b correction give O(N^-5/2(1+|log r|)+r N^-3/2(1+|log r|)) in norm, plus the far exponential O(r^(5/2)); and the shell commutator has O(r√N log(2/r)+N^-5/2 log³(2N)) norm. The true original Hilbert residual is controlled because a√(n b_n) is bounded as previously. Choosing N=r^-1/2 yields uniformly
```
||(C(p)−E)y_trial−e₁|| ≤ C r^(3/4)(1+|log r|)^3 = o(√r).
```
The exact spectral-resolvent estimate |m_p−m_trial|≤||residual||√[Im m_p/Im E] then first bounds the true m_p uniformly and gives
```
m_p(r z)=m_trial(r z,p)+O(r^1/4(1+|log r|)^3)
```
uniformly over 0<ν≤ν₀. The same result at ν=0 follows either by the limiting real normalization or the explicit K₀ matching now given. In particular the genuine unnormalized fixed-fiber Stieltjes pairing is bounded uniformly for all compact p supports including p=0, at each fixed nonreal scaling ray. This is stronger than having a finite limit at almost every momentum individually.

## 3. Exact original fixed p=0 endpoint logarithm

At ν=0 the K₀ expansion of the same decaying exterior is
```
K₀(2√(E/c)√n) = −(1/2)[log(E/c)+log n+2γ_E] + O(rn(1+|log(rn)|)).
```
Here γ_E is Euler's constant, and the scaled upper-half-plane logarithm is the same branch as before. In the original ψ coordinate the leading values are proportional to L U_C+U_S with L=log(E/c)+2γ_E because b_n^-1/2 n^-1/2→√V_*. Write A_C=A_C(0), A_S(0)=D, B_C=B_C(0), B_S=B_S(0). Matching the real zero combination g+m f now gives the ordinary nonsingular ratio U_S/U_C=1/L:
```
B_S+m D = (B_C+m A_C)/L,
m_trial=(B_C/L−B_S)/(D−A_C/L).
```
The determinant equation c(A_C B_S−D B_C)=1 implies the literal identity
```
m_trial = −B_S/D − 1/[c D² (L−A_C/D)].
```
The normalization of the exterior K₀ obtained from matching the U_S coefficient is bounded because D>0 and L large in modulus. All true discrete residual estimates from §2 apply (or directly Taylor the K₀ expansion just written), so the true Weyl value differs by O(r^1/4 log³(2/r)). This is o(1/log² r), enough to resolve the imaginary threshold:
```
lim_(r↓0) (log r)² Im m_0(r z) = arg z/(c D²),    Im z>0.
```
Thus at the actual scalar zero momentum fiber the ordinary unscaled normalized zero-window response vanishes, with a different natural logarithmic magnification from the nonzero-p oscillatory thresholds. This follows from a genuine original source logarithmic zero solution and controlled Bessel matching, not extrapolating the nonzero-p inverse-square phase formula to zero.

More precisely C(0)=−a b^(1/2)J₀ b^(1/2) is nonpositive ( J₀ proportional to the genuine positive Ω₀² on the exact source core, then by the actual ESA closure). Its spectral measure μ₀ for e₁ has the sharp central bound μ₀([-s,s])≤C s/|log s|² from the imaginary-axis resolvent just established. Let
```
τ_r(B)=(log r)² r^-1 μ₀(r B).
```
The central bound gives local vague compactness. For the imaginary Stieltjes kernel the scaled tails are controlled as follows: for L<|x|≤r^-1/2 the ratio |log r|²/|log(r|x|)|² is ≤4, so mass bound/dyadic annuli give O(1/L); for r^-1/2<|x|≤s₀/r (fixed small s₀<1), the same ratio is at most C log² r, giving O(r^1/2 log² r) from the new lower tail scale; outside |x|>s₀/r the original finite spectral mass gives O(r log² r). Thus the actual rescaled imaginary resolvents converge to the imaginary Stieltjes transform of every vague limit. The unique positive measure with transform arg z/(cD²) in the upper half-plane is the negative half-line Lebesgue measure with density 1/(cD²), since its Poisson integral ∫_(−∞)^0 Im z/|x−z|² dx equals arg z. It has no atom at zero. Hence
```
τ_r  —vague→ (1/(cD²)) 1_(E<0) dE .
```
The same tail estimates allow ordinary Gaussian/Abel and sharp one-sided/symmetric detector limits with this logarithmic normalization, with their respective exactly integrated negative-half-line profiles. In particular the ordinary unenhanced density is zero on this fixed p=0 fiber, while enhanced log²-normalized density is positive on the negative side. For any finite original volume probe F the genuine Jacobi resolvent kernel (previous exact regular f_n(E), companion g_n(E), and m_0(E)) replaces the tangent coefficient by |Σ f_n(0) F_n|²/(cD²). The error from their finite real Taylor limits is O(r log² r) in scaled imaginary parts; all required m_0 boundedness holds. No claim that a fixed p=0 eigenstate is a normalizable scalar momentum preparation of the full theory.

## 4. Uniform genuine densitized resolvent near zero scalar momentum

The original densitized operator D(p)=p²−aJ₀ has its unique self-adjoint geometry closure established previously from the exact limit-point tail. To make its actual rescaled Weyl estimate uniform near p=0, use the same **regularized cos/sin** fundamental columns but now for complex ν=√[(p²−E)/a] with Im ν<0 and small |ν|. The corrected exact J₀ row construction remains continuous and analytic in κ=ν² through κ=0: the approximate cos(ν log n), sin(ν log n)/ν are entire in κ. For |Im ν|≤δ small, their growth is bounded by n^δ(1+log n), and their two-row determinant is still asymptotic to 1/n uniformly. The transfer error becomes O(n^(-3+2δ)(1+log n)^2), uniformly summable. After returning to the actual densitized coordinate φ=χ/√n, the resulting exact two basis columns U_C^d,U_S^d tend to their stated approximate n^-1/2 cos and n^-1/2 sin/ν powers with O(n^(-5/2+3δ)(1+log n)^3) errors. Choose δ<1/4; these are enough to preserve the relative behavior of either actual branch for nonreal parameters. The true decaying tail for Im ν<0 is
```
U_C^d − iν U_S^d ∼ n^(-1/2−iν),
```
and is square summable; its independent branch is not. No p-dependent self-adjoint extension has been inserted.

Write the genuine densitized left regular and companion polynomials in these complex-parameter real-normalized columns as f^d=A_C^d U_C^d+A_S^d U_S^d and g^d=B_C^d U_C^d+B_S^d U_S^d. Coefficients continuous in κ near zero by the uniformly summable tail transfer. At κ=0 the first densitized Hilbert component f₁^d=1 has χ₁=1, instead of √b₁ for undensitized, and the same exact zero recurrence gives log slope A_S^d(0)=1/2>0. Consequently near κ=0 the genuine Weyl quotient obtained by matching the actual decaying branch is
```
m_d(p,E) = (−B_S^d−iν B_C^d)/(A_S^d+iν A_C^d),
```
with denominator bounded away from zero by that nonzero original slope. Thus the true original densitized local resolvent m_d(p,r z) is also uniformly bounded in the near-zero scalar momentum regime (with E upper, κ lower). It tends to a finite real value at p=E=0. Its actual real p≠0 boundary density from the preceding positive-energy J₀ tail analysis has d_d(p)=b₁ d(p) and the precise behavior
```
d_d(p) ~ 4 |p|/a^(3/2) .
```
Hence its zero-p boundary density vanishes as well. The finite-volume Jacobi Green kernel extends the uniform boundedness to every finite original volume test. No separate boundary condition at the massless zero-frequency edge was assumed.

## 5. Ordinary full original massless physical pairing now includes compact momenta containing zero

Take any genuine fixed finite-volume test F_n(p)∈L² with joint compact scalar momentum support, now allowed to contain or cross p=0. The original undensitized local resolvent matrices are uniformly bounded in this compact support for E=r z with fixed nonreal z, by the previous compact-away-from-zero proof and §2; their finite-volume regular/companion polynomials are likewise uniformly continuous and bounded. Therefore in the true direct integral the |p|<δ contribution to the imaginary Stieltjes pairing is bounded by C Σ_n ∫_{|p|<δ}|F_n(p)|², which tends to zero uniformly in r. On the complementary nonzero compact region the previous actual log-phase Riemann-Lebesgue argument applies without modification. Thus one may take r↓0 first there and δ↓0 afterward, obtaining
```
lim_(r↓0) Im⟨F,(C−r z)^−1 F⟩
       = ∫_R d(p)|Σ_n f_n(p) F_n(p)|² dp ,
```
where d(p)=ν/[c(A_S²+ν² A_C²)] for ν>0 and its continuous value d(0)=0. The analogous direct-integral conclusion for D follows from §4 uniformity and the genuine nonzero-p densitized boundary values. The same previous central mass/Stieltjes tangent argument now applies to all these compact-momentum probes including zero, proving the ordinary normalized sharp, Gaussian, Abel zero-filter pairings, not just boundary resolvents. Sesquilinear pairings follow by polarization.

Consequently the actual massless raw physical group-averaging equivalence
```
η_d(b^-1/2 F,b^-1/2 G)=η_und(F,G)
```
holds on the complete class of finite original volume support and arbitrary compact scalar momentum L² test data (no exclusion of a neighborhood of p=0). The exact regular solution mapping f_n^d=√(b_n/b₁) f_n and measure-factor d_d=b₁ d remain continuous up to zero. In the completion of this demonstrated ordinary dense rigging the physical scalar momentum amplitude space is L²(R,d(p)dp/π) (or either chosen sign), with no ordinary p=0 atom: its density is explicitly continuous and vanishes linearly at zero, and all true first-volume compact-momentum amplitudes occur by f₁=1. The subspace is not enlarged by inventing separately renormalized delta-function scalar momentum states. The explicit logarithmically rescaled **fixed fiber** p=0 law of §3 is a different magnification for an auxiliary single-fiber problem; a nonnormalizable δ(p) scalar state is not supplied by the ordinary full group average. No claim about every possible additional distributional rigging choice outside this dense physical test construction is required.

## Scope

This genuine original massless LQC model now has ordinary signed raw zero rigging and precise densitized/undensitized positive physical equivalence across all compact scalar momentum supports, including its exact p=0 degeneracy. The actual fixed-fiber logarithmic zero threshold and uniform neighborhood bounds are explicit, and the full ordinary physical density at p=0 vanishes with the exact source coefficient. This result does not extend by fiat to the massive scalar (where p is not conserved) or the full hybrid interacting constraint, nor choose a unique microscopic nonhomogeneous theory. Lean checks the exact p=0 recurrence/log slope arithmetic, real-basis Weyl ratio identities, normalization scale and density limiting coefficients; genuine uniform discrete matching and Stieltjes/physical rigging estimates are analytical.
