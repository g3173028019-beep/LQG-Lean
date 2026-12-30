[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact inner-horizon scalar transfer and a smooth finite-energy unstable characteristic class in the Modesto self-dual black hole

CP13 analytical result on the published Modesto–Prémont-Schwarz self-dual metric arXiv:0905.3170 Eq.3–4. Relevant primary stability analysis Brown, Mann and Modesto arXiv:1006.4164 Eq.24–32 uses a delta pulse with a selected truncated exponential outer-horizon potential, Born scattering and a near-100% second scattering approximation. It obtains the exponential g^(+)'~exp(-kappa_+ v) and compares surface gravities. We examine the actual untruncated interior minimally coupled s-wave transfer. We construct a specific smooth finite-energy characteristic class with a late polynomial tail, not covered by that exponentially scattered delta estimate, and prove physical inner-horizon flux divergence even in the symmetric/equal-surface-gravity case. This is not a claim to have proved compact-support external Price decay or nonlinear mass inflation.

## Actual interior metric and zero-frequency resonance

Use the original functions and labels
```
Delta=(r-r_plus)(r-r_minus),
r_plus=2m,r_minus=2mP²,q=2mP, 0<P<1,m,a0>0,
G=Delta (r+q)²/(r⁴+a0²),
F=Delta r⁴/[(r+q)²(r⁴+a0²)],
R(r)²=r²+a0²/r²,
ds²=-G dt²+dr²/F+R² dOmega².
```
In the interval r_minus<r<r_plus the signed tortoise coordinate appropriate to both horizon branches satisfies
```
dx/dr=(r⁴+a0²)/(Delta r²).
```
Its derivative is negative there. As r decreases from r_plus to r_minus, x runs from -infty to +infty. The metric on the radial sector is -G(dt²-dx²), so x is timelike in the interior. The minimally coupled scalar's s-wave field Phi=u(t,x)/R obeys the exact radial equation after Fourier transform in the Killing coordinate t:
```
f''(x)+[omega²-V(x)]f(x)=0, V=R''(x)/R(x).
```
Near both nondegenerate horizons R is smooth in r and the r deviation decays exponentially in |x|. Thus V is a real smooth potential with exponential tails. In particular the exact zero-frequency equation has the positive bounded resonant solution R(x), with finite nonzero limits R_o=R(r_plus),R_i=R(r_minus).

Let f_-(x,omega) be the actual left Jost solution approaching exp(-i omega x) at x→-infty, corresponding to ingoing field dependence on v=t+x at the original outer horizon. At +infty write its exact transfer
```
f_-=A(omega) f_+(-omega)+B(omega) f_+(omega),
f_+(x,omega)~exp(+i omega x) at x→+infty.
```
This is a transfer coefficient problem between the two horizons, not a spatial scattering transmission probability. For real omega nonzero the Wronskian conservation gives |A|²-|B|²=1. Crucially A is not required to vanish at low frequency.

We calculate its threshold exactly. Define r_A=R_i/R_o>0. Since V has exponential tails, the Jost Volterra equations with finite weighted exponential moments give analytic f_±(x,omega) in a neighborhood of real omega=0, and analytic transfer numerators Wronskians. At zero f_-(x,0)=R(x)/R_o and f_+(x,0)=R(x)/R_i by the prescribed bounded horizon values. Hence the transfer Wronskians vanish at zero, canceling their frequency denominator. To find the derivative, differentiate the exact ODE at omega=0. It is again the homogeneous zero-energy equation. If u0=R/R_o, its second solution is w=u0 int^x u0^-2 dt, whose derivative tends to 1 at the left and 1/r_A at the right, independent of the finite lower integration constant. The derivative of f_- with respect to omega has left asymptotic -i x and thus is -i w plus a constant multiple of u0. At the right its derivative therefore tends to -i/r_A. Likewise the derivative of f_+ with respect to omega has right asymptotic +i x. Using these in the derivative of W(f_-,f_+) gives i(r_A+r_A^-1), and W(f_+(-omega),f_+(omega))=2i omega. Equivalently, its zero-frequency decomposition has sum of coefficients r_A and difference r_A^-1. Hence
```
A(0)=(r_A+r_A^-1)/2 >=1,
B(0)=(r_A-r_A^-1)/2 .
```
Both are finite and analytic near zero. In particular, even if the horizon spheres are equal and the metric inversion is an actual symmetry (a0=q²), R_o=R_i, the genuine ingoing low-frequency transmission in the temporal interior transfer sense is A(0)=1 and B(0)=0. It does not filter a slowly decaying incoming advanced-time wave. This exact resonance argument does not approximate the potential by a single truncated exponential or assume 100% reflection.

## Smooth finite-energy incoming data with a controlled late-time polynomial tail

Fix alpha in (1/2,1). Choose a real C-infinity p(v) vanishing for v≤0 and equal to c v^(-1-alpha) for v sufficiently large with c≠0. Add a compactly supported smooth adjustment so int_R p(v)dv=0. Set g(v)=int_(-infty)^v p(w) dw. Then g vanishes at early times and decays as -(c/alpha) v^-alpha at late times. Both g and g'=p are L², and they are smooth with finite flux energy on the outer horizon. The early vanishing also removes the objection of data singular at the outer bifurcation surface. These are admissible characteristic perturbations; we do not claim they arise from compactly supported exterior Cauchy data.

Use Fourier transform convention h(v)=(1/(2pi)) int e^(-i omega v) hhat(omega)domega. Build the true interior solution from f_-(x,omega) times ghat(omega); it has the specified incoming advanced profile at the left endpoint and no opposite leading profile there. The derivative of its transmitted right-end advanced profile is determined by
```
p_trans_hat(omega)=A(omega) p_hat(omega).
```
The Fourier integral has good regularity. Since p has zero mean, p_hat(0)=0; its explicit polynomial tail gives at small nonzero omega
```
p_hat=O(|omega|^alpha),
p_hat'=O(|omega|^(alpha-1)),
p_hat''=O(|omega|^(alpha-2)).
```
For the first bound split int (exp(i omega v)-1)p(v) dv at v=1/|omega|. For the latter two split the oscillatory integrals for v p and v²p there. Integrate the tail once for the first derivative and twice for the second; the tail derivatives of v p and v²p then become integrable and the displayed powers follow, including the boundary terms at the split. The latter can equivalently be defined by Abel regularization before removing it. At every nonzero frequency p_hat is smooth and all its derivatives decay rapidly as |omega|→infty, by differentiating in the oscillatory-integral sense and integrating in v sufficiently many times; the smooth early cutoff has no singular endpoint. Since ghat=p_hat/(-i omega), it is L¹ near zero and has rapidly decreasing high-frequency tail.

The actual exponential interior potential gives analytic A at zero by the resonance argument and polynomially bounded derivatives through any fixed order at high real frequencies, by differentiating its Jost integral equation using the finite position moments of the exponential tails and its large-frequency Volterra bound. Therefore the function (A(omega)-A(0)) p_hat(omega) is C¹ at zero with value and first derivative zero there, and its second weak derivative is L¹: at zero use A-A(0)=O(omega) to obtain second derivative O(|omega|^(alpha-1)); at infinity use the polynomial bounds and rapid p_hat derivative decay. Integrating this inverse Fourier transform twice by parts proves
```
p_trans(v)=A(0)p(v)+O(v^-2)
          = A(0) c v^(-1-alpha) + o(v^(-1-alpha)).
```
The last comparison is strict because alpha<1. Thus the actual potential transmits a nonzero polynomial late advanced-time tail. We do not assume transmission is frequency independent; analyticity and its zero-frequency value suffice for this explicit class.

## Physical divergence in regular inner-horizon coordinates

At the right endpoint let u=t-x, v=t+x. Exponential decay of the actual potential and the Jost Volterra kernel bound |sin(omega(y-x))/omega|≤y-x (uniform up to omega=0) imply
```
f_+(x,±omega)=exp(±i omega x)[1+O(exp(-2 kappa_- x))]
```
for x large, uniformly on real bounded frequency intervals; the first derivative has the corresponding exponentially small error, with at most polynomial high-frequency factors. Here the constants can be chosen using the actual horizon rate of V. As A,B are regular near zero and bounded at large real frequency, and ghat and omega ghat are integrable, these tail estimates pass to the constructed wave and its first u,v derivatives. Thus at fixed finite u towards the right Cauchy horizon (v→infty, x=(v-u)/2→infty),
```
u(t,x)=g_trans(v)+g_ref(u)+O(exp(-kappa_- v)),
partial_v Phi = R_i^-1 p_trans(v)+O(exp(-kappa_- v))
              ~ (A(0)c/R_i) v^(-1-alpha).
```
The same notation u(t,x) here refers to the radial scalar multiplier; the null coordinate u=t-x is its independent variable. The R(r) factor tends to R_i with exponentially small derivative; the reflected profile contributes only bounded u derivative.

The exact inner surface gravity magnitude is
```
kappa_-=(r_plus-r_minus) r_minus²/[2(r_minus⁴+a0²)]>0.
```
Near the future right Cauchy branch use the regular Kruskal coordinate V_K=-exp(-kappa_- v). Since r-r_minus is proportional to exp[-kappa_-(v-u)] to leading order and G has a simple zero, the radial metric cross coefficient in (u,V_K) is smooth and nonzero at V_K=0. Therefore this coordinate tests physical local regularity, rather than a singular original-coordinate energy density.

The actual derivative obeys
```
partial_(V_K) Phi = -(partial_v Phi)/(kappa_- V_K)
  ~ nonzero constant exp(kappa_- v) v^(-1-alpha).
```
Thus T_{V_K V_K}=(partial_(V_K) Phi)^2 diverges. It also fails local H¹ across that horizon patch because its squared derivative integral in V_K is bounded below by a multiple of int^infty exp(kappa_- v) v^(-2-2alpha) dv, which diverges. The asymptotics are uniform for bounded u intervals, by the same exponential tail estimate. A regular freely falling timelike observer crossing the horizon necessarily has nonzero transverse V_K velocity; its remaining field derivatives are bounded, so its actual scalar measured energy density diverges as well. This is a genuine inner-horizon test-field instability for the stated perturbation class even though the unperturbed metric is analytically smooth.

## Scope and relation to the published stability analysis

Brown–Mann–Modesto Eq.24–29 explicitly selected a truncated exponential tail of the potential, a delta pulse and an approximate second scattering. Its comparison of kappa_- to kappa_+ controls their resulting exponential incident profile. Our actual transmission theorem exhibits why that comparison cannot ensure stability against the larger finite-energy smooth characteristic class considered here: there is an unsuppressed power-law tail at low frequency, including at kappa_-=kappa_+ and when kappa_-<kappa_+. We have not shown that the particular impulse calculation of their approximated model has an incorrect algebraic result, nor have we established true Price law for generic compactly supported exterior Cauchy data in this geometry. The instability asserted here is the explicit actual finite-energy incoming tail propagated through the genuine interior wave equation.

We do not infer nonlinear mass inflation or a quantum-corrected spacetime singularity without a justified backreaction law. The result establishes divergence of the classical test scalar energy and obstructions to H¹ regularity of that perturbation in the smooth static extension.
