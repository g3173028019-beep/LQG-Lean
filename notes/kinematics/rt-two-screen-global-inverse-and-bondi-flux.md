[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Recovering the outgoing RT geometry and Bondi radiation from finite radii

Continuation of robinson-trautman-nonlinear-one-screen-curvature-inverse.md, with a different conclusion: **global injectivity** from two screens on a single outgoing cone, and radiation four-momentum obtained from their geometric data. Fixed $M>0$, smooth positive $W$, spherical cuts and a marked reference angular chart $q$ are essential. The patterns must be identified along the same outgoing principal rays. We do not claim an inverse on arbitrary vacuum spacetimes or from unmarked histograms.

## Exact global uniqueness, not a small-distortion inverse theorem

The two measured scalar patterns at $r_1,r_2$ give $K=K_h$ and $w=\partial_u\log W$ pointwise, with $h=W^{-2}q$. The vacuum RT equation is
$$12M w=-W^2\Delta_q K.$$
On the open set $U=\{\Delta_qK\ne0\}$ it reconstructs $W$ by the **positive** square root of $-12M w/\Delta_qK$. If $K$ is nonconstant, this open set is nonempty because a harmonic function on the complete closed sphere is constant. No assumption that $U$ is dense or that the data are real analytic is necessary.

If $W_1,W_2$ realize the same patterns, then $W_1=W_2$ on $U$. Put $f=\log W_1-\log W_2$. The equal-curvature equations $K=W_i^2(1+\Delta_q\log W_i)$ give
$$\Delta_q f+V f=0,\qquad V=2K\int_0^1\exp[-2(\log W_2+s f)]\,ds .$$
$V$ is smooth and bounded on the closed sphere. Elliptic unique continuation (e.g. [Aronszajn, uniqueness theorem for second-order elliptic equations](https://sites.math.washington.edu/~blwilson/Nodal/Aronszajn.pdf)) extends $f=0$ to the entire connected sphere. Thus there is **at most one arbitrary smooth nonround RT profile** producing these two single-cut patterns. Existence here means the given data came from an RT solution; arbitrary measured pairs need not satisfy the vacuum compatibility equation. Division through small $\Delta K$ and continuation are not claimed to be uniformly well-conditioned. Contrast the previous local one-screen inverse bound near round cuts.

If $K$ is constant, area $4\pi$ gives $K=1$ and $w=0$ on the cut. A smooth complete round metric conformal to the unit sphere differs from it by a Möbius map; in the fixed frame $W=a+\mathbf b\cdot\mathbf n$ with $a^2-|\mathbf b|^2=1$, $a>0$. These are the stationary, possibly boosted Schwarzschild RT data. They produce zero news. The two screens alone cannot infer the boost from that exceptional direction-independent data. A specified final rest/center convention removes the ambiguity. Angular labeling and the fixed mass are not outputs of these curvature measurements.

A second constructive option uses a continuous two-screen **history** in a calibrated final angular frame where $W(\infty,x)=1$: $\log W(u,x)=-\int_u^\infty w(s,x)ds$ whenever that integral exists. That recovery does not require division by an angular Laplacian at critical points.

## Explicit physical four-momentum measured by the screens

Set $G=c=1$, $L^\mu=(1,\mathbf n)$. In the chosen asymptotic Lorentz frame the RT-cut Bondi four-momentum is $P^\mu=M(4\pi)^{-1}\int L^\mu W^{-3}d\Omega$ (the variable called $K$ in the conformal-factor convention of [Aranha et al., EPJC 74 (2014) 3097](https://link.springer.com/article/10.1140/epjc/s10052-014-3097-7) corresponds to $W^{-1}$ here; the angular momentum sign follows our choice of $\mathbf n$). This is the charge of the specified RT cut, not a claim that $u$ equals inertial Bondi time at every angle.

The following direct derivation fixes the flux coefficient. On the unit sphere define $T_{AB}=D_A D_B W-\frac12 q_{AB}\Delta W$. Since $\mathrm{Ric}(q)=q$ and $K=W^2+W\Delta W-|DW|^2$,
$$D_A K=2W^2 D^B(W^{-1}T_{AB}).$$
For $L=1,n_1,n_2,n_3$, $D_A D_B L$ is pure trace. Two integrations by parts, using the symmetry and trace-freeness of $T$, give
$$\int LW^{-1}\Delta K
=2\int (L D^A W-W D^A L)D^B(W^{-1}T_{AB})
=-2\int L W^{-1}|T|^2.$$
Inserting the actual RT equation in $\partial_u P^\mu$ therefore yields
$$\frac{dP^\mu}{du}=-\frac{1}{8\pi}\int L^\mu\,W^{-1}|T|^2d\Omega.$$
The radiated four-momentum has nonnegative energy and lies in the future causal cone. The exact instantaneous news power and kick flux are thus determined by the reconstructed single-cut profile, not just a coordinate decay rate. All constant-curvature boost ambiguities have $T=0$, so they agree on zero radiation, even when the uncalibrated absolute four-momentum is not determined.

For a small perturbation in a normalized final rest frame the earlier one-screen multiplier $d_\ell(R)$ gives an explicit finite-radius energy formula. The integrated power in a normalized linear harmonic is $3M/(8\pi)|\phi_{\ell m}|^2$: $\int|D^2_{\rm TF}Y_{\ell m}|^2=\lambda(\lambda-2)/2$ and the squared mode decays at rate $\lambda(\lambda-2)/(6M)$. Thus to quadratic order the remaining energy radiated to future null infinity is
$$ E_{\rm rad}^{(2)}=\frac{3M}{8\pi}\sum_{\ell\ge2,m}\frac{|\delta X_{\ell m}(R)|^2}{d_\ell(R)^2} .$$
This agrees independently with expanding $\int W^{-3}$ under $\int W^{-2}=4\pi$. No individual RT separated solution is thereby promoted to a full two-ended Schwarzschild Fock state. Curvature derivatives and complete angular patterns are idealized measurements; this is not yet a bounded operator or a construction of the physical LQG Hilbert space.

Verification split: ALRTScreenMomentum.lean checks the local RT patch identity, curvature/shear divergence components, skew cancellation, squared tensor flux integrand and area-to-energy coefficient. Elliptic unique continuation, angular integrals, canonical physical interpretation and asymptotic charge normalization are analytic.