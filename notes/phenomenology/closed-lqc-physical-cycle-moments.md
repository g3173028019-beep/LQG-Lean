[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original closed LQC: local physical spectral-volume measures and all positive cycle-averaged moments

CP13 original APSV k=1 physical Hamiltonian, [arXiv:gr-qc/0612104v2](https://arxiv.org/pdf/gr-qc/0612104). This follows the prior Weyl, curvature trace, turning confinement and actual effective period packets. It establishes an observable-level analytic agreement of genuine physical high-frequency narrow relative band ensembles with actual classical-clock effective cycle averages, for every positive volume power. Unlike the earlier integrated counting comparison, this concerns the actual physical volume matrix elements. No individual state tracking is assumed. Finite Lean normalizations are separate from analytic trace limits.

Let H=√Theta be the exact positive-frequency generator on one fixed orientation sector of the original quantum model. Recall the genuine unweighted equivalent Jacobi form with n=|v|/4 on each tail (up to bounded offsets),

    a_n=a n²(1+O(n^-1)), W_n=b n^{4/3}(1+O(n^-2/3)),
    a=12pi G, b=4^{4/3}pi G ell0² gamma²/(3 K^{4/3}).

For s=1 exceptional, s=2 generic, P_w=1_{[0,w]}(H) has count N(w)=s alpha w[log(w/beta)-1]+o(w), alpha=1/(2pi√a), beta=b^{3/2}/(128a). The actual volume is V=4 L n with L from APSV Eq. (2.20). We take traces in the physical scalar-clock initial-data space, with the original density B(v); the unitary density change makes multiplication by n unchanged. Since the spectral projectors commute with H, these trace distributions hold at every relational scalar time. Frequencies may be expressed in a fixed reference unit so the powers are dimensionlessly meaningful.

## 1. Exact upper turning region local spectral trace

For any real continuous compactly supported f on (0,infinity), the genuine physical local trace satisfies

    (1/w) Tr[P_w f(n/w^{3/2})]
      → (s/(pi√a)) ∫_0∞ f(x) sqrt((1-b x^{4/3})_+) dx/x.     (A)

The proof controls actual spectral projector insertions, rather than assuming the phase space count gives pointwise eigenfunction density.

Fix a compact interval J=[x_0,x_1] strictly inside (0,infinity) containing supp f. Use the mathematical source t w² f(n/w^{3/2}) and variational Riesz means

    G_w(t)=Tr(w²-Theta-t w² f(n/w^{3/2}))_+.

As established in the curvature trace packet, -w² Tr(P_w f(...)) is a subgradient at t=0. For any fixed sufficiently small t, cut the joining edges at the two actual lattice indices bordering J. They are rank-one form perturbations (two per tail), so the Riesz trace error is O(w²), using counting interlacing and the common lower bound -|t|w²||f||∞. The outside blocks are identical for t and 0. Thus to evaluate [G_w(t)-G_w(0)]/w³ it suffices to treat the local block J with exact coefficients.

Partition J in scale x into bins of mesh going to zero, e.g. w^-1/4. The number of bins is O(w^1/4); edge-cuts again cost only O(w^{9/4})=o(w³). Bound the actual a_n,W_n and f above/below by constants per block, using their uniform coefficient asymptotics on n=w^{3/2}x with x in J. This translates to a constant coefficient Neumann path with exact eigenvalues W+4A sin²(pi j/(2M)), j=0,...,M−1. Its Riesz sum differs from the phase integral by O(w²) by monotonicity in the mode label, again negligible over all bins. Only small angles theta=O(w^-1/2) contribute for x_0>0; rescale theta=w^-1/2 z. The rescaled kinetic frequency squared tends uniformly on bounded z to a x² z², and a positive lower bound on a x² bounds the allowed z uniformly. Consequently, including both the Riesz energy scale w² and the Jacobian from n=w^{3/2}x and theta=w^-1/2 z,

    [G_w(t)-G_w(0)]/w³
        → (s/pi)∫_J dx∫_0∞ dz [
            (1-a x²z²-bx^{4/3}-t f(x))_+
              -(1-a x²z²-bx^{4/3})_+]
        = (2s/(3pi√a))∫_J [(1-bx^{4/3}-t f)_+^{3/2}
                          -(1-bx^{4/3})_+^{3/2}] dx/x.

Uniform continuity of f and coefficients on J justifies the upper/lower phase integrals. The limit is differentiable at t=0 even at the turning x=b^-3/4, since u_+^{3/2} is C¹ on the real line. Convex secant bounds at t=±h identify the subgradient limit exactly as in the prior packet. This proves (A); if needed signed f is handled by its positive and negative parts. Approximation and the absence of point masses in the limiting measure give the same assertion for interval indicators away from x=0.

## 2. True lower bounce region local spectral trace

The parallel local calculation on n=w x, x>0 fixed compact, keeps the full discrete angular kinetic factor (unlike the upper region). The measure scaling is now n=w x, theta in [0,pi] unscaled, and W_n/w²=O(w^-2/3) uniformly in the compact. With probe t w² f(n/w), cut the fixed x support, use constant blocks and the exact phase integral. The rescaled Riesz function difference is

    [G_w(t)-G_w(0)]/w³
       → (s/pi)∫ dx∫_0^pi dtheta [
         (1-4a x² sin²(theta/2)-t f(x))_+
           -(1-4a x² sin²(theta/2))_+ ].

Derivative at t=0 exists by dominated convergence because the angle equality set is a null subset for each x>0. The true physical local trace is thus

    (1/w) Tr[P_w f(n/w)]
      → s∫ f(x)(2/pi) asin(min(1,(2√a x)^-1)) dx.         (B)

In a relative spectral band [d w,w], 0<d<1, the local lower-scale trace is the difference with the same phase expression containing d/(2√a x); it vanishes below x=d/(2√a). This independently reproduces the actual kinetic bounce cutoff at the distribution level, while the stronger tail packet gave exponential suppression for every state in the band. These are not just Weyl counts on two independent localized subspaces.

## 3. Upgrade compactly supported test functions to all positive volume moments

For any p>0 we claim

    Tr(P_w n^p) ~
      (s/(pi√a)) w^{1+3p/2} J_p,
    J_p=∫_0^{b^-3/4} x^{p-1} sqrt(1-bx^{4/3}) dx
       =(3/4)b^-3p/4 B(3p/4,3/2).                        (C)

Need justify tails for x^p, since (A) alone is local away from zero. For x≥C with fixed C>b^-3/4, the actual discrete Agmon bound from the turning-confinement packet implies exponential suppression of all polynomial moments of the upper forbidden tail, after the Hilbert-Schmidt sum over N(w)=O(w log w) normalized eigenstates. Thus this contribution is negligible at the scale w^{1+3p/2}. For compact x away from zero and infinity use (A).

For small x, a uniform dyadic trace bound controls the mass irrespective of the diverging logarithmic count. For any dyadic block I={M≤n≤2M} with C w≤M≤C' w^{3/2}, and Q_I its multiplication projection, the same convex variational inequality with the negative probe -w² Q_I gives

    w² Tr(P_w Q_I) ≤ G_w(-1)-G_w(0).

Cut the two block boundaries. The outside cancels, and finite-rank interlacing bounds the error by C w². The local Riesz mean with -w² probe is ≤C w² times its local count up to frequency √2 w plus a fixed bounded diagonal adjustment. On the actual block, a_n≥c M² and W_n≥-C, so compare to constant Neumann path coefficient cM² and diagonal -C. Its exact eigenvalue count ≤ 1+C M min(1,w/M)≤C(1+w). Hence Tr(P_w Q_I)≤C w uniformly over the dyadic blocks in this range. For n≤C w, the number of actual lattice sites is O(w), so the same trace bound is immediate.

Now sum n in dyadic lower blocks with n/w^{3/2}≤eta: since factor x^p decreases geometrically toward zero, their total contribution to (1/w)Tr[P_w (n/w^{3/2})^p] is at most C_p eta^p+O(w^-p/2), uniformly for large w. Pass w→∞ then eta→0. This proves uniform small-x moment tightness and hence (C). In particular p=4/3 gives J=(1/(2b)), recovering precisely the independent curvature trace result, a cross-check. All these moments concern the original physical projector and are finite by the exact forbidden-tail estimate, not assigned by a classical probability density.

## 4. Sequential narrow relative-band ensemble versus actual effective orbit average

Let E_{d,w}=1_{[dw,w]}(H), 0<d<1 fixed. Subtract both exact moment asymptotics and frequency counts (possible endpoint eigenvalues are harmless: the source Jacobi multiplicity is finite, and upper moment control per edge eigenstate suffices; alternatively use half-open intervals, which we adopt). Then

    lim_{w→∞} log w *
       Tr[E_{d,w} (n/w^{3/2})^p]/Tr E_{d,w}
      = 2 J_p (1-d^{1+3p/2})/(1-d).

Now let d↑1 after the high-frequency limit. The value becomes

    2(1+3p/2) J_p
       = (3/2) b^-3p/4 B(3p/4,1/2),                    (D)

using Euler's beta recurrence B(x,1/2)=(2x+1)B(x,3/2).

The same coefficient follows directly from the actual APSV Eq. (6.2) effective cycle in scalar time (see `closed-lqc-effective-period.md`). Its turning trajectory n(phi) has period T_phi(w)~(1/√a)log w, and the full-cycle clock-time integral of the scaled moment is exactly

    ∫cycle (n(phi)/w^{3/2})^p dphi
       =4w∫_{n_b}^{n_r} (n/w^{3/2})^p
                dn /sqrt[(w²-U(n))(A(n)+U(n)-w²)].

The lower region n≤w^{5/4} contributes O(w^-p/4 log w)=o(1) for fixed p>0, by the same simple-root bound from the effective period packet. On the upper region the exact moving-endpoint derivative comparison with U~b n^{4/3} and A~4a n² allows replacement by the uniformly relative reference integrand used there. The integral tends

    (2/√a) ∫_0^{b^-3/4} x^{p-1} (1-bx^{4/3})^-1/2 dx
        = (3/(2√a)) b^-3p/4 B(3p/4,1/2).

Divide by the actual clock period, multiply by log w, and this yields exactly (D).

Thus for **every positive actual volume power**, its true high-frequency physical spectral-shell ensemble average and its true source effective clock-cycle average agree to the leading nonzero coefficient. The limit order is explicit: first take w→∞ at fixed relative band d<1, then take d↑1. There is no assertion of uniform control for a band whose width shrinks arbitrarily fast with w or for each eigenstate individually. The original quantum evolution is not replaced by classical trajectories; its time-independent trace expectation in this physical ensemble is independently computed and compared with the classical-clock effective orbit average. This is the concrete observable-level counterpart of the earlier two-term action/period comparison.

Volume V=4 L n only introduces the same factor (4L)^p on both sides when expressed using V. The e^{-c w} true band confinement, local near-bounce measure (B) and exact near-recollapse moment trace (C) provide separate tests of the full discrete/curvature structure, not just a dimensional scaling.
