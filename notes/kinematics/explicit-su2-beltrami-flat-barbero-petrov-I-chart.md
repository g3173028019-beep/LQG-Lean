[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Explicit Petrov-I initial data construction: a closed elementary SU(2) Beltrami solution with a verified noncentral point

The preceding result constructed an analytic inverse frame near a point by a Cauchy–Kowalevskaya argument. For the actual flat-q, flat-A but curved-vacuum witness one can eliminate that local PDE existence step: the group one-form, its physical coordinate map and the full inverse frame are given below by elementary functions and an ordinary analytic coordinate inversion. This is a constructive strengthening of the same scope, not a different proposed quantum gravity theory.

## Real group field before changing to the physical Cartesian coordinates

Use the same [X_i,X_j]=ε_ijk X_k unit left frame on SU(2). Its bi-invariant metric is a round S³ of radius 2. In exponential polar coordinates (r,n), g=cos(r/2)I−i sin(r/2)n·σ, n∈S². Write S=2 sin(r/2). The metric is dr²+S²dΩ² and the actual body Maurer coframe is the vector one-form

    θ=n dr+sin r dn−(1−cos r)n×dn.

Choose any real symmetric tracefree T; for the witness take T=diag(1,2,−3) and Y(n)=nᵀTn. It is a genuine degree-two spherical harmonic, Δ_(S²)Y=−6Y, by restricting the harmonic homogeneous quadratic P(x)=xᵀTx. With the outward unit-sphere Hodge star define

    α=A(r)Y dr + B(r)dY + D(r) *_2 dY,
    I(z)=3z/8−sin(2z)/4+sin(4z)/32,
    D(r)=(20/3) I(r/2)/sin²(r/2),    B=D',     A=6D/S².

Then dα=−*₃α exactly. Indeed *₃dr=S²vol₂ and *₃β=−dr∧*_2β for any angular one-form β. The three coefficient equations are A=6D/S², D'=B, B'−A=−D. For z=r/2 the remaining ordinary equation is D_zz+(4−6 csc²z)D=0. The elementary solution y₁=csc²z solves it, and y₁ times I(z) is the regular independent solution since I'=sin⁴z=1/y₁². There is no spectral assumption on a smooth mode of the entire compact group; only the open r<2π chart is used.

## Smooth center and the actual coordinate inverse

At the group origin D=r³/6+O(r⁵), B=r²/2+O(r⁴), A=r+O(r³), with D,A odd and B even analytic. In exponential coordinates x=r n,

    A Y dr+B dY = (B/r²)dP + [(A−2B/r)/r³] P (x·dx),
    D *_2 dY = 2(D/r³)(x×Tx)·dx.

Each bracket is smooth and analytic at the center because A−2B/r=O(r³). These give α=(Tx)·dx+O(r²|dx|); in particular it vanishes at the center and the derivative of its body components is exactly T, without imposing initial jets by hand.

Let X be the three coefficient functions defined by α=X·θ. Writing gY=∇_(S²)Y=2(Tn−Y n), Jv=n×v, the explicit map is

    X(r,n)=A Y n + U gY+W J gY,
    U=[sin r B+(1−cos r)D]/S²,
    W=[sin r D−(1−cos r)B]/S².

This follows by inverting the displayed 2D angular block in the actual Maurer coframe. In particular X=T x+O(r²), hence is a local analytic coordinate chart with nonzero determinant and no arbitrary local PDE data. At any regular X define the physical metric q=dX·dX and K=γ⁻¹(∂_body X)⁻¹ in its Euclidean coframe. Equivalently physical calculations may use (r,n) directly by pulling back q=dX·dX; no explicit elementary inverse X↦g is required. The Beltrami equation proves the body derivative is symmetric and traceless all along, and all the vacuum constraints and nonzero Weyl invariants follow as before.

## One check away from the initial jet

At the third principal axis n=e₃ and group radius r=π/2, direct differentiation of the displayed functions in the body frame gives the following exact matrix, not a fitted numerical Jacobian:

    24 M = [[940−285π, 60−15π, 0],
            [60−15π, 860−255π, 0],
            [0, 0, −1800+540π]].

To reproduce it take a=1,b=2,c=−3. At n=e₃ the angular coordinate columns of dX are (A c+2U(a−c),2W(a−c),0) and (−2W(b−c),A c+2U(b−c),0); the radial column is (0,0,c A'). Multiply these columns by the inverse of the matching Maurer matrix with angular block [[sin r,1−cos r],[cos r−1,sin r]]. Its off diagonals agree and the full trace is exactly zero. The upper block is positive definite and the last entry strictly negative: 3.14<π<22/7 bounds the two scaled diagonal entries below by 44,58, the off-diagonal magnitude by 13, and the last entry above by zero. The nonzero off diagonal ensures the two positive eigenvalues are distinct; tracelessness makes the negative eigenvalue strictly larger in magnitude than both. Thus this noncentral point also lies in a regular local chart with Petrov-I and nonzero E:B. We do not need injectivity on the entire group ball, or claim that one inverse chart extends across all intermediate radii.

**Checks.** ALBarberoExplicitBeltrami proves the radial primitive and ODE residuals for arbitrary sine/cosine symbols, actual angular body-frame inversion, and noncentral matrix inequalities. The accompanying short exact SymPy audit reproduces these two radial identities and the noncentral matrix from the formulas (no global integration or fitted data). Analytic smoothness, local inversion and the spacetime interpretation remain as stated. The previous general native matrix proof derives all vacuum constraints from the actual pure-gauge curvature and symmetric K.
