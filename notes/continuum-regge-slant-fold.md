[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Nonlinear vacuum fillings and the actual Airy fold of a non-cospherical Regge cavity

The missing linear slant row of continuum-regge-diamond-clock.md is **not** a continuum of flat extensions or even a true local vacuum degree of freedom. Its original action has a nonzero cubic. An independent perturbation of just one wall rod makes the fixed complete boundary data have either **two locally distinct real Lorentzian stationary fillings or none nearby**. The result uses 16 original Lorentzian 4-simplices and a single genuine bulk edge, at finite time step and without matter.

## Exact cubic without introducing a replacement potential

Take the same spatial bipolar diamond, one time step of thickness d, and fix the entire intrinsic boundary including both spacelike caps. All vertices lie on the boundary. The only free squared edge is the forward body slant b=A^-B^+, with Minkowski value bflat=4a²-d². Write x=b-bflat, and take the staircase order A,B, then the x-ring vertex, then the y-ring vertex in each tetrahedron (a single consistent order on the 3-ball). Let S be the original Lorentzian Regge action with the Dirichlet exterior terms; the real analytic branch is fixed on an open non-null neighbourhood. Every varying hinge containing this interior edge is internal. At the balanced non-cospherical shape 2a²=R²+S², with distinct positive radii, the direct variations of this action are

    g = S_bb = 0 ;
    c = S_bbb = -(R⁴+10R²S²+S⁴)/(16 R³S³ a d) < 0 .

Here the letter S for the second radius is distinguished by its use in radius products. In a single radial wedge let H be the constant first b derivative of its squared-edge Gram; T the barycentric-normal matrix, M=T G^-1 T^T, K=T G^-1 H G^-1 T^T. For a hinge with opposite indices u,v put E=K_uv-(M_uv/2)sum_{j=u,v}K_jj/M_jj. Let F=(sum z)^2-2sum z² in the three signed squares, L=F'/F, and V the real magnitude of the oriented 4-volume (one initial wedge simplex has 6V=d a R S/2). The angle contribution to A' epsilon' is 6V L E, also away from the flat background. The cubic of A epsilon has **an additional** A'' epsilon' relative to differentiating this expression: the full flat contribution is
    6V {[(tr G^-1 H/2)L + 2F''/F - (3/2)L²]E + L E'}.
This follows by differentiating the original first equation S_b=sum A'epsilon and using zero initial interior deficits. The derivatives M'=-K and K'=-2T G^-1 H G^-1 H G^-1 T^T require no branch-dependent inverse cosines at the flat point. The script computes every such term in all four staircase simplices of a wedge. The result is symmetric in the two radii. Multiplying by four gives c above, including both opposite-sign families of individual linear hinge deficits.

Let w increase the squared length of a **single** original boundary slant A^- to one positive x-ring vertex on the upper cap, with every other boundary edge fixed. This is a legal Dirichlet-wall perturbation preserving the Lorentz chamber for small |w|; it is not a common wall-lapse displacement. Two adjacent wedges contain this rod. The independently contracted mixed Hessian, including both, is

    h = S_bw = (a²-S²)/(8 R S a d) .

It is nonzero at any balanced diamond with R≠S. For R=1,S=7,a=5,d=1/5 these coefficients are exactly c=-723/1372 and h=-3/7. No spatial five-point set is co-spherical, and all simplices and required boundary faces are non-null.

## Solving the genuine edge equation

The unique interior equation is S_b(x,w)=0, *not* a selected projection. It reads h w + (c/2)x² + O(w²+|wx|+|x|³)=0. By the implicit function theorem solve uniquely for w and then the one-dimensional Morse lemma gives the complete classification in a local neighbourhood. In the displayed rational slab,

    w = -(241/392) x² + O(x³);
    w<0: x_± = ±sqrt(392/241)*sqrt(-w) + O(w);
    w=0: the flat filling is isolated;
    w>0: no nearby real stationary filling.

At zero the formally free first-order slant therefore fails the second-order integrability test. For any fixed finite number of identical slabs with *outer* Dirichlet data, the same conclusion holds at the undriven point: the horizontal interior-edge block is diagonal nonsingular at the balanced shape, all mixed horizontal/slant rows vanish. Eliminate the interior horizontal edges analytically. The reduced slant equations are (c/2)x_i²+O(||x||³) since every original single-step slant is private to its slab and the eliminated corrections are quadratic. Summing them shows local isolation in finite dimension; no uniform radius in the number of slabs is asserted.

For w<0 the two actual fillings are not just different coordinate labels. The x-ring grouped bulk-hinge contribution to S_bb is nonzero before cancellation against the y-ring; thus at least one actual interior deficit has nonzero b derivative and differs at order sqrt(-w) on the two branches. Their wall tractions differ at leading order 2h sqrt(392/241)sqrt(-w), and their on-shell actions differ by -(2c/3)(392/241)^(3/2)(-w)^(3/2). Alternatively tune a but preserve exactly flat-embeddable wall and cap data. There is the persistent flat branch and a second curved branch x=-2g(a)/c+O((a-5)²), since g(a)=(R²+S²-2a²)/(4RSad) has nonzero derivative. At the rational point its slope is -1960/723. These are local statements, not existence or multiplicity over an unrestricted domain of metrics.

## What a finite local length integral would measure

For smooth compact support sufficiently near bflat, amplitude A(0)≠0, real contour and phase J S of this *same* length action, ordinary cubic stationary phase yields a genuine Airy transition. At w=J^(-2/3)v, bounded v, peel off exp(iJ S(0,w)). The leading contribution is

    2pi A(0)(2/|c|)^(1/3) J^(-1/3) Ai(sign(c) h (2/|c|)^(1/3) v).

The oscillatory, two-real-saddle side has negative Airy argument; the positive side has no local real stationary point. This is a locally cut off Regge length integral, **not** the full EPRL spin amplitude, its global contour, or fixed-J evidence for spacetime instability. Exact symbolic script proves the finite causal Gram derivatives; Lean checks balanced cubic algebra and finite rational certificates. Local IFT/Morse and uniform stationary-phase arguments are analytical.
