[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual multi-slab vacuum solutions through the singular time refinement

The second single Dirichlet filling with slant offset 12 d² in continuum-regge-slant-cusp.md does **not** satisfy the additional interior-cap momentum equation simply by repeating it. Solving that missing equation changes the leading coefficient drastically, but the branch survives. For exactly static wall rods and unit wall clocks, every sufficiently fine d admits a nonflat stationary repeated solution on any number of forward timelike steps, with every original interior spatial edge and temporal diagonal varied. The cumulative selected closed-hinge curvature readout over a fixed physical time T tends to a nonzero value despite O(d²) differences in the endpoint spatial cap rods. This is a fixed spatial regulator, not a second smooth solution of Minkowski's Einstein initial-value problem.

## The actual static variational problem

Take any balanced diamond with distinct positive R,S, 2a²=R²+S². Spatial wall rods are fixed at the original flat values. In one homogeneous step the proper squared AB rod at both cap times is s; put q=b-s+d². The flat solution is s0=4a²,q=0. Write U(s,q) for the actual action per step with these boundary rods and unit clocks, keeping all cap terms. Then
     U_q=0, U_s=0
are exactly the two independent true interior equations on a repeating stack. In detail, U_q is the raw slant row. U_s is the sum of bottom and top horizontal momenta *plus* the slant row because q is held fixed. Top plus next bottom is exactly the freely varied intermediate spatial edge equation. Prescribing the two outer caps to have the computed s therefore gives an honest solution on a proper time interval, without making time periodic. Outer caps differ from flat by O(d²); we do not assert equality of both exact finite-step outer cap metrics between the two homogeneous branches.

At q=0 all prisms are literal product extrusions for any nearby s, even if the spatial edge already has angle deficit. Its worldsheet consists of two timelike triangles; the derivative of each area with respect to the forward diagonal is zero on this perpendicular extrusion. All spacelike internal hinge turns vanish. Therefore U_q(s,0)=0 identically, not just after linearization about Minkowski. U(s,0)=d V(s) up to q,s-independent terms, where V_s=delta(s)/(2sqrt(s)) by the spatial Schlaefli identity. With sigma=s-s0, r²=R²-sigma/4, t²=S²-sigma/4 and c0=-sigma/4 fixing the wall distance between neighbouring ring vertices, the spatial sector angle obeys cos(phi)=c0/(rt). Thus delta=2pi-4phi, delta_s(s0)=-1/(RS) and
     v=V_ss(s0)=-1/(4aRS)<0 .

## The mixed cubic, including the often missed conical term

Let e=d U_qqs at Minkowski, where s changes both horizontal squared edges and the *same* forward slant squared edge together. Split an actual common-cap variation Hs from Hq. Differentiate each simplex contribution 6Vm Lq E from the previous true Gram formula in the Hs direction. In addition there is A_qq epsilon_s for the two timelike halves of the spatial edge worldsheet. Here the exact timelike area on each half is sqrt(4s d²+q²)/4 and the two halves contribute -1/(8 a R S d) in total. The accompanying direct Gram script includes this term, which cannot be obtained by differentiating the flat-embeddable rod-family Hessian while moving the external wall. For general balanced radii the answer is
     e= -num/(32 R³ S³ a) = -12 A ,
     num=R⁴+10R²S²+S⁴, A=num/(384 R³S³a)>0.

Cross-check: the angular part of d U_qq on the static conical extrusion is, at leading thin time,
    [(r²-s/4)(1-c0/r²)+(t²-s/4)(1-c0/t²)]/[2sqrt(s) sqrt(r²t²-c0²)].
Add delta/(4sqrt(s)) from the timelike areas. Differentiating yields e/v=theta=1+a²(1/R²+1/S²)/4=num/(8R²S²)>0, in agreement with the independent full Gram calculation.

## Solving both rows without a fixed-N loophole

Set q=d² y and sigma=d² k. The same normalized Lorentz frames and signed-rapidity analyticity as in continuum-regge-slant-cusp.md apply with s varying about a conical extrusion. This is a two-variable finite slab, and U_q(s,0)=0 for all s, which removes any source term independent of q. Divide each equation by d³. The resulting analytic system extends through d=0 with limiting rows
    U_q/d³ -> A y²(y-12) + e k y,
    U_s/d³ -> v k + (e/2)y² .
For the second row one may integrate U_qs from 0 to q; in addition the static derivative is dV_s(s), so no momentum term is omitted. Eliminate k=-(theta/2)y². The first equation becomes A y²[(1+6theta)y-12] and has the simple nonzero root
     y* = 12/(1+6theta),  k* = -(theta/2)y*² .
Since v≠0 this is a nonsingular joint IFT point. There are consequently exact finite-d functions y(d)=y*+O(d), k(d)=k*+O(d) with both original rows zero. They depend on the single slab, not on the number of repeated steps. For a fixed T>0 take d=T/N; the repeated solution then satisfies every interior stationarity equation for every sufficiently large N.

At R=1,S=7,a=5, theta=723/98, y*=294/1109, k*=-318843/1229881. Keeping both caps fixed at exactly s0 and putting y=12 would leave the leading horizontal force (e/2)12² nonzero. Thus this is an actual new many-slab solution, not identically copying the old one.

## A physical, restricted curvature measurement

Let B_x be the sum A'_h epsilon_h over all closed hinges containing the true slant and projecting onto AB with an x-ring vertex. These are spacetime interior hinges, private to their slab even after concatenation; the signed deficit and the area derivative follow from the actual local metric. At q=0 these terms vanish for every s. At the flat point d partial_q B_x=(R²-a²)/(4RSa). The normalized regularity gives, on the stationary branch,
    B_x = [(R²-a²)/(4RSa)] y* d + O(d²).
Hence the sum over N=T/d genuine time steps tends to [(R²-a²)/(4RSa)] y* T, which is nonzero when R≠S. In the rational fixture it is -252T/5545, versus exact zero for the flat branch. The corresponding intrinsic cap deficit is (45549/1229881)d²+O(d³). The signed total slant force cancels, as required; we have not asserted nonzero integrated scalar curvature, a nonvanishing coarse Lorentz holonomy, or nonuniqueness for smooth continuum GR. What persists is an explicitly defined family-resolved geometric readout on the actual triangulation at fixed spatial mesh. No fixed simultaneous spatial refinement, bare spin foam stationary point, or quantum amplitude is inferred. The stock algebra, symbolic original derivatives, and analytical IFT/limit are distinguished.
