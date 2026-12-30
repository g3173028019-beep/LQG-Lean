[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Same-level isolated-horizon area-preserving repacking, with and without neutral pairs

**What is held fixed.** On the genus-zero type-I SU(2)_k isolated horizon use positive doubled labels s, their ordinary area A_s=u f(s), f(s)=√[s(s+2)], and u=4πβℓ_P². The physical area window is |∑A_s−k(1−β²)u|<ε. References for these inputs: Engle--Noui--Perez--Pranzetti, arXiv:1006.0634 Eqs. (105),(110), and the integrable two-label SU(2)_k fusion rules. A group of exterior punctures in its maximal allowed (sum of labels) channel has fusion multiplicity one; a neighboring pair of identical labels can be placed in its exact vacuum channel (also multiplicity one). Inserting normalized trees/cups inside a marked disk is an isometry from the actual exterior spherical block. The argument therefore preserves the *entire exterior Wilson algebra and its state*, not just a spin expectation. Spectators must be vacuum-fused with trivial braid history. Fine loops entering the disk, puncture counts and internal intertwiner measurements are deliberately not preserved. This is a kinematical horizon-state comparison, not a dynamical foam transition or equality of interior metrics.

**Exact all-seed construction using real punctures, not a classical tag.** Let a≥1 be any seed doubled colour and D=a(a+2). Define positive integers x_n,s_n by

    (a+1+√D)^n = x_n+s_n√D,  (x_0,s_0)=(1,0).
    J_n=x_n−1=a M_n,  f(J_n)=s_n f(a).

Indeed x_n²−D s_n²=1. Multiplication by the displayed positive unit gives x_n=(a+1)x_(n−1)+D s_(n−1), s_n=x_(n−1)+(a+1)s_(n−1); hence M_n−s_n=M_(n−1)+s_(n−1) and

    M_n = s_n+2∑_{r=1}^{n−1} s_r.

Start with M_n actual colour-a punctures on a patch, fused in their unique maximal channel J_n. Replace them with one physical J_n puncture and one genuine vacuum-fused pair (J_r,J_r) for each 1≤r<n. The exterior charge is the same J_n. The ordinary area of the patch is EXACTLY the same u M_n f(a) on both preparations; this holds without changing k, tolerating any error in the area, or redefining an area operator. The number of punctures falls from M_n to 2n−1 (logarithmic in M_n at fixed a). Use four such patches to get genuine singlet states on S², choosing the same arbitrary H₄(J_n,J_n,J_n,J_n) state in both preparations. For a=1 the examples are 6→3, 25→5, 96→7: e.g. six half-spins become one doubled 6 plus two doubled 1 in their joint singlet, since √48+2√3=6√3 exactly. More sharply, n=2 at arbitrary a removes 2(a+2) punctures in favor of one J=2a(a+2) and one pair (a,a). The fine geometric area of every individual face can grow macroscopically as a→∞; the relative contribution of the neutral pair is 1/(a+2), but its absolute area 2A_a is real.

A single retained Jₙ puncture without this compensation **cannot** do it. In every binary fusion a,b→c with a,b>0, f(a)+f(b)>f(a+b)≥f(c). Positivity applies to every sector, so coherently mixing channels or merely reclocking cannot evade it. The neutral pair construction therefore addresses a genuine obstruction. A pair can carry zero *charge* and nonzero *ordinary area*: the correction is operationally visible with individual Casimir/Wilson measurements. It is not an everywhere smoothly parallel subdivision of an outer face.

**What if even back-to-back neutral spectators are forbidden?** Different aligned positive-colour *repartitions* can preserve both true total spin and area with no spectator, although no individual group can simply be merged to one puncture. Example in one marked patch:

    [25,1,1,1,1,1]  versus  [6,6,6,6,6].

Both are maximally fused to doubled spin 30, both have area 20√3 u, and the maximal trees have multiplicity one. Preparing the same state on the external H₄(30,30,30,30) gives identical exterior Wilson PVMs exactly. The two internal marked disks are not the same surface measurement. The summed *Weyl-shifted* raw class angles differ by θ per puncture removed, so no equality of every individual HHR subface holonomy is asserted.

There is a sharp efficiency bound. Let w(a)=f(a)−a, increasing from √3−1 (a=1) to 1 without attaining 1. If a repartition into strictly positive aligned labels preserves both total doubled charge and total ordinary area, it must preserve ∑w. Consequently N_after/N_before>w(a_min) when all input labels are ≥a_min and the counts are finite, in particular >√3−1 universally. This fraction is a sharp infimum, not an asymptotic estimate without an example. Fix seed a, use the exact integer sequences above, d_i=M_i−s_i. For indices 2≤m<n form:
    
    fine:   d_m punctures J_n plus p=d_n s_m−d_m s_n punctures a;
    coarse: d_n punctures J_m.

All charges are physical, and f(J_i)/f(a)=s_i. After dividing charges by a the two sums are d_m M_n+p=d_n M_m; the two areas divided by A_a are d_m s_n+p=d_n s_m. Both admit multiplicity-one maximal fusion to the same large charge. Put a+1=cosh t so x_i=cosh(it), s_i=sinh(it)/sinh t. The numerator of p is proportional to sinh(nt)−sinh(mt)−sinh((n−m)t)>0. As n→∞ with m fixed, d_n/s_n→h=√D/a−1. The ratio N_after/N_before tends to

    h/(h s_m−d_m)=(√D−a)/(1−exp(−m t)).

Let m→∞: the ratio tends to w(a), proving sharpness for every minimum colour a. For half-spins the maximal asymptotic reduction with no neutral spectators is 2−√3≈26.795% of the punctures; the logarithmic-count protocol above evades this only because of its physically observable anti-aligned vacuum pairs. The simple six-versus-five example is the first integer instance after dividing a common multiplicity.

**Physical level/window is attainable.** A four-patch state of either equal-area pair has the same area A, and for macroscopic labels k≈A/(λu) exceeds four times a retained patch charge (λ=1−β²<1), so the needed integrable maxima and cups exist. To meet an *arbitrarily narrow fixed* positive tolerance at fixed β, without presuming equidistribution of any lacunary Pell sequence, repeat an entire pattern h times identically in each preparation. All h patched charges may be coupled maximally then the four bundles closed to a singlet. Multiples of A/(λu) approach integers arbitrarily well (or exactly for a rational number) and can be arbitrarily large. This leaves the puncture ratio, exterior equivalence and exact area identity intact. If one wants just one copy of each of four named patches, instead include an identical set of b elsewhere unlinked (1,1) cups in *both* spheres. By choosing b, the window is hit whenever 2√3/λ is irrational (e.g. β=1/2). For arbitrary β the repeated-pattern construction, not a claim of density for rational steps, is sufficient. These do not assert that every prescribed k or unpadded pattern lies in its window.

**Exact spectroscopy of the binary mismatch.** Conversely an area difference is not noise. Let r=(a+b−c)/2 be the true integer fusion deficit. In units u the measured binary difference is 2r+e, e=w(a)+w(b)−w(c). For a,b>0 in the maximal channel r=0,

    2√3−2√2 ≤ e < 1.

The minimum occurs for a=b=1 because w' is strictly decreasing and w(a)+w(b)−w(a+b) increases in each variable; the supremum is approached at both labels large. For r≥1, write a=r+x, b=r+y, c=x+y with nonnegative integers x,y (the level only restricts this set further). Then the sharp over-all-levels band is

    w(r) < e ≤ 2w(r).

For positive real arguments w' is decreasing. At fixed y the function e(x,y) decreases in x if y<r and increases if y>r, with the continuous limit at zero (no derivative at zero required). Thus its lower envelope is either lim_(x→∞)w(r+y) or w(r)+w(r+y)−w(y), both ≥w(r), strictly at all finite configurations; the infimum is approached along y=0, x→∞. The upper endpoint is e(0,0)=2w(r), while the alternative envelope at infinity is ≤1<2w(r). All extrema respect the usual triangle rule and can be realized/approached at large enough level. Successive allowed bands have a uniform gap ≥u in physical units: for r≥1 the gap divided by u is 2+w(r+1)−2w(r)>1, tending to 1; between r=0 and 1 it is 1+w(1)=√3. Thus the calibrated spectral projection floor[(A_a+A_b−A_c)/(2u)] recovers precisely the actual charge loss r; with resolution better than u/2 and nearest-allowed-band decoding the labels remain distinguishable independent of how large a,b were. Vacuum input has d=r=0. For a tree, ∑r_v=(∑j_i−L)/2 is invariant under rebracketing, even though incompatible intermediate spectral projections need not commute.

The stock leaf verifies the integer norm, area-count recurrence, actual Casimir squares and two-charge identities; unitarity of the fusion tree/cup realization, area interpretation, sharp efficiency limit and band analysis are analytical steps. Attached script checks the exact construction, measurement interval, physical seeds and count extremality numerically on selected cases only.
