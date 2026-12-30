[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A moving vacuum geometry forces deconcentration in physical Planck-frequency, even when its full material energy tends to zero

The preceding result constructs pure original signed HLL states supported in [−η_i,η_i] with η_i→0, having the same energy law on each graph yet carrying ten adjustable marked Weyl expectations on a genuine nonlinear vacuum limit. Does this mean the limiting zero-energy eigenspace itself supplies the observed physical evolution? No: a distributional obstruction follows from the actual **material volume clock**. It rules out even a finite collection of narrow spectral concentrations, not only an exact eigenstate, and quantifies why shrinking physical energy and continued observable proper-time evolution are compatible.

## 1. One bounded real geometric meter is sharp along this true vacuum history

Take the same torus vacuum solution near CMC Kasner with the five true constraint-solved waves as in `hll-actual-vacuum-weyl-shrinking-energy-window.md`, choosing time strictly before a caustic and T sufficiently short. Its physical material volume satisfies V̇(0)=∫trK dV=V(0)>0. Therefore for the bounded strictly increasing calibration m(t)=V(t)/(V(t)+V_*), with V_*=V(0)>0 fixed, there are T>0,v>0 such that m(t)−m(s)≥v(t−s) on 0≤s≤t≤T. This slope is for the actual nonlinear four-dimensional **vacuum** development and its common smooth positive-dust approximants, not the volume in a fiducial coordinate cell.

On each resolving true graph use the bounded physical observable M_i=Vhat_total/(Vhat_total+V_*), the total original positive AL volume of the complete marked torus, not a relational coordinate label carried along by hand. Its norm is ≤1 independently of graph, and it commutes actual material translations. The proper evolution is the unaltered self-adjoint **signed** massless HLL material source U_i(t)=exp(−it H_i/h_i). With the preceding choices of positive-density approximants, then graphs, then restricted pure states φ_i and widths h_i, the original finite-time semiclassical packet comparison gives

    s_i := sup_(0≤t≤T) ||(M_i−m(t))U_i(t)φ_i|| → 0.

Use finite-time localized symbol concentration also for the bounded square, on each compact regular fixed-graph trajectory. One can first approximate the continuous total volume/calibration by fixed regular bounded cutoffs along the nondegenerate tube all graph branches occupy. The smooth signed vacuum-limit solution and the resolved full time-trajectory comparison have uniform-on-compact times; h_i may be narrowed after each comparison. The exact energy cut changes the seed by arbitrarily small norm, uniformly at all times by unitarity. All chirped packets of the previous result have the *same* M_i distribution at every time, since their pure-state preparation unitary is built from translations and commutes both M_i and U_i(t). Thus this clock test applies to the same local Weyl-controlling family, including the balanced pure superpositions. An instantaneous ten-component mean alone would not have implied this hypothesis.

## 2. Survival bound from physical readings, without differentiating graph generators

For the actual spectral law μ_i of H_i in the chosen pure seed, put χ_i(t)=∫exp(−it E/h_i)dμ_i(E)=⟨φ_i,U_i(t)φ_i⟩. Insert the same self-adjoint bounded M_i in this matrix element from both sides. Cauchy–Schwarz and the two stated rms errors give exactly

    |m(t)−m(0)| |χ_i(t)| ≤ 2 s_i,
    |χ_i(t)| ≤ min(1,d_i/|t|),   0<|t|≤T,     d_i=2s_i/v.

The negative-time inequality uses |χ_i(−t)|=|χ_i(t)|, not evolution of the classical solution backward. No derivative of an expectation after sharp spectral projection has been interchanged with a limit. Every sufficiently small *fixed* nonzero time separates the sharp material volume readings; χ_i(t) therefore tends to zero on the entire punctured time interval. The energy characteristic function is identical for every pure chirp.

If an exact occupied spectral band has half-width η (center arbitrary) then the rotated real part of χ(t) is ≥cos(ηt/h) whenever ηt/h≤π/2. At t=2d_i≤T the geometrical bound gives |χ|≤1/2. Necessarily

    η/h_i ≥ π/(6d_i) = π v/(12 s_i).

This is a physical time-resolution cost, not a lower bound on absolute energy. In particular η_i→0 requires h_i to go to zero sufficiently faster for this unscaled peaked-worldtube comparison. For a fixed ℏ and fixed unscaled slope, the exact window cannot be narrowed to zero while retaining the observed sharp evolving volume. If the spectral variance exists, the scale of the standard deviation itself must grow in Planck units. Directly, with a_i the mean energy, ||[exp(−it(H_i−a_i)/h_i)−1]φ_i||≤|t| ΔH_i/h_i by the scalar inequality |e^(−ix)−1|≤|x|. At t=2d_i the norm on the left is at least one because |χ_i|≤1/2. This gives ΔH_i/h_i≥1/(2d_i)=v/(4s_i), independent of any support assumption.

## 3. No narrow Planck-frequency clusters can hide far from the mean

The variance bound alone can be satisfied by a tiny far tail even with most spectral weight concentrated in one stationary component. This loophole is removed for the actual moving-state sequence. For R>0 let

    Q_i(R)=sup_b μ_i([h_i(b−R),h_i(b+R)]).

Take L=min(T,π/R)>0 and the nonnegative Fejér majorant

    K_L(y)=[sin(Ly/2)/(Ly/2)]²
          =(1/L)∫_(−L)^L (1−|t|/L) exp(it y) dt.

The value at zero is one. For |y|≤R, K_L≥4/π² by the positive chord bound for sine on [0,π/2]. Integrating K_L(E/h_i−b) against the **actual positive quantum spectral measure**, then taking absolute values on the temporal Fourier integral, yields uniformly in the center b

    Q_i(R) ≤ (π²/(4L))∫_(−L)^L (1−|t|/L)|χ_i(t)| dt
           ≤ (π² d_i/(2L))[1+log(L/d_i)]    if 0<d_i<L.

If s_i=0 identically at finite i this would force χ_i(t)=0 for every small nonzero t, impossible for a normalized normal spectral state since χ_i is continuous at zero. Thus d_i>0 at every finite index. For every fixed R, Q_i(R)→0. More generally the same is true for R_i whenever R_i d_i→0: d_i/L_i→0 and z(1+log(1/z))→0. At any moving center and even in any fixed finite union of moving windows of width O(h_i) the occupied probability goes to zero. For physical windows of half-width o(h_i v/s_i) it likewise vanishes. This excludes a narrow dominant energy multiplet with rare broad tails, and implies that the number of fixed Planck-frequency bins needed to capture any prescribed positive mass diverges, regardless of how their centers are chosen. It is not a claim about the complete operator spectrum, its spectral type, or energies of unrelated states.

Thus the same genuine geometrically evolving states exhibit **two distinct limits**: their physical signed energy is arbitrarily close to zero, yet their occupied frequencies E/h_i necessarily spread beyond every bounded family of moving bands. A literal normal zero-energy vector evolves by a global phase and fails the volume clock test. Fixed physical Planck macroscopic dilations must also rescale the physical clock and volume slope; this inequality should not be transferred keeping all those dimensional quantities unchanged.

**Verification scope.** The Fejér/spectral estimate and concentration proof are analytic inequalities for bounded original volume measurements and the signed-source spectral theorem. The verified prior geometrical inputs are the exact CMC vacuum/clock construction and true translation-compatible signed graph evolutions. No additional parameter scan or whole-project test is used.
