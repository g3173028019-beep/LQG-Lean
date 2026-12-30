[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Entropic cost of a macroscopic measured face on the full mixed area shell

Use the complete ordered, variable-N, singlet type-I area-window ensemble of horizon-mixed-area-ensemble.md. Four fixed marking disks are number quartiles, λ=1−β², E=kλ in units u, fixed tolerance δ>0. No weighting of bulk matter or foam histories. Two events that are often conflated turn out to have quantitatively different costs: requiring each disk to occupy its maximum allowed aligned channel, and merely seeing a large resultant in actual enclosing-loop measurements.

## Requiring four maximally fused real charge sectors
In a given disk word (j₁,...,j_m) the highest possible observed label L=∑j occurs once. All four disks can therefore be maximally fused in exactly h(L₁,...,L₄) independent singlets, where the level is inactive on this shell. In particular there is no product ∏(j+1) left in this dimension; that raw weight described the unconstrained word, not its aligned subspace.

Let s_A>0 solve ∑e^(−s_A f_j)=1. Put π^A_j=e^(−s_A f_j), b_A=∑π^A f_j, ρ_A=∑π^A j/b_A, and I(s)=∫_(−δ)^δ e^(s x) dx. The same nonarithmetic renewal theorem and parity-return proof as in the full shell now apply to an exact word counting tilt with π^A. In its typical word N≈E/b_A and L_i/E→ρ_A/4 in each consecutive quarter with arbitrarily polynomial control off fixed tolerances. For even total parity, h=ρ_A E/4+o(E); for odd it vanishes. The upper bound h=O(E) excludes rare-word contamination of the leading term. Thus
    Z_align ~ [I(s_A)ρ_A/(8b_A)] E exp(s_A E).
This is not the partition sum of an unconstrained four-puncture space; every fine ordered word and all four actual top-channel contractions have been counted.

Dividing by the actual full-shell Z from the preceding note gives
    P_align ~ [I(s_A)b₀ρ_A/(8 b_A I(s₀))] sqrt(π/2) D^(3/2)
                       E^(5/2) exp[−(s₀−s_A)E].
Here s₀=.8610064284..., s_A=.5076366811..., s₀−s_A=.3533697473..., b_A=3.2613211682..., ρ_A=.7506994494... . In the aligned *conditional* ensemble the resultant's ordinary area totals ∑f(L_i)/E→ρ_A: roughly 24.9% of ordinary fine area is still not counted by four bare positive punctures, despite exact top-channel selection. Each true coarse fundamental trace tends to 2cos(πλρ_A/4). This is distinguished from assuming a homogeneous round horizon, which does not follow from four measured class sizes.

The polarized pressure below is the already-derived single marked-terminal-charge pressure from horizon-exact-rotating-rate.md; it is not counted as a new equation of state. What is new is that the same rate holds for four independently measurable internal magnitudes while the true TOTAL boundary charge remains exactly zero, and that its cost differs exponentially from insisting on four exact top channels.

## A sharp rate for any macroscopic retained-area threshold
Let h>0 now denote a real magnetic tilt, not an intertwiner dimension. Its character is χ_j(h)=∑_{m=−j:2:j}e^(h m)=sinh((j+1)h)/sinh h. Let s(h)>h solve
    ∑_j e^(−s(h) f_j) χ_j(h) = 1.
The sum decreases from infinity at s=h (f_j−j→1) to 0. Define a probability on actual colour/magnetic pairs π_(j,m;h)=exp[−s(h)f_j+h m]. Then s′=E_h m/E_h f and s″=E_h[(m−s′ f)^2]/E_h f>0. At h=0 the tilt is symmetric, s(0)=s₀, s′(0)=0 and s″(0)=D. As h→∞, s(h)−h→0: for each fixed c>0, at s=h+c use χ_j(h)≤e^(h j)/(1−e^(−2h)) and f_j−j≥√3−1; dominated summation forces the normalization below one. Strict convexity then gives lim s′=1. Thus for every requested retained fraction 0<ρ<1 there is one h_ρ>0 with s′(h_ρ)=ρ. Write
    I(ρ)=s₀−s(h_ρ)+h_ρρ.
In the *actual four simultaneously measurable spherical charges* l_i,
    lim_(k→∞)  E^(−1) log Pr[∑ f(l_i) ≥ ρ E] = −I(ρ).
This includes all allowed puncture numbers and all colours, and does not substitute a single magnetic projection for the resultant.

Derivation. For each microscopic word in a disk B, ∏_{i∈B}χ_{j_i}(h)=∑_l b_B(l)χ_l(h) exactly. Under tilted word weighting e^(−s(h)S)∏χ_j(h), assign resultants with conditional probabilities b_B(l)χ_l(h)/∏χ_{j_i}(h). Given l one can also sample a magnetic m with law e^(h m)/χ_l(h), for which l−m is an even geometrically bounded random variable independently of l (tail ≤e^(−2hp)/(1−e^(−2h)) at 2p). The marginal total magnetic value per disk has exactly the same law as the sum of microscopic tilted weights by the character identity, including all multiplicities. In the renewal band the tilted typical words have l_i/E→s′(h)/4 with exponential accuracy at fixed nonzero tolerances: the area and magnetic increments have exponential moments locally since s(h)>h; union over O(E) possible N and possible disk endpoints and use Chernoff. Total even parity has asymptotic weight 1/2 by the two-colour return argument, also for this tilt. Then h₄(l) (the exterior singlet multiplicity) is of order E when all l_i/E are within a small tolerance of equal positive values and parity is even.

To return to the actual physical dimension, the tilted weight for the four labels is multiplied by
    exp(s(h) S) × h₄(l)/∏χ_l(h) ,
along with the tilt's renewal normalization. At h>0 the ratio χ_l(h)e^(−h l) lies in [1,1/(1−e^(−2h))]. S differs from E by at most δ, ∑f(l_i) differs from ∑l_i by <4, and h₄(l)≤O(E). This proves the upper bound s(h)−hρ per unit E before division by full Z. For a lower bound tilt to ρ′>ρ, retain the positive even-parity typical set l_i/E near ρ′/4 on which h₄(l)≥cE, pay at most exp(−h(ρ′+ε)E), and then send ε↓0 and ρ′↓ρ. Division by full Z gives I. Near zero I(ρ)=ρ²/(2D)+O(ρ⁴); as ρ↑1, I↑s₀ since the positive decreasing convex s(h)−h tends to zero with h(1−s′(h))→0. No finite-k endpoint approximation is used in this rate statement.

For comparison at the typical retained fraction of the forced-aligned sector ρ_A=.7506994494..., I(ρ_A)≈.29144303 < .35336975. Thus merely measuring that high a total resultant in this physical ensemble is exponentially MORE probable than all four disks actually being maximally fused. At ρ=.5 the rate is approximately .11051523. Numerical finite windows depend on δ and k; do not substitute these large-deviation rates for exact short-word probabilities. The all-max prefactor was computed separately and is not determined by the single large-deviation exponent.

All thermodynamic/renewal arguments here are analytical and subject to the stated ordered-marked counting convention. No claim of a dynamically preferred horizon microstate.
