[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Detuned physical Lorentzian edge at arbitrary valence (analytic candidate)
Let n≥4 fixed, j_i comparable to J in compact strict polygon region Σj−2max j≥cJ, admissible spins, real fixed γ, and G the true uncorrected edge Gram. k=n−3, q=min_ε|Σ ε_i j_i|, P*=2k. Proposed complete order:
- p<P*: Tr G^p ≍ J^{k−3p/2}.
- p=P*: Tr G^p ≍ J^{−P*}[1+log(1+J/(1+q))].
- p>P*: Tr G^p ≍ J^{−p}(1+q)^{k−p/2}.
If q/J→0, normalized ρ_p for p≥P* selects collinear closed polyhedra in coherent POVM even with nonzero detuning; q≳J uniformly regular, no forced collapse. Six equal areas (cubical KKL) P*=6, ten unoriented balanced partitions equal by S6 symmetry; four equal P*=2; five equal no balance.

Upper: Inv dimension ≍J^k by admissible bending-tree intermediate box around a strict polygon. Cut each axial transfer at magnetic offset D near either pole, group signs into h,b legs. Common total spin within O(D) of both maxima, each group at least two at small D. Near maximum minus l the block multiplicity ≤C(1+l)^{h−2} from CG drops composing l. Thus rank O((D+1)^k), including common spin choice and multiplicities, or dimension at large D. Polar single-leg Schwarz residual radial integral O(J^-1(D+1)^-1/2), yielding s_m≤CJ^-1m^-1/(2k); take minimum with area-resonance norm CJ^-1(1+q)^-1/2. Sum p-powers.

Lower: minimizing sign partition maxima H_−=H_++q; L=H_+−u. Singlet v_Lαβ between two blocks with arbitrary real CG multiplicities. Uniformly for U=u+q/2→∞, U/J→0:
(2L+1)√U ⟨v,Gv⟩→4π^{3/2}/(1+γ²)^{3/2}.
Fixed-r integrand after factor (2L+1) is Σ_M h_{+,M}conj(h_{−,M}), blocks average products of t_m under squared CGs. At M=L−a, offsets sum u+a and u+q+a. At r=x/√U,a/U→y genuine polar beta CLT after canceling common exp(iγMr) yields exp[−(1+γ²)(1+y)x²], south conjugate same. Absolute tail: middle magnetic bands incur exp(−cJ min(r²,1)); same-pole bands incur exp[−c(u_block+L−|M|)min(r²,1)]. Mixed north/south high-spin overlap ≤poly(J)e^-cJ: high-spin projector bounded by (2H+1) angular average of high magnetic projector; expand polar Dicke products into half-spin products with ≤εJ flips, entropy exp(CH(ε)J). Opposite poles force mean deficit ≥cJ for any angle; Hoeffding dominates entropy. Polynomial magnetic count and shared φ(r) factors give envelope exp[−cU min(r²,1)](1+min(J,r^-2)); r>1 negligible. Rescale and dominated sum 8π∫x²dx∫_0∞exp[−(1+γ²)(1+y)x²]dy yields constant.

For u,u+q small relative to each spin, exact block multiplicity binom(u+h−2,h−2), respectively binom(u+q+b−2,b−2), from adjacent magnetic weights. For p≥1 Jensen on diagonals at p=P* sums u≳1+q to cJ to yield J^-p/u contributions, and p>P* u~large constant*(1+q). Uniform lower at U≥U0,U/J≤δ by subsequence. For below threshold fixed small u/J band supplies ≥cJ^k states totaling ≥cJ^{k−3/2}; top εJ^k sum upper C ε^{1−1/(2k)} J^{k−3/2} forces ≥cJ^k eigenvalues ≥cJ^-3/2 even for p<1. Analogously mesoscopic s_m ≍[J√(1+q+m^{1/k})] for m=o(J^k) near wall, not uniform smallest eigenvalue.

For X=1−C_ab², ||XG||≤CJ^-3/2 by prior magnetic bound. E_p X²≤CJ^-3 Tr G^{p−2}/Tr G^p ≤C/[1+log(1+J/(1+q))] at p=P*, log-convexity extends above. Coherent probabilities weighted closure RMS O(J^-1/2), all X→0 implies collinearity and balanced limiting sign partition. Below threshold weak spectral estimate and moment lower imply ρ_p(A)≤C_p μ_kin(A)^{1−p/(2k)} for positive shape effect. Near matched split spin deficit band multiplicity O((1+u)^{n−4}) and coherent pair-sum RMS imply mass O(ε^k). No collinear atom.

Exact Lean core MaximalBlockMultiplicity verified by stock Lean receipt 63fa575717f513b5d16b520c54d5fb9393d064aac1dcaf6b7b63464baf60ab3a. Analytic Lorentz/Gauss/trace proof remains candidate. These are local edge tubes, not complete spacetime amplitudes.
