[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact Δ₃ fixture and curvature control
Physical unit-spin increment phase in Han–Krajewski arXiv:1304.5626 §9: η eigenvalue actual SL2C face holonomy on oriented matched spinor line; χ=(conjη/η)exp(−2iγlog|η|), invariant under η→−η. Eqs9.1–9.3. Proper oriented/time-oriented branch η=±exp(εΘ/2) gives χ=exp(−iεγΘ), time-reversed π rotation η=±i exp(εΘ/2) extra −1. Keep shared coherent-frame phases.

Equilateral core abc radius2 in spatial plane. Fan vertices u_i above centroid in 1+1 transverse plane with squared heights (1/3,2,13/3), sheet signs (+,+,−). g_ij inner product, D²=h_i²+h_j²−2g, Δ=g²−h_i²h_j²>0. Core area 3√3; outer triangles two core + u_i C_i=√(3(1+h_i²))=(2,3,4). One core +u_i,u_j choose B=(5/6,7/2,8/3), 4B²=4D²−Δ, g=(√209/3−4,−3,√69/3−4). All outer tetra have positive transversal 2-Gram D²−Δ ≈(0.69144,12,7.05769), 4-Gram negative. Bounds 14.456<√209<14.457 and 8.306<√69<8.307; all shared metrics agree. J multiples6 gives exact integer outer spins; l integer in [0,6J], center 3√3J.

Sector r=acosh(|g|/(h_i h_j))≈(0.0774091457,0.1948802534,0.2202724861). Oriented cyclic fan proper Θ=r12−r23−r31≈−0.3377435938. All ± rapidity sums have magnitudes 0.0520169130,0.1028013784,0.3377435938,0.4925618852. Zero sum would permit joint realization in 1+1 plane, requiring 3-Gram det0; exact obstruction excludes. All r<1/2 via 64g²<81h_i²h_j²; hence no 0/π shift resonance at γ=1 for these signs.

Flat/control: hold h_i,B23,B31 fixed; r12^0=r23+r31; g0=h1h2 cosh r12^0; B0=½√[4(h1²+h2²−2g0)−g0²+h1²h2²]≈.72606384862855. Tetra positivity remains D²−Δ≈.435927. ∂Θ/∂B12=−4B0/[(4+g0)√(g0²−h1²h2²)]≈−1.70352324626. Actual JB12=round(JB0+c√J), J multiples6, yields √JΘ→−1.70352324626c; c=0 gives O(1/J). True fixture, no measured κ or simulated foam claim. Finite exact face areas and nonflat obstruction in DeltaThreeBoundaryFixture; asymptotic packet analysis in preceding note.
Stock exact core receipt a8d3859673368e3beb4d9ad15251d3e70726f768c0b6ba3bf157abce08158ca1.
