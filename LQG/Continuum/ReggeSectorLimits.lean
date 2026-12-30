import LQG.Continuum.ReggeLatitudeMeasures
import LQG.Continuum.ReggeAngularSectors
import LQG.Continuum.ReggeProductEinsteinTensor
/-! Rectangular observation windows, not only zonal averages. In a
nonpolar latitude annulus the angular sectors have exactly the same
share of each complete ring's cone curvature and each band's area.
Choose the half-open sector (a/q,b/q]; cutting the two end columns
costs at most their vanishing angular share. The 4D result concerns
this deterministic product family, not an unrestricted quantum foam. -/
noncomputable section
open Filter Finset Real
open scoped Topology
namespace LQG.Continuum.LatitudeRegge
def rayShare (m a b q:ℕ):ℝ:=((sectorRays m a b q).length:ℝ)/(m:ℝ)
theorem ray_error (m a b q:ℕ)(mp:0<m)(ab:a ≤ b)(qp:0<q):
 |rayShare m a b q-((b:ℝ)-a)/q|<1/(m:ℝ):=by
 let N:=(sectorRays m a b q).length
 obtain ⟨A,B⟩:=one_ray_error m a b q ab qp
 have H:(q:ℝ)*(N:ℝ)<(m:ℝ)*((b:ℝ)-a)+q:=by exact_mod_cast A
 have J:(m:ℝ)*((b:ℝ)-a)<(q:ℝ)*(N:ℝ)+q:=by exact_mod_cast B
 have mm:0<(m:ℝ):=by exact_mod_cast mp
 have qq:0<(q:ℝ):=by exact_mod_cast qp
 change |(N:ℝ)/m-((b:ℝ)-a)/q|<1/m
 rw [abs_lt];constructor
 · field_simp [mm.ne',qq.ne'];linarith only [J]
 · field_simp [mm.ne',qq.ne'];linarith only [H]
theorem shares_converge (M:ℕ→ℕ)(mh:Tendsto M atTop atTop)(a b q:ℕ)(ab:a ≤ b)(qp:0<q):
 Tendsto (fun n=>rayShare (M n) a b q) atTop (𝓝 (((b:ℝ)-a)/q)):=by
 have V:Tendsto (fun n=>(M n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp mh
 have Z:Tendsto (fun n=>1/(M n:ℝ)) atTop (𝓝 0):=by simpa [one_div] using tendsto_inv_atTop_zero.comp V
 apply Metric.tendsto_atTop.mpr;intro ε hp
 obtain ⟨N,S⟩:=eventually_atTop.mp ((Z.eventually_lt_const hp).and (mh.eventually (eventually_ge_atTop 1)))
 refine ⟨N,?_⟩;intro n hn
 rw [Real.dist_eq]
 exact (ray_error (M n) a b q (S n hn).2 ab qp).trans (S n hn).1

theorem annular_sector (M:ℕ→ℕ)(mh:Tendsto M atTop atTop)(a b q:ℕ)(ab:a ≤ b)(qp:0<q)
 (upper lower:ℕ→ℝ){U L:ℝ}(hu:Tendsto upper atTop (𝓝 U))(hl:Tendsto lower atTop (𝓝 L)):
 Tendsto (fun n=>rayShare (M n) a b q*(upper n-lower n)) atTop
 (𝓝 ((((b:ℝ)-a)/q)*(U-L)):= (shares_converge M mh a b q ab qp).mul (hu.sub hl)

/-- In a product of two observed angular regions of equal curvature Λ,
every entry of the densitized Einstein residual tends to zero.
The hypotheses on K₁,A₁,K₂,A₂ are the curvature and area measures
of each individual mesh, not a four-dimensional tensor equation. -/
theorem product_einstein_limit (A B K G:ℕ→ℝ)(lam a b:ℝ)
 (ha:Tendsto A atTop (𝓝 a))(hb:Tendsto B atTop (𝓝 b))
 (hk:Tendsto K atTop (𝓝 (lam*a)))(hg:Tendsto G atTop (𝓝 (lam*b)))(i j:Fin 4):
 Tendsto (fun n=>ProductRegge.observable i j lam (A n) (B n) (K n) (G n)) atTop (𝓝 0):=by
 simp_rw [ProductRegge.block_law]
 cases e:ProductRegge.inFirst i
 · simpa [e] using (hb.const_mul (2*(ProductRegge.kron i j:ℝ))).mul ((ha.const_mul lam).sub hk)
 · simpa [e] using (ha.const_mul (2*(ProductRegge.kron i j:ℝ))).mul ((hb.const_mul lam).sub hg)
#print axioms product_einstein_limit
end LQG.Continuum.LatitudeRegge
