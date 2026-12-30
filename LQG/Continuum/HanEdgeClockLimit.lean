import LQG.Continuum.PhysicalClockProbe
import LQG.Continuum.ClockRoundingCore
import LQG.Continuum.HanCylinderVacuumSpectrum
import LQG.Continuum.HanFiniteExceptionalFugacities
/-! Compactness is for an edge-removed, anchor-normalized clock observable
of the microscopic signed Han cylinder. The unknown (Eq.29) additive
vacuum subtraction and the unanchored physical finite-box trace are
not obtained by normalizing away their growth. -/
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect ClockProbe
variable {a b c m:ℕ}{t g:ℝ}
def thermalPacket (L:CylinderLevels a b c m t g)(j:Fin L.dim)
 (peak:∀i,|L.value i| ≤ |L.value j|)(rp:0<|L.value j|)(N:ℕ):Packet where
 d:=L.dim
 x:=fun i=>⟨(|L.value i|/|L.value j|)^N,
   pow_nonneg (div_nonneg (abs_nonneg _) rp.le) _,
   pow_le_one₀ (div_nonneg (abs_nonneg _) rp.le) ((div_le_one rp).2 (peak i)) _⟩
 edge:=j
 top:=by simp [rp.ne']

theorem microscopic_profile (L:CylinderLevels a b c m t g)(j:Fin L.dim)
 (peak:∀i,|L.value i| ≤ |L.value j|)(rp:0<|L.value j|)(N q:ℕ):
 profile (thermalPacket L j peak rp N) q =
 excited L |L.value j| (N*(q+1)) / excited L |L.value j| N:=by
 rw [grid_profile]
 simp only [thermalPacket,total,excited,←pow_mul]

/-- Ratio of two actual signed box partitions, with the known spectral
edge and positive local raw-normalization factors removed. -/
theorem signed_raw_ratio (L:CylinderLevels a b c m t g)(j:Fin L.dim)
 (peak:∀i,|L.value i| ≤ |L.value j|)(rp:0<|L.value j|)(h:ℝ≥0)
 (hp:0<h)(hm:1 ≤ m)(tp:0<t)(n n' q:ℕ)(clock:period n'=period n*(q+1)):
 let R:=|L.value j|
 let K:=siteFactor h (t^3/4) (3*m+1)
 let raw:=fun z=> rawBox (generators a b c z) (3*m+1) (t^3/4) g h
 raw n' = raw n * (K^(sliceCells a b c)*R)^(period n*q) *
   profile (thermalPacket L j peak rp (period n)) q:=by
 intro R K raw
 have nf:0<excited L R (period n):=zero_lt_one.trans_le (thermal_edges L j peak rp _).1
 have V (d:ℕ):vbox a b c d=sliceCells a b c*period d:=rfl
 have add:period n'=period n+period n*q:=by rw [clock,Nat.mul_succ];omega
 have form(z:ℕ):raw z=(K^(sliceCells a b c)*R)^(period z)*excited L R (period z):=by
   dsimp only [raw,K,R]
   rw [raw_normalized_box a b c z hm tp,scaled_moment L rp,V,pow_mul,mul_pow]
   ring
 rw [form n',form n,microscopic_profile,←clock,add,pow_add]
 field_simp [nf.ne'];ring

/-- No assumptions on rank, independent faces or duration of the
spatial slice. Each microscopic time step may be even, or an integer
step of the absolute interpolation; the raw ratio bridge uses even
times. On physical windows p >= epsilon / spacing, k fixed extra
steps therefore cost at most O(spacing), uniformly in the cutoff. -/
theorem true_grid_rounding (L:CylinderLevels a b c m t g)(j:Fin L.dim)
 (peak:∀i,|L.value i| ≤ |L.value j|)(rp:0<|L.value j|)(N p k:ℕ):
 let E:=excited L |L.value j|
 0 ≤ E (N+p)-E (N+(p+k)) ∧
 ((p:ℝ)+1)*(E (N+p)-E (N+(p+k))) ≤ (k:ℝ)*E N:=by
 let x:=fun i=>|L.value i|/|L.value j|
 have lo(i):0 ≤ x i:=div_nonneg (abs_nonneg _) rp.le
 have hi(i):x i ≤ 1:=(div_le_one rp).mpr (peak i)
 have B(i):=PhysicalClock.scalar_grid (lo i) (hi i) p k
 have E(s:ℕ):excited L |L.value j| (N+s)=∑i,(x i)^N*(x i)^s:=by simp [excited,x,pow_add]
 change 0 ≤ _ ∧ _
 rw [E,E,←sum_sub_distrib]
 constructor
 · exact sum_nonneg (fun i _=>by rw [←mul_sub];exact mul_nonneg (pow_nonneg (lo i) _) (B i).1)
 · rw [mul_sum]
   change _ ≤ (k:ℝ)*∑i,(x i)^N
   rw [mul_sum]
   apply sum_le_sum;intro i _
   have h:=mul_le_mul_of_nonneg_left (B i).2 (pow_nonneg (lo i) N)
   nlinarith only [h]

#print axioms microscopic_profile
#print axioms signed_raw_ratio
#print axioms true_grid_rounding
end LQG.Continuum.HanBulk
