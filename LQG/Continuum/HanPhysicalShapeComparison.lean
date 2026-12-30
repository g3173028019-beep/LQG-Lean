import LQG.Continuum.HanOriginalPressureRemainder
import LQG.Continuum.HanFiniteExceptionalFugacities
/-! In a fixed physical window a single smaller *isotropic* box controls
the actual signed renormalized partitions of every rectangular shape.
The exponent is the ratio of lattice four-volumes, not a number of
degrees of freedom growing like the area of a cut. This does not assume
that the reference-box partition itself has a finite continuum limit. -/
noncomputable section
open Filter Real Finset
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect

def renBox (a b c d m:ℕ)(t g:ℝ)(h:ℝ≥0):ℝ:=
 compensated (physicalPressure m t g h) (vbox a b c d)
   (rawBox (generators a b c d) (3*m+1) (t^3/4) g h)

theorem log_ren_density {a b c d m:ℕ}{t g:ℝ}{h:ℝ≥0}
 (hm:1 ≤ m)(tp:0<t)(hp:0<h)(pos:0<rectangle a b c d m t g):
 log (renBox a b c d m t g h)/(vbox a b c d:ℝ)=logDensity a b c d m t g-evenPressure m t g:=by
  let V:=vbox a b c d
  have vp:0<(V:ℝ):=by exact_mod_cast box_cells_pos a b c d
  have lp:0<t^3/4:=by positivity
  have kp:0<siteFactor h (t^3/4) (3*m+1):=
    mul_pos (pow_pos (show 0<(h:ℝ) from hp) _) (pow_pos (HanFace.positive_partition lp (by omega:3 ≤ 3*m+1)) _)
  rw [renBox,raw_normalized_box a b c d hm tp g h,compensated,physicalPressure,logDensity]
  rw [log_mul (exp_pos _).ne' (mul_pos (pow_pos kp _) pos).ne',log_exp,
      log_mul (pow_pos kp _).ne' pos.ne',log_pow]
  change _/(V:ℝ)=_/(V:ℝ)-_
  field_simp [vp.ne'];ring

/-- Monotonicity is for the compensated *log density*, not for the
partition itself. Both signed weights and the true pressure are retained. -/
theorem ren_nested {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀a b c d A B C D:ℕ,a ≤ A→b ≤ B→c ≤ C→d ≤ D→
 0 ≤ log (renBox A B C D m t g h) ∧
 log (renBox A B C D m t g h) ≤
 ((vbox A B C D:ℝ)/(vbox a b c d:ℝ))*log (renBox a b c d m t g h):=by
  filter_upwards [uniform_even_signed_bulk ht nt g (ε:=1) one_pos,
    compensated_even_floor ht nt g hp,eventually_ge_atTop (1:ℕ)] with m S F hm
  intro a b c d A B C D ha hb hc hd
  have tp:0<t:=(lt_of_lt_of_le (by norm_num [lowerT]:0<lowerT) ht.1)
  let z:=fun A B C D=>renBox A B C D m t g h
  have den(i j k l:ℕ):log (z i j k l)/(vbox i j k l:ℝ)=logDensity i j k l m t g-evenPressure m t g:=
    log_ren_density hm tp hp (S ..).1
  have larger:log (z A B C D)/(vbox A B C D:ℝ) ≤ log (z a b c d)/(vbox a b c d:ℝ):=by
    rw [den,den];exact sub_le_sub_right (density_order ht g hm (fun a b c d=>(S ..).1) ha hb hc hd) _
  have vp:0<(vbox A B C D:ℝ):=by exact_mod_cast box_cells_pos A B C D
  refine ⟨Real.log_nonneg (F ..),?_⟩
  exact ((div_le_iff₀ vp).mp larger).trans_eq (by dsimp [z];ring)

/-- Sharp reference-cube estimate. Equal reference and target gives equality. -/
theorem isotropic_controls_shapes {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k a b c d:ℕ,k ≤ a→k ≤ b→k ≤ c→k ≤ d→
 ∀K M:ℝ,(vbox a b c d:ℝ)/(vbox k k k k:ℝ) ≤ K→
 log (renBox k k k k m t g h) ≤ M→
 1 ≤ renBox a b c d m t g h ∧ renBox a b c d m t g h ≤ exp (K*M):=by
  filter_upwards [ren_nested ht nt g hp,compensated_even_floor ht nt g hp] with m S F
  intro k a b c d A B C D K M ratio bnd
  have p:0 ≤ log (renBox k k k k m t g h):=Real.log_nonneg (F ..)
  have kp:0 ≤ K:=le_trans (by positivity) ratio
  have sumle:log (renBox a b c d m t g h) ≤ K*M:=
    (S k k k k a b c d A B C D).2.trans (mul_le_mul ratio bnd p kp)
  exact ⟨F ..,(Real.log_le_iff_le_exp (zero_lt_one.trans_le (F ..))).mp sumle⟩

/-- If the reference-cube free-energy remainder vanishes, it cannot
leave a nontrivial shape factor in any larger bounded-aspect rectangle. -/
theorem trivial_cube_forces_shapes {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h)
 (k a b c d:ℕ→ℕ)(nested:∀ᶠm in atTop,k m ≤ a m ∧ k m ≤ b m ∧ k m ≤ c m ∧ k m ≤ d m)
 (K:ℝ)(volume_bound:∀ᶠm in atTop,(vbox (a m) (b m) (c m) (d m):ℝ)/(vbox (k m) (k m) (k m) (k m):ℝ) ≤ K)
 (one:Tendsto (fun m=>renBox (k m) (k m) (k m) (k m) m t g h) atTop (𝓝 1)):
 Tendsto (fun m=>renBox (a m) (b m) (c m) (d m) m t g h) atTop (𝓝 1):=by
  have l: Tendsto (fun m=>log (renBox (k m) (k m) (k m) (k m) m t g h)) atTop (𝓝 0):=by
    simpa only [log_one] using (continuousAt_log one_ne_zero).tendsto.comp one
  have expT:=Real.continuous_exp.continuousAt.tendsto.comp (l.const_mul K)
  simp only [mul_zero,exp_zero] at expT
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds expT
  · filter_upwards [compensated_even_floor ht nt g hp] with m f
    exact f ..
  · filter_upwards [nested,volume_bound,isotropic_controls_shapes ht nt g hp] with m u v H
    exact (H (k m) (a m) (b m) (c m) (d m) u.1 u.2.1 u.2.2.1 u.2.2.2 K _ v le_rfl).2

#print axioms isotropic_controls_shapes
#print axioms trivial_cube_forces_shapes
end LQG.Continuum.HanBulk
