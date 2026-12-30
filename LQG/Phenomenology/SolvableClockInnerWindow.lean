import LQG.Phenomenology.SolvableClockFrontChange
import LQG.Phenomenology.SolvableClockOneSidedGenerator

/-! # Inside every fixed time window the true impulse and its acceleration are tiny
This uniform estimate keeps the cancellation at the singular point in the
one-sided frequency kernel; a bound on the impulse alone would not do.
Acceleration is taken from the actual Jacobi evolution, not a fitted front. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Poisson LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityVolume LQG.Phenomenology.QuantumDensity
open Real Filter Set
open scoped Topology
noncomputable section

def budget(n:ℕ):ℝ:=(n:ℝ)+3

theorem rapid_window {B t:ℝ}(ht:|t|≤B):|rapid t|≤rapid B:=by
  rw [abs_le] at ht ⊢
  have h:rapid (-B)= -rapid B:=by rw [rapid_tanh,rapid_tanh,neg_div,Real.tanh_neg]
  exact ⟨h ▸ rapid_strict.monotone ht.1,rapid_strict.monotone ht.2⟩

theorem impulse_bound {n j:ℕ}{r t:ℝ}(hrt:|rapid t|≤r)(hr:r≤1)(hj:n≤j):
    |responseSite j t|≤4*siteWeight j*r^n:=by
  have hp(m:ℕ)(hm:n≤m):|rapid t^m|≤r^n:=by
    rw [abs_pow];exact (pow_le_pow_left₀ (abs_nonneg _) hrt _).trans (pow_le_pow_of_le_one ((abs_nonneg _).trans hrt) hr hm)
  rw [impulse_all_volumes,profile,abs_mul,abs_of_pos (by positivity [weight_pos j])]
  have hw:=LQG.Phenomenology.DensityWeyl.weight_pos j
  have H:=abs_sub (rapid t^(2*j+1)) (rapid t^(2*j+3))
  have hsub:|rapid t^(2*j+1)-rapid t^(2*j+3)|≤2*r^n:=by linarith [hp (2*j+1) (by omega),hp (2*j+3) (by omega)]
  calc _≤(2*siteWeight j)*(2*r^n):=mul_le_mul_of_nonneg_left hsub (by positivity)
       _=_:=by ring

theorem weight_le (j:ℕ):siteWeight j≤(j:ℝ)+1:=by
  have H:=real_weight_square j;have hn:=Nat.cast_nonneg (α:=ℝ) j
  by_contra! h;nlinarith [sq_nonneg ((j:ℝ)+1),mul_pos (show 0<siteWeight j-(j+1:ℝ) by linarith) (show 0<siteWeight j+(j+1:ℝ) by linarith [LQG.Phenomenology.DensityWeyl.weight_pos j])]

theorem off_window {j n:ℕ}(hj:j≤n+1):off j≤(budget n)^3:=by
  have h:j+1≤n+2:=by omega
  have ha:(j+1:ℕ)≤n+2:=h
  have hij:(j:ℝ)≤(n:ℝ)+1:=by exact_mod_cast hj
  have h1:edge (j+1)≤budget n:=by unfold edge budget;push_cast;linarith
  have h2:siteWeight j≤budget n:=(weight_le _).trans (by unfold budget;linarith)
  have h3:siteWeight (j+1)≤budget n:=(weight_le _).trans (by unfold budget;push_cast;linarith)
  have hw:=LQG.Phenomenology.DensityWeyl.weight_pos j
  have hw':=LQG.Phenomenology.DensityWeyl.weight_pos (j+1)
  have hb:0≤budget n:=by unfold budget;positivity
  unfold off;rw [pow_succ,pow_two];gcongr

theorem bulk_acceleration {n:ℕ}{r t:ℝ}(hrt:|rapid t|≤r)(hr:r≤1):
    |dd (responseSite (n+1)) t|≤16*(budget n)^4*r^n:=by
  have hn:1≤budget n:=by unfold budget;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hr0:0≤r:=(abs_nonneg _).trans hrt
  have hw (j:ℕ)(hl:n≤j)(hu:j≤n+2):|responseSite j t|≤4*budget n*r^n:=by
    apply (impulse_bound hrt hr hl).trans
    have h:(j:ℝ)≤(n:ℝ)+2:=by exact_mod_cast hu
    have hh:siteWeight j≤budget n:=(weight_le _).trans (by unfold budget;linarith)
    gcongr
  have hb:0≤budget n:=by linarith
  have H:=radial_next n t
  have E:dd (responseSite (n+1)) t=off (n+1)*responseSite (n+2) t-diag (n+1)*responseSite (n+1) t+off n*responseSite n t:=by linarith
  have hd:0≤diag (n+1):=by unfold diag;positivity
  have hd':diag (n+1)≤2*(budget n)^3:=by
    unfold diag;push_cast
    have h:(n:ℝ)+2≤budget n:=by unfold budget;linarith
    nlinarith [pow_le_pow_left₀ (show 0≤(n:ℝ)+2 by positivity) h 2,mul_nonneg (sq_nonneg (budget n)) (show 0≤budget n-1 by linarith)]
  rw [E];apply (abs_add_le ..).trans;apply (add_le_add (abs_sub ..) (le_refl _)).trans
  simp only [abs_mul,abs_of_pos (off_pos _),abs_of_nonneg hd]
  calc _≤(budget n)^3*(4*budget n*r^n)+(2*(budget n)^3)*(4*budget n*r^n)+(budget n)^3*(4*budget n*r^n):=by
           gcongr <;> first | exact off_window (by omega) | exact hd' | exact hw _ (by omega) (by omega) | positivity
       _=_:=by ring

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.bulk_acceleration
