import LQG.Canonical.CandyPhysicalArea
import LQG.Canonical.CandyModeCutoff

/-! # Attainability at fixed unequal boundary fluxes
The squared Jacobi-parameter cutoff is exact on the spinor phase space, rather
than just a necessary geometric inequality. We prescribe two boundary flux
magnitudes X,Y and choose a unit relative phase to set any allowed zero-crossing
velocity of the bulk area difference. No infinite-dimensional extrapolation.
-/
namespace LQG.Canonical.Candy.Spinor
open ComplexConjugate MvPolynomial
noncomputable section

/-- First spinor (r,0) at both nodes; second spinors have equal norms, prescribed
overlap with the first, and a relative phase at the first node. -/
def seed (r X Y : ℝ) (p : ℂ) : State
 | 0 => r
 | 1 => 0
 | 2 => (↑(X/r) : ℂ)*p
 | 3 => Real.sqrt (r^2-(X/r)^2)
 | 4 => r
 | 5 => 0
 | 6 => ((Y/r : ℝ) : ℂ)
 | 7 => Real.sqrt (r^2-(Y/r)^2)
 | _ => 0

private theorem spare_nonneg (r X : ℝ) (hr : 0 < r) (hX : 0 ≤ X) (hXr : X ≤ r^2) :
    0 ≤ r^2-(X/r)^2 := by
  have h₁ : X/r ≤ r := (div_le_iff₀ hr).mpr (by nlinarith)
  have h₂ : 0 ≤ X/r := div_nonneg hX hr.le
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ r+X/r by linarith)]

private theorem ns_real (x : ℝ) : Complex.normSq (x : ℂ) = x^2 := by
  simp [Complex.normSq_apply, pow_two]

theorem seed_areas (r X Y : ℝ) (p : ℂ) (hp : Complex.normSq p=1)
    (hr : 0 < r) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hxr : X ≤ r^2) (hyr : Y ≤ r^2) :
    area (seed r X Y p) 0=r^2/2 ∧ area (seed r X Y p) 2=r^2/2 ∧
    area (seed r X Y p) 4=r^2/2 ∧ area (seed r X Y p) 6=r^2/2 := by
  have hxsp := spare_nonneg r X hr hx hxr
  have hysp := spare_nonneg r Y hr hy hyr
  simp only [area, seed, Nat.reduceAdd, Complex.normSq_zero, add_zero, Complex.normSq_mul, hp, ns_real, mul_one, Real.sq_sqrt hxsp, Real.sq_sqrt hysp]
  exact ⟨True.intro, by ring, True.intro, by ring⟩

theorem seed_overlaps (r X Y : ℝ) (p : ℂ) (hr : r ≠ 0) :
    overlap (seed r X Y p) 0=(X:ℂ)*p ∧ overlap (seed r X Y p) 4=(Y:ℂ) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  constructor
  · simp [overlap, seed, ← mul_assoc]; left; field_simp
  · simp [overlap, seed]; field_simp

theorem seed_geometry (r X Y : ℝ) (p : ℂ) (hp : Complex.normSq p=1)
    (hr : 0 < r) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hxr : X ≤ r^2) (hyr : Y ≤ r^2) :
    matched (seed r X Y p) ∧ diffArea (seed r X Y p)=0 ∧
    boundSq (seed r X Y p) 0=X^2 ∧ boundSq (seed r X Y p) 4=Y^2 := by
  obtain ⟨a,b,c,d⟩ := seed_areas r X Y p hp hr hx hy hxr hyr
  obtain ⟨ox,oy⟩ := seed_overlaps r X Y p hr.ne'
  have qx := overlap_boundary (seed r X Y p) 0
  have qy := overlap_boundary (seed r X Y p) 4
  simp only [Nat.reduceAdd, a,b,c,d,ox,oy,Complex.normSq_mul,ns_real,hp,
    mul_one, sub_self, zero_pow (by decide : 2≠0), sub_zero] at qx qy
  exact ⟨⟨c.trans a.symm, d.trans b.symm⟩, by simp [diffArea,a,b], qx.symm, qy.symm⟩

/-- This first derivative is computed by the microscopic phase-space Hamiltonian,
not by prescribing a free speed coordinate in a reduced model. -/
def speed (u : State) : ℝ := ((physEval u (bracket diff2 (H 1 0)))/2).re

theorem speed_overlap (u : State) :
    speed u = 2*(overlap u 0 * overlap u 4).im := by
  have he (n : ℕ) : physEval u (localE n) = overlap u n := by simp [localE,overlap]
  have hb (n : ℕ) : physEval u (localEb n) = conj (overlap u n) := by simp [localEb,overlap]
  simp only [speed, bracket, diff_rate, E, Eb, map_add, map_mul, eval_coeff, he, hb, map_one, mul_one]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.div_re, Complex.normSq_apply]; ring

theorem seed_speed (r X Y : ℝ) (p : ℂ) (hr : r ≠ 0) :
    speed (seed r X Y p)=2*X*Y*p.im := by
  obtain ⟨ox,oy⟩ := seed_overlaps r X Y p hr
  rw [speed_overlap, ox, oy]
  simp [Complex.mul_im]; ring

def phaseAt (t : ℝ) : ℂ := ⟨Real.sqrt (1-t^2), t⟩

theorem phase_unit (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Complex.normSq (phaseAt t)=1 := by
  have hq : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤1+t by linarith)]
  change (Real.sqrt _)*(Real.sqrt _)+t*t=1
  nlinarith [Real.sq_sqrt hq]

def jacobiSpeed (k X Y : ℝ) : ℝ := 2*(X^2+Y^2)*Real.sqrt k/(1+k)

/-- For unit E-channel coupling, exact realization of every permitted Jacobi
zero-crossing speed, including its upper endpoint, on norm-matched spinors. -/
theorem realizes_every_allowed_mode (k X Y : ℝ) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (hx : 0 < X) (hy : 0 < Y) (hcut : k ≤ (min X Y/max X Y)^2) :
    ∃ u : State, matched u ∧ diffArea u=0 ∧ boundSq u 0=X^2 ∧ boundSq u 4=Y^2 ∧
      speed u=jacobiSpeed k X Y := by
  have hs := (LQG.Canonical.Candy.exact_speed_cutoff k X Y hk hk1 hx hy).mpr hcut
  have hd : 0 < X^2+Y^2 := by positivity
  have hk' : 0 < 1+k := by linarith
  rw [LQG.Canonical.Candy.allowedSpeed, div_le_div_iff₀ hk' hd] at hs
  let t := (X^2+Y^2)*Real.sqrt k / ((1+k)*X*Y)
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have hden : 0 < (1+k)*X*Y := by positivity
  have ht₁ : t ≤ 1 := (div_le_one hden).mpr (by nlinarith)
  let r := 1+X+Y
  have hr : 0 < r := by dsimp [r]; linarith
  have hr₁ : 1 ≤ r := by dsimp [r]; linarith
  have hrr : r ≤ r^2 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
  have hxr : X ≤ r^2 := (show X ≤ r by dsimp [r]; linarith).trans hrr
  have hyr : Y ≤ r^2 := (show Y ≤ r by dsimp [r]; linarith).trans hrr
  obtain ⟨hm,ha,hb,hc⟩ := seed_geometry r X Y (phaseAt t) (phase_unit t ht₀ ht₁)
    hr hx.le hy.le hxr hyr
  refine ⟨seed r X Y (phaseAt t), hm, ha, hb, hc, ?_⟩
  rw [seed_speed r X Y _ hr.ne']
  change 2*X*Y*t = _
  unfold t jacobiSpeed
  field_simp

#print axioms seed_geometry
#print axioms realizes_every_allowed_mode
end
end LQG.Canonical.Candy.Spinor
