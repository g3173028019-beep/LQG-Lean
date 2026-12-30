import Std.Tactic

/-! Exact kernels for the original zero-energy rigging. The inverse
critical cutoff is the spectral law of |A|^{-1/2}; an atom at either
cut endpoint is treated with the same convention as the sharp window.
All identities hold at individual spectral values and hence sum over
arbitrary finite spectral measures, not just a list of selected tests. -/
namespace LQG.Phenomenology.ExponentialCriticalSpectralWeight
open Lean.Grind

def central (r e : Rat) : Rat := if e≤r then 1 else 0

def critical (r R e : Rat) : Rat :=
  if r<e ∧ e≤R then e⁻¹ else 0

/-- Primal integral of s^{-2} 1_{|E|≤s} for r≤s≤R,
with e standing for the actual spectral radius |E|. -/
def integrated (r R e : Rat) : Rat :=
  if e≤r then r⁻¹-R⁻¹ else if e≤R then e⁻¹-R⁻¹ else 0

theorem pointwise_stieltjes (r R e : Rat) (ord : r≤R) :
    critical r R e=R⁻¹*central R e-r⁻¹*central r e+integrated r R e := by
  by_cases hr : e≤r
  · have hh : e≤R := by grind
    have hn : ¬r<e := by grind
    simp [critical,central,integrated,hh,hr,hn] <;> grind
  · have h' : r<e := by grind
    by_cases hR : e≤R
    · simp [critical,central,integrated,hr,h',hR] <;> grind
    · simp [critical,central,integrated,hr,h',hR] <;> grind

structure SpectralCell where
  radius : Rat
  weight : Rat

def measure (cells : List SpectralCell) (f : Rat → Rat) : Rat :=
  (cells.map (fun a=>a.weight*f a.radius)).sum

theorem inverse_half_window (cells : List SpectralCell) (r R : Rat) (ord : r≤R) :
    measure cells (critical r R)=
    R⁻¹*measure cells (central R)-r⁻¹*measure cells (central r)+measure cells (integrated r R) := by
  induction cells with
  | nil => simp [measure] <;> grind
  | cons a cells ih =>
    have h := pointwise_stieltjes r R a.radius ord
    simp only [measure,List.map_cons,List.sum_cons] at ih ⊢
    rw [h]; grind

/-- On any finite window the mismatch between the critical inverse
norm and the integrated sharp response consists of *only two endpoint
terms*. Uniform linear sharp-window bounds restrict this to O(1),
so the error after logarithmic normalization tends to zero. -/
theorem endpoints_only (cells : List SpectralCell) (r R B : Rat) (ord : r≤R)
    (lr : 0≤r⁻¹*measure cells (central r)) (hr : r⁻¹*measure cells (central r)≤B)
    (lR : 0≤R⁻¹*measure cells (central R)) (hR : R⁻¹*measure cells (central R)≤B) :
    -B≤measure cells (critical r R)-measure cells (integrated r R) ∧
    measure cells (critical r R)-measure cells (integrated r R)≤B := by
  have h := inverse_half_window cells r R ord
  grind

def denom (t x : Rat) : Rat := t*t+x*x
def poisson (t x : Rat) : Rat := t*(denom t x)⁻¹

private theorem denom_pos (t x : Rat) (ht : 0<t) : 0<denom t x := by
  have h := Rat.mul_pos ht ht
  have g := OrderedRing.sq_nonneg (a:=x)
  unfold denom; grind

/-- Integrating the exact Poisson derivative over a shell avoids
substituting a power-law approximation to the actual spectral kernel. -/
theorem actual_poisson_shell (t x y : Rat) (ht : 0<t) :
    poisson t x-poisson t y=
      t*(y-x)*(y+x)*(denom t x)⁻¹*(denom t y)⁻¹ := by
  have dx := Rat.mul_inv_cancel (denom t x) (by have := denom_pos t x ht; grind)
  have dy := Rat.mul_inv_cancel (denom t y) (by have := denom_pos t y ht; grind)
  have d : (y-x)*(y+x)=denom t y-denom t x := by unfold denom; grind
  have re : t*(y-x)*(y+x)=t*((y-x)*(y+x)) := by grind
  rw [re,d]; unfold poisson
  calc
    t*(denom t x)⁻¹-t*(denom t y)⁻¹ =
       t*(denom t x)⁻¹*((denom t y)*(denom t y)⁻¹)
       -t*(denom t y)⁻¹*((denom t x)*(denom t x)⁻¹) := by rw [dx,dy]; grind
    _ = _ := by grind

theorem shell_positive (t x y : Rat) (ht : 0<t) (hx : 0≤x) (hy : x≤y) :
    0≤poisson t x-poisson t y := by
  rw [actual_poisson_shell _ _ _ ht]
  have p1 := Rat.mul_nonneg (show 0≤t by grind) (show 0≤y-x by grind)
  have p2 := Rat.mul_nonneg p1 (show 0≤y+x by grind)
  have a := Rat.inv_pos.mpr (denom_pos t x ht)
  have b := Rat.inv_pos.mpr (denom_pos t y ht)
  exact Rat.mul_nonneg (Rat.mul_nonneg p2 (show 0≤(denom t x)⁻¹ by grind)) (by grind)

end LQG.Phenomenology.ExponentialCriticalSpectralWeight
