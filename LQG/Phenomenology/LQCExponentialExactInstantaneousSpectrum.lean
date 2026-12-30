import Std.Tactic

/-! Literal half-volume conjugacy and frozen elliptic spectrum.
The sine coefficients are f_n=u_n/n, with the absent n=0 site kept
at zero. Full scalar-time evolution uses a moving coordinate; the
drift terms are not part of the frozen spectral decomposition. -/
namespace LQG.Phenomenology.ExponentialExactInstantaneousSpectrum
open Lean.Grind

def lift (f : Nat → Rat) (n : Nat) : Rat := (n:Rat)*f n
def sine (u : Nat → Rat) (n : Nat) : Rat := (n:Rat)⁻¹*u n

/-- Source Θ plus the positive true exponential wall δ n². -/
def originalRow (g δ : Rat) (u : Nat → Rat) (n : Nat) : Rat :=
  g*(n:Rat)*(((n:Rat)+1/2)*(u n-u (n+1))+((n:Rat)-1/2)*(u n-u (n-1)))+
  δ*(n:Rat)^2*u n

/-- Fourier sine row of -A∂²-(A'/2)∂,
A=δ+2g-2g cos(b). The lower/upper derivative half shifts
belong to distinct incoming Fourier modes, not the test site. -/
def angleRow (g δ : Rat) (f : Nat → Rat) (n : Nat) : Rat :=
  (δ+2*g)*(n:Rat)^2*f n-
  g*(((n:Rat)-1)^2+((n:Rat)-1)/2)*f (n-1)-
  g*(((n:Rat)+1)^2-((n:Rat)+1)/2)*f (n+1)

theorem lift_zero (f : Nat→Rat) : lift f 0=0 := by simp [lift]

theorem undo_sine (u : Nat→Rat) (n : Nat) (hn : 0<n) : lift (sine u) n=u n := by
  have inv := Rat.mul_inv_cancel (n:Rat) (by have := Rat.natCast_pos.mpr hn; grind)
  unfold lift sine; grind

theorem undo_lift (f : Nat→Rat) (n : Nat) (hn : 0<n) : sine (lift f) n=f n := by
  have inv := Rat.mul_inv_cancel (n:Rat) (by have := Rat.natCast_pos.mpr hn; grind)
  unfold lift sine; grind

/-- Intertwining at each single physical lattice row on arbitrary
finite or infinite arrays, including the n=1 row. -/
theorem exact_all_rows (g δ : Rat) (f : Nat→Rat) (n : Nat) (hn : 0<n) :
    originalRow g δ (lift f) n=lift (angleRow g δ f) n := by
  have minus : (↑(n-1):Rat)=(n:Rat)-1 := by
    have id : n-1+1=n := by omega
    have cast := congrArg (fun k:Nat=>(k:Rat)) id
    change (↑((n-1)+1):Rat)=(n:Rat) at cast
    rw [Rat.natCast_add] at cast; grind
  have plus : (↑(n+1):Rat)=(n:Rat)+1 := by rw [Rat.natCast_add]; rfl
  unfold originalRow angleRow lift; rw [minus,plus]; grind

theorem first_physical_row (g δ : Rat) (u : Nat→Rat) (h0 : u 0=0) :
    originalRow g δ u 1=(δ+2*g)*u 1-(3/2)*g*u 2 := by
  unfold originalRow; simp only [Nat.reduceSub,Nat.reduceAdd,h0]; grind

/-- Pointwise spectral pullback. y'=s, y''=sp; both relations are
the exact derivatives of y'=A^(-1/2). The term multiplying φ' then
vanishes exactly, leaving the constant-coefficient second derivative. -/
theorem flatten (A Ap s sp fp fpp : Rat) (unit : A*s^2=1) (cancel : 2*A*sp+Ap*s=0) :
    -A*(s^2*fpp+sp*fp)-(Ap/2)*(s*fp)= -fpp := by grind

/-- Differentiating λ L²=κ² with L'=-J/2 gives the physical
Hellmann-Feynman volume-square weight λ' L=λ J. -/
theorem volume_squared_readout (ev evp L Lp J : Rat) (hL : 0<L)
    (der : evp*L^2+2*ev*L*Lp=0) (opt : 2*Lp= -J) : evp*L=ev*J := by
  have id : (evp*L-ev*J)*L=0 := by grind
  have inv := Rat.mul_inv_cancel L (by grind)
  have a := congrArg (fun x:Rat=>x*L⁻¹) id
  change (evp*L-ev*J)*L*L⁻¹=0*L⁻¹ at a
  grind

/-- Differentiating at fixed b in the normalized instantaneous angle
does *not* commute with taking the fixed-angle derivative. -/
theorem original_clock_residual (v vt vθ k htt htθ hθ hθθ : Rat) :
    htt+v*htθ+(vt+v*vθ)*hθ+v*(htθ+v*hθθ)-k^2*hθθ=
    htt+2*v*htθ+(vt+v*vθ)*hθ+(v^2-k^2)*hθθ := by grind

end LQG.Phenomenology.ExponentialExactInstantaneousSpectrum
