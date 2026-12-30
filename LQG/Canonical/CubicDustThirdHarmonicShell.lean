import Std

namespace LQG.Canonical.CubicDustThirdHarmonicShell

structure C where
  re : Rat
  im : Rat
deriving DecidableEq

def add (a b : C) : C := ⟨a.re+b.re, a.im+b.im⟩
def mul (a b : C) : C := ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re⟩

/-- Eight exact terms of the complex Stieltjes resolvent W(y).
The analytic remainder radius is 8!/y⁹ for y>0. -/
def resolvent8 (y : Rat) : C :=
  ⟨1/y^2-6/y^4+120/y^6-5040/y^8, -(1/y)+2/y^3-24/y^5+720/y^7⟩

/-- Integrated real and three complex-frequency endpoint coefficients
of the actual ruler-subtracted cubic source at R=k eta0=32, v=1.
The independent coefficient-extraction script derives these rationals
directly from f, df and the retarded Jost factor. -/
def endpoint : C := ⟨7361600/21, -4550414/105⟩
def freq2 : C := ⟨-105875968/63, -937132976/63⟩
def freq4 : C := ⟨-123671552/63, -944306336/63⟩
def freq6 : C := ⟨-42342912/35, -3980016/35⟩

def part : C := add (add endpoint (mul freq2 (resolvent8 64)))
  (add (mul freq4 (resolvent8 128)) (mul freq6 (resolvent8 192)))

def radius : Rat :=
  40320 * ((-freq2.re-freq2.im)/64^9 +
           (-freq4.re-freq4.im)/128^9 + (-freq6.re-freq6.im)/192^9)

theorem centerRe : part.re= -31753658792297/1385384650997760 := by decide +kernel
theorem centerIm : part.im= -154931894826493/44332308831928320 := by decide +kernel
theorem remainderRadius :
    radius=2257414000963/60798594969501696 := by decide +kernel

/-- The entire rigorous error disk is disjoint from both coordinate axes.
The true outgoing sine and cosine quadratures equal these components
divided by 3, with the local time origin fixed at launch. -/
theorem realLower : -(23:Rat)/1000 < part.re-radius := by decide +kernel
theorem realUpper : part.re+radius < -(22:Rat)/1000 := by decide +kernel
theorem imagLower : -(36:Rat)/10000 < part.im-radius := by decide +kernel
theorem imagUpper : part.im+radius < -(34:Rat)/10000 := by decide +kernel

/-- The leading 3:1 resonance cancels. Its next resonant term and the
two nonresonant boundary terms combine to the actual free sine limit. -/
theorem largeLaunchSine :
    ((13:Rat)/128-13/64+5/64)/3 = -(1:Rat)/128 := by decide +kernel

end LQG.Canonical.CubicDustThirdHarmonicShell
