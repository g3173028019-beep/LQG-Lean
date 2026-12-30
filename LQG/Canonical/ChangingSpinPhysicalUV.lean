import LQG.Canonical.ChangingSpinResolventUV
import LQG.Canonical.ChangingSpinShellGrowth
/-! A parameter-uniform seven-vertex example for the actual LQG squared
hoppings, valid for every real diagonal and for every larger cutoff. This
is an error bound used *before* solving the graph, not a fit to any
sampled sequence of numerical Green values. -/
namespace LQG.Canonical.ConeHP
open Lean.Grind Std
/-- The standard embedding of rational squared weights into the physical
scalar field. Only exact arithmetic and positivity are needed. -/
structure RatLift (R:Type) [Field R] [LE R] where
  f:Rat→R
  one:f 1=1
  plus:∀x y,f (x+y)=f x+f y
  times:∀x y,f (x*y)=f x*f y
  nn:∀x,0≤x→0≤f x

variable {R K:Type} [Field R] [CommRing K] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

abbrev physicalRates (J:RatLift R) (s:Nat) (b:Bool):R:=J.f (ShellRates.rate s b)
theorem physical_shell (J:RatLift R) (m s:Nat) :
    firstShell ShellRates.next (physicalRates J) m s=J.f (ShellRates.shell ShellRates.rate m s) := by
  induction m generalizing s with
  | zero=>exact J.one.symm
  | succ m ih=>simp only [firstShell,ShellRates.shell,J.plus,J.times,ih,physicalRates]

theorem physical_majorant (J:RatLift R) (L:Lift R K) (B:Magnitude K R) (shift:Nat→R) (r:R)
    (hr:0<r) (coord:∀p,B.norm (value L p)^2=size p)
    (wr:∀s b,B.norm (L.f (physicalRates J s b))=physicalRates J s b)
    (m n:Nat) (hn:m<n) :
    let A:=scalar L ShellRates.next shift (physicalRates J) r
    B.norm (A m 1-A n 1) ≤ J.f (ShellRates.shell ShellRates.rate (m+1) 1)*(r⁻¹)^(2*m+3) := by
  have hw(s:Nat)(b:Bool):0≤physicalRates J s b:=J.nn _ (Rat.le_of_lt (ShellRates.all_positive s b))
  have e:=cutoff_majorant L B ShellRates.next shift (physicalRates J) r hr hw coord wr m n hn 1
  rw [physical_shell] at e;exact e

theorem seven_kets (J:RatLift R) (L:Lift R K) (B:Magnitude K R) (shift:Nat→R) (r:R)
    (hr:0<r) (coord:∀p,B.norm (value L p)^2=size p)
    (wr:∀s b,B.norm (L.f (physicalRates J s b))=physicalRates J s b)
    (n:Nat) (hn:2<n) :
    let A:=scalar L ShellRates.next shift (physicalRates J) r
    B.norm (A 2 1-A n 1) ≤ J.f ((323:Rat)/576)*(r⁻¹)^7 := by
  have e:=physical_majorant J L B shift r hr coord wr 2 n hn
  change B.norm (_-_)≤J.f (ShellRates.shell ShellRates.rate 3 1)*(r⁻¹)^7 at e
  rw [ShellRates.first_three.2.2] at e;exact e
#print axioms physical_shell
#print axioms seven_kets
end LQG.Canonical.ConeHP
