import LQG.Canonical.ChangingSpinNormalizedLoss
/-! The certified negative test vector is NOT a negative-energy
eigenvector. The edge immediately before its support has fixed
nonzero residual for every trial energy; its square is exactly 36/7.
Consequently even its normalized spectral variance is ≥1/500. -/
namespace LQG.Canonical.RiccatiTrial
open Lean.Grind Std ConeHP ConePencil SpinForm AllWordGreen
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def junction:V 29:=.child true (.child true (.child true (.child true .root)))
def residual{J:RatLift R}(Q:Roots J)(g e:R)(p:V 29):R:=
  -pencil nextT (fun t=> -(g*onSite Q t)) (signed Q) 29 0 (bareBlock Q) p-e*bareBlock Q p
theorem leak {J:RatLift R}(Q:Roots J)(g e:R):residual Q g e junction=signed Q 5 true:=by
  change -pencil nextT (fun t=> -(g*onSite Q t)) (signed Q) 29 0 (place 5 (test Q U 24 6)) junction-
    e*place 5 (test Q U 24 6) junction=_
  simp only [junction,place,put_pencil,put,ite_true,spike,test]
  change -(_-signed Q 5 true*1)-e*0=_
  grind
private theorem mass_nonneg(n t:Nat)(f:V n→R):0≤mass nextT n t f:=by
  induction n generalizing t with
  | zero=>simp only [mass,weighted,Semiring.one_mul];exact OrderedRing.sq_nonneg
  | succ n ih=>
    have a:=ih (nextT t true) (fun q=>f (.child true q));have b:=ih (nextT t false) (fun q=>f (.child false q))
    have r:0≤(f .root)^2:=OrderedRing.sq_nonneg
    change 0≤1*(f .root)^2+mass nextT n (nextT t true) (fun q=>f (.child true q))+mass nextT n (nextT t false) (fun q=>f (.child false q));grind
private theorem mass_at(n t:Nat)(f:V n→R)(p:V n):(f p)^2≤mass nextT n t f:=by
  induction p generalizing t with
  | @root n=>cases n with
    | zero=>dsimp only [mass,weighted];grind
    | succ n=>
      have a:=mass_nonneg n (nextT t true) (fun q=>f (.child true q));have b:=mass_nonneg n (nextT t false) (fun q=>f (.child false q))
      dsimp only [mass,weighted] at *;grind
  | @child n b p ih=>
    have l:=ih (nextT t b) (fun q=>f (.child b q))
    have u:=mass_nonneg n (nextT t true) (fun q=>f (.child true q));have d:=mass_nonneg n (nextT t false) (fun q=>f (.child false q))
    have z:0≤(f .root)^2:=OrderedRing.sq_nonneg
    cases b <;>dsimp only [mass,weighted] at * <;>grind
theorem residual_charge {J:RatLift R}(Q:Roots J)(g e:R):
    J.f (36/7)≤mass nextT 29 0 (residual Q g e):=by
  have b:=mass_at 29 0 (residual Q g e) junction
  rw [leak] at b
  have s:=Q.square (ShellRates.rate 6 true) (Rat.le_of_lt (ShellRates.all_positive _ _))
  rw [show ShellRates.rate 6 true=36/7 by decide +kernel] at s
  change (-Q.magnitude (ShellRates.rate 6 true))^2≤_ at b
  rw [show ShellRates.rate 6 true=36/7 by decide +kernel] at b;grind

theorem variance_lower {J:RatLift R}(Q:Roots J)(g e:R):
    mass nextT 29 0 (bareBlock Q)≤500*mass nextT 29 0 (residual Q g e):=by
  have h:=mass_certificate Q 24 6 (by decide)
  have r:=residual_charge Q g e
  have eq:=J_mono J _ _ (show Bmass 24 6≤500*(36/7) by decide +kernel)
  rw [J.times] at eq
  have num:J.f (500:Rat)=(500:R):=by simpa only [Rat.natCast_ofNat,←Semiring.ofNat_eq_natCast] using J_nat J 500
  rw [num] at eq
  dsimp only [bareBlock,mass] at ⊢
  rw [place_weight nextT (fun _=>1) 24 5 0]
  change mass nextT 24 6 (test Q U 24 6)≤500*mass nextT 29 0 (residual Q g _)
  grind
#print axioms residual_charge
#print axioms variance_lower
end LQG.Canonical.RiccatiTrial
