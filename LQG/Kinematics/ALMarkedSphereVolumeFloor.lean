import LQG.Kinematics.ALMarkedSphereSpinGap
/-! Summed positive incidence spins constrain the first moment
at which a local nonzero three-grasp can occur. For a true
positive spin s it suffices to use total excess at least 1,
i.e. ≥2 in doubled units, once three germs are present. -/
namespace LQG.Kinematics.MarkedSphere
open Lean.Grind
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
theorem charged_volume_min (S:SpinSpectrum R)(n a b c:Nat)(xs:List Nat)
 (excess:n+2≤a+1+(b+1+(c+1+doubled xs))):
 S.f 1+S.f 1+S.f n≤reading S ((a+1)::(b+1)::(c+1)::xs):=by
 let k:=b+c+doubled xs
 have h:=second S (b+1+(c+1+doubled xs)) b c xs (by omega)
 have e:b+1+(c+1+doubled xs)-1=k+1:=by dsimp [k];omega
 rw [e] at h
 have t:=concentrate S a k
 have m:=monotone S (show n≤a+k+1 by dsimp [k];omega)
 dsimp only [reading] at h ⊢;grind
theorem all_nonnegative (S:SpinSpectrum R)(xs:List Nat):0≤reading S xs:=by
 induction xs with
 | nil=>dsimp [reading];grind
 | cons x xs ih=>have h:=S.good x;dsimp [reading];grind
theorem neutral_volume_min (S:SpinSpectrum R)(a b c d:Nat)(xs:List Nat):
 4*S.f 1≤reading S ((a+1)::(b+1)::(c+1)::(d+1)::xs):=by
 have aa:=monotone S (show 1≤a+1 by omega)
 have bb:=monotone S (show 1≤b+1 by omega)
 have cc:=monotone S (show 1≤c+1 by omega)
 have dd:=monotone S (show 1≤d+1 by omega)
 have tl:=all_nonnegative S xs;dsimp [reading];grind
#print axioms charged_volume_min
#print axioms neutral_volume_min
end LQG.Kinematics.MarkedSphere
