import LQG.Kinematics.ALCollarAreaCasimir
/-! Sum the collar comparison over arbitrary actual recoupling
lists at a contact. A germ is one oriented incidence, even when
two ends belong to the same edge. The strictly subadditive
Casimir prevents the estimate from saturating on any side with
two or more positive-spin incidences. -/
namespace LQG.Kinematics.CollarArea
open Lean.Grind
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
structure SpectralLaw (R:Type)[Field R][LE R] where
 f:R→R
 nonneg:∀n,0≤n→0≤f n
 gram:∀n,0≤n→f n*f n=n*(n+2)
def SpectralLaw.mag (S:SpectralLaw R)(a:R)(h:0≤a):Magnitude a:=
 ⟨S.f a,S.nonneg a h,S.gram a h⟩
def added : List R→R | []=>0 | a::xs=>a+added xs
def weights (S:SpectralLaw R):List R→R | []=>0 | a::xs=>S.f a+weights S xs
def sparse :List R→Prop | []=>True | a::xs=>(a=0 ∨ added xs=0) ∧ sparse xs
theorem side (S:SpectralLaw R)(xs:List R)(good:∀a∈xs,0≤a):
 0≤added xs ∧ S.f (added xs)≤weights S xs ∧
 (S.f (added xs)=weights S xs → sparse xs):=by
 induction xs with
 | nil=>
  have v:=S.gram 0 (by grind)
  have z: S.f 0=0:=by
   have p:=S.nonneg 0 (by grind)
   by_cases h:S.f 0=0
   · exact h
   · have k:=OrderedRing.mul_pos (show 0<S.f 0 by grind) (show 0<S.f 0 by grind);grind
  dsimp [added,weights,sparse];grind
 | cons a xs ih=>
  have aa:=good a (by simp)
  obtain ⟨bb,bound,rigid⟩:=ih (fun a ha=>good a (by simp [ha]))
  let B:=added xs
  have total:0≤a+added xs:=by grind
  have sub:=magnitude_subadditive (S.mag a aa) (S.mag (added xs) bb) (S.mag (a+added xs) total) aa bb
  change S.f (a+added xs) ≤ S.f a+S.f (added xs) at sub
  dsimp only [sparse,weights,added]
  refine ⟨total,by grind,?_⟩
  intro eq
  have ex:S.f (added xs)=weights S xs:=by grind
  refine ⟨?_,rigid ex⟩
  by_cases z:a=0
  · exact .inl z
  · right
    apply Classical.byContradiction;intro n
    have q:=magnitude_strict_subadditive (S.mag a aa) (S.mag (added xs) bb)
       (S.mag (a+added xs) total) (show 0<a by grind) (show 0<added xs by grind)
    change S.f (a+added xs)<S.f a+S.f (added xs) at q
    grind
theorem actual_germs (S:SpectralLaw R)(up down:List R)(gu:∀v∈up,0≤v)(gd:∀v∈down,0≤v)
 (u d t a:R)(d0:0≤d)(ud:d≤u)(U:u≤added up)(D:d≤added down)
 (triangle:u-d≤t)(a0:0≤a)(gram:a*a=rad u d t):
 a≤weights S up+weights S down ∧
 (a=weights S up+weights S down → sparse up ∧ sparse down ∧ t=u-d ∧ (d=0 ∨ d=u)):=by
 obtain ⟨ui,wu,su⟩:=side S up gu
 obtain ⟨di,wd,sd⟩:=side S down gd
 have u0:0≤u:=by grind
 have um:=mono (S.mag u u0) (S.mag (added up) ui) u0 U
 have dm:=mono (S.mag d d0) (S.mag (added down) di) d0 D
 change S.f u≤S.f (added up) at um
 change S.f d≤S.f (added down) at dm
 have c:=contact_bound (S.mag u u0) (S.mag d d0) d0 ud triangle a0 gram
 change a≤S.f u+S.f d at c
 refine ⟨by grind,?_⟩
 intro eq
 have sat:a=S.f u+S.f d:=by grind
 exact ⟨su (by grind),sd (by grind),saturated (S.mag u u0) (S.mag d d0) d0 ud triangle a0 gram sat⟩
#print axioms side
#print axioms actual_germs
end LQG.Kinematics.CollarArea
