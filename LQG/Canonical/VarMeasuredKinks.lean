import LQG.Canonical.VarCriticalKink
import LQG.Canonical.VarAnisotropicRegulator
/-! Bind the uniform weight quoted by the two-cutoff estimate to the
three measured distances on the actual unit rays in the flat metric
patch. The crossover uses the perturbed *finite* radii, not a tie. -/
namespace LQG.Canonical.VarReadout.Reg
open Lean.Grind Std Kink
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def minus (a b:V R):V R:=⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def distSq (a b:V R):R:=dot (minus a b) (minus a b)
theorem actual_distance (a b:V R)(r z:R)(ua:dot a a=1)(ub:dot b b=1):
    distSq (mul r a) (mul z b)=far r z (dot a b):=by
   unfold distSq minus dot mul far at *
   have u:=congrArg (fun x:R=>x*r^2) ua;have v:=congrArg (fun x:R=>x*z^2) ub;grind
theorem actual_chord (a b:V R)(r:R)(ua:dot a a=1)(ub:dot b b=1):
    distSq (mul r a) b=chord r (dot a b):=by
  have h:=actual_distance a b r 1 ua ub
  have e:mul 1 b=b:=by cases b;simp only [mul,V.mk.injEq];grind
  rw [e] at h;unfold far chord at *;grind

/-- e is the cutoff; W is the smallest divided by largest measured
squared distance, invariant under the common e² scaling of positions. -/
inductive Reading (e W:R):Prop
| regular (r c t u L H:R)(rp:0<r)(rb:r≤2)(tp:box t 1)(up:box u 1)
   (lo:isLo (chord r c) (r^2) 1 1)(hi:isHi (chord r c) (r^2) 1 4)
   (measL:isLo (chord r c) (far r (e^6) t) (far 1 (e^6) u) L)
   (measH:isHi (chord r c) (far r (e^6) t) (far 1 (e^6) u) H)(ratio:H*W=L)
| critical (c t u:R)(crit:4*c=1)(tp:box t 1)(up:box u 1)
   (measured:chord (2-e^2) c*W=far 1 ((e^2)^3) u)

private theorem small (e:R)(ep:0<e)(cut:4*e≤1):
   0<e^2 ∧ 8*e^2≤1 ∧ 0≤e^6 ∧ 4*e^6≤1 ∧ e^6≤e^2:=by
  have u:=OrderedRing.mul_pos ep ep
  have b:=OrderedRing.mul_nonneg (show 0≤1-4*e by grind) (show 0≤1+4*e by grind)
  have z:=OrderedRing.mul_pos (show 0<e^2 by grind) (show 0<e^2 by grind)
  have y:=OrderedRing.mul_pos z (show 0<e^2 by grind)
  have p:=OrderedRing.mul_nonneg (show 0≤1-e^2 by grind) (show 0≤1+e^2 by grind)
  have q:=OrderedRing.mul_nonneg (show 0≤1-e^4 by grind) (show 0≤e^2 by grind)
  grind
theorem observed (e W:R)(ep:0<e)(cut:4*e≤1)(h:Reading e W):box (4*W-1) (13*e^2):=by
  have sm:=small e ep cut
  cases h with
  | regular r c t u L H rp rb tp up lo hi ml mh rat =>
      have j:=uniform_jet r c t u (e^6) L H W rp rb sm.2.2.1 sm.2.2.2.1 tp.1 tp.2 up.1 up.2 lo hi ml mh rat
      unfold box;grind
  | critical c t u crit tp up meas =>
      have h:=finite_jet (e^2) c t u W sm.1 sm.2.1 crit tp.1 tp.2 up.1 up.2 meas
      unfold box;grind
theorem observed_mean (e:R)(W:Fin 6→R)(ep:0<e)(cut:4*e≤1)(h:∀j,Reading e (W j)):
    box (mean6 (fun j=>4*W j)-1) (13*e^2):=
    measure_mean _ _ (fun j=>observed e (W j) ep cut (h j))
#print axioms actual_distance
#print axioms observed_mean
end LQG.Canonical.VarReadout.Reg
