import LQG.Kinematics.KSResidualChargedNetwork
/-! Actual semialgebraic local tests vanishing at EVERY finite marked
graph or matter site while staying strictly positive elsewhere in the
test ball. A high power of the positive part lets all derivatives
through any prescribed finite gauge differentiability order glue to
zero at the boundary. -/
noncomputable section
namespace LQG.Kinematics.KS.OneRank.Cut
open Lean.Grind
open LQG.Kinematics.PetalOrientation (V)
attribute [local instance] Classical.propDecidable
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def dsq (p x:V R):R:=(x.x-p.x)*(x.x-p.x)+(x.y-p.y)*(x.y-p.y)+(x.z-p.z)*(x.z-p.z)
private theorem square_nonneg (x:R):0≤x*x:=by
 by_cases p:0≤x;exact OrderedRing.mul_nonneg p p
 have a:0≤ -x:=by grind
 have q:=OrderedRing.mul_nonneg a a;grind
private theorem nz_square {x:R}(p:x≠0):0<x*x:=by
 by_cases a:0<x;exact OrderedRing.mul_pos a a
 have b:0< -x:=by grind
 have q:=OrderedRing.mul_pos b b;grind
theorem sq_nn (p x:V R):0≤dsq p x:=by
 have a:=square_nonneg (x.x-p.x);have b:=square_nonneg (x.y-p.y);have c:=square_nonneg (x.z-p.z);dsimp [dsq];grind
theorem strict {p x:V R}(ne:p≠x):0<dsq p x:=by
 have a:=square_nonneg (x.x-p.x);have b:=square_nonneg (x.y-p.y);have c:=square_nonneg (x.z-p.z)
 dsimp [dsq]
 by_cases h:x.x=p.x
 · by_cases j:x.y=p.y
   · have k:x.z-p.z≠0:=by intro z;apply ne;apply V.ext <;> grind
     have v:=nz_square k;grind
   · have v:=nz_square (show x.y-p.y≠0 by grind);grind
 · have v:=nz_square (show x.x-p.x≠0 by grind);grind
def marks :List (V R)→V R→R | [],_=>1 | p::ps,x=>dsq p x*marks ps x
theorem vanishes {p:V R}(ns:List (V R))(member:p∈ns):marks ns p=0:=by
 induction ns with
 | nil=>simp at member
 | cons q qs ih=>rcases List.mem_cons.mp member with eq|t
                 · subst q;dsimp [marks,dsq];grind
                 · dsimp [marks];rw [ih t];grind
theorem positive {p:V R}(ns:List (V R))(om:p∉ns):0<marks ns p:=by
 induction ns with
 | nil=>dsimp [marks];grind
 | cons q qs ih=>exact OrderedRing.mul_pos (strict (fun eq=>om (List.mem_cons.mpr (.inl eq.symm))))
                         (ih (fun h=>om (List.mem_cons.mpr (.inr h))))
def clipped (u:R)(k:Nat):R:=if 0<u then u^(k+1) else 0
theorem positive_pow (u:R)(h:0<u)(n:Nat):0<u^n:=by
 induction n with
 | zero=>rw [Semiring.pow_zero];grind
 | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_pos ih h
def bump (p:V R)(r:R)(k:Nat)(ns:List (V R))(x:V R):R:=marks ns x*clipped (r*r-dsq p x) k
theorem cut_site (p x:V R)(r:R)(k:Nat)(ns:List (V R))(h:x∈ns):bump p r k ns x=0:=by
 unfold bump;rw [vanishes ns h];grind
theorem cut_inside (p x:V R)(r:R)(k:Nat)(ns:List (V R))(h:dsq p x<r*r)(h':x∉ns):0<bump p r k ns x:=by
 unfold bump clipped;rw [ite_eq_left (show 0<r*r-dsq p x by grind)]
 exact OrderedRing.mul_pos (positive ns h') (positive_pow _ (by grind) _)
theorem cut_outside (p x:V R)(r:R)(k:Nat)(ns:List (V R))(h:r*r≤dsq p x):bump p r k ns x=0:=by
 unfold bump clipped;rw [ite_eq_right (show ¬0<r*r-dsq p x by grind)];grind
#print axioms cut_site
#print axioms cut_inside
end LQG.Kinematics.KS.OneRank.Cut
