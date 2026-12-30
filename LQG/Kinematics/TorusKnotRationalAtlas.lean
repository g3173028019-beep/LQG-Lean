import LQG.Kinematics.TorusKnotSpatialFamily
import LQG.Kinematics.TrefoilRationalMoves
/-! All primitive integer torus winding types now live in the common
finite-cut category, not a new disconnected graph model per slope.
The two chart poles and opposite windings are included, without a
generic position assumption on any transformed pair. -/
namespace LQG.Kinematics.Trefoil.TorusKnot
open Lean.Grind RationalContacts ClosedCarrier
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
private theorem C (a:R):Rational (fun _:R=>a):=Rational.const a (by grind)
theorem nat_rat {z:R→Z R} (h:RZ z) (n:Nat):RZ (fun t=>rawNat (z t) n):=by
  induction n with
  | zero=>exact ⟨C 1,C 0⟩
  | succ n ih=>exact h.prod ih
theorem int_rat {z:R→Z R} (h:RZ z) (n:Int):RZ (fun t=>rawInt (z t) n):=by
  cases n with
  | ofNat n=>exact nat_rat h n
  | negSucc n=>have q:=nat_rat h (n+1);exact ⟨q.1,q.2.neg⟩
theorem pwr_rat {z:R→Phase R} (h:rationalPhase z) (n:Int):
    RZ (fun t=>(deckPower (z t) n).val):=by
  have e:(fun t=>(deckPower (z t) n).val)=fun t=>rawInt (z t).val n:=funext fun t=>value_int (z t) n
  rw [e];exact int_rat h n
theorem spatial_rational {l r:R} (h:Radii l r) (s:Slope) {z:R→Phase R} (hr:rationalPhase z):
    RS (fun t=>spacePoint s l r (z t)):=by
  have A:RZ (fun t=>(pairL l r (winding s (z t))).1):=RZ.scaled (C l) (pwr_rat hr s.first)
  have B:RZ (fun t=>(pairL l r (winding s (z t))).2):=RZ.scaled (C r) (pwr_rat hr s.second)
  have D:Rational (fun t:R=>(1-(pairL l r (winding s (z t))).2.im)⁻¹):=
    ((C 1).sub B.2).inv (fun t=>by have a:=torus_avoids_north h (winding s (z t));grind)
  exact ⟨D.mul A.1,D.mul A.2,D.mul B.1⟩
private theorem decoded_rat {g:R→Space R} (p:RS g) (l r:R):
    RZ (fun t=>(decode l r (g t)).1) ∧ RZ (fun t=>(decode l r (g t)).2):=by
  have n:Rational (fun t=>spatialNorm (g t)):=((p.1.mul p.1).add (p.2.1.mul p.2.1)).add (p.2.2.mul p.2.2)
  have d:Rational (fun t=>(den (g t))⁻¹):=((C 1).add n).inv (fun t=>by change den (g t)≠0;have w:=positive_den (g t);grind)
  have ZN:RZ (fun t=>znum (g t)):=⟨(C 2).mul p.1,(C 2).mul p.2.1⟩
  have WN:RZ (fun t=>wnum (g t)):=⟨(C 2).mul p.2.2,n.sub (C 1)⟩
  exact ⟨RZ.scaled (C l⁻¹) (RZ.scaled d ZN),RZ.scaled (C r⁻¹) (RZ.scaled d WN)⟩
theorem rational_test (s:Slope) (l r:R) {g:R→Space R} (p:RS g):Rational (fun t=>equation s l r (g t)):=by
  obtain ⟨z,w⟩:=decoded_rat p l r
  have A:=z.normed.sub (C 1);have B:=w.normed.sub (C 1)
  have a:=int_rat z s.second;have b:=int_rat w s.first
  have x:=a.1.sub b.1;have y:=a.2.sub b.2
  exact (((A.mul A).add (B.mul B)).add (x.mul x)).add (y.mul y)
def model (s:Slope) {l r:R} (h:Radii l r):CompactModel R where
  cut:=equation s l r
  chart i t:=spacePoint s l r (entry i t)
  missed i:=spacePoint s l r (excluded i)
  distinct:=fun e=>distinct_excluded (actual_injective h s e)
  belongs i t:=(zero_eq ..).mpr ((true_image h s _).mpr ⟨_,rfl⟩)
  covered i p ok:=by
    obtain ⟨q,rfl⟩:=(true_image h s _).mp ((zero_eq ..).mp ok)
    rcases chart_covers i q with e|⟨t,e⟩
    · exact .inl (congrArg _ e)
    · exact .inr ⟨t,congrArg _ e⟩
  rational_charts i:=spatial_rational h s (entry_rational i)
  rational_cut:=rational_test s l r
#print axioms model
#print axioms rational_test
end LQG.Kinematics.Trefoil.TorusKnot
