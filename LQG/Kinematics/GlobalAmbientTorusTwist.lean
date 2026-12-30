import LQG.Kinematics.RationalTorusRotor
/-! Arbitrary angular translations on one embedded torus actually extend
to global nonsingular rational coordinate changes of spatial R³. Simply
rotating the two complex planes of S³ would move the stereographic pole;
here the angle depends on |z|² and vanishes at that pole. This proves
existence of graph symmetries, not globally periodic ambient flows. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Rotation
open Lean.Grind RationalContacts ClosedCarrier ClosedCarrier.Laws
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def spin (w:Phase R) (q:Z R):Z R:=w.val.mul q
theorem spin_norm (w:Phase R) (q:Z R):(spin w q).norm=q.norm:=by
  rw [spin,Z.mul_norm,w.property];grind
theorem undo (w:Phase R) (q:Z R):spin w⁻¹ (spin w q)=q:=by
  have g:=w.property;dsimp [Z.norm] at g
  change w.val.bar.mul (w.val.mul q)=q;apply Z.ext <;> dsimp [Z.bar,Z.mul] <;> grind
theorem restore (w:Phase R) (q:Z R):spin w (spin w⁻¹ q)=q:=by simpa only [inv_inv] using undo w⁻¹ q
theorem trivial (q:Z R):spin 1 q=q:=by
  change Z.one.mul q=q;apply Z.ext <;> dsimp [Z.one,Z.mul] <;> grind
def weight (l:R) (p:SpherePair R):R:=p.1.norm*l⁻¹*l⁻¹
def twist (l:R) (u v:Rotor R) (p:SpherePair R):SpherePair R:=
  (spin (u.turn (weight l p)) p.1,spin (v.turn (weight l p)) p.2)
theorem weight_fixed (l:R) (u v:Rotor R) (p:SpherePair R):
    weight l (twist l u v p)=weight l p:=by dsimp only [weight,twist];rw [spin_norm]
theorem stays_sphere (l:R) (u v:Rotor R) (p:SpherePair R) (unit:p.1.norm+p.2.norm=1):
    (twist l u v p).1.norm+(twist l u v p).2.norm=1:=by dsimp only [twist];rw [spin_norm,spin_norm];exact unit
theorem away_from_pole (l:R) (u v:Rotor R) (p:SpherePair R)
    (unit:p.1.norm+p.2.norm=1) (away:1-p.2.im≠0):1-(twist l u v p).2.im≠0:=by
  intro hit
  have S:=stays_sphere l u v p unit
  have q:=OrderedRing.sq_nonneg (a:=(twist l u v p).2.re)
  have x:=OrderedRing.sq_nonneg (a:=p.1.re);have y:=OrderedRing.sq_nonneg (a:=p.1.im)
  have fixed:(twist l u v p).1.norm=p.1.norm:=spin_norm .. 
  rw [fixed] at S
  have im:(twist l u v p).2.im=1:=by grind
  have nn:0≤p.1.norm:=by dsimp [Z.norm];grind
  have n2:(twist l u v p).2.norm=(twist l u v p).2.re*(twist l u v p).2.re+1:=by unfold Z.norm;rw [im];grind
  rw [n2] at S
  have z:p.1.norm=0:=by grind
  have w:weight l p=0:=by dsimp only [weight];rw [z];grind
  change 1-(spin (v.turn (weight l p)) p.2).im=0 at hit
  rw [w,v.zero,trivial] at hit;exact away hit
theorem back (l:R) (u v:Rotor R) (p:SpherePair R):twist l u.reverse v.reverse (twist l u v p)=p:=by
  change (spin _ _,spin _ _)=p;rw [weight_fixed]
  exact Prod.ext (undo ..) (undo ..)
theorem forth (l:R) (u v:Rotor R) (p:SpherePair R):twist l u v (twist l u.reverse v.reverse p)=p:=by
  change (spin _ _,spin _ _)=p;rw [weight_fixed]
  exact Prod.ext (restore ..) (restore ..)
def move (l:R) (u v:Rotor R) (p:Space R):Space R:=project (twist l u v (unproject p))
theorem read_move (l:R) (u v:Rotor R) (p:Space R):unproject (move l u v p)=twist l u v (unproject p):=
  unproject_right _ (stays_sphere l u v _ (sphere p)) (away_from_pole l u v _ (sphere p) (north_not_hit p))
theorem inverse_move (l:R) (u v:Rotor R) (p:Space R):move l u.reverse v.reverse (move l u v p)=p:=by
  unfold move;rw [←show move l u v p=project (twist l u v (unproject p)) from rfl,read_move,back,unproject_left]
theorem forward_move (l:R) (u v:Rotor R) (p:Space R):move l u v (move l u.reverse v.reverse p)=p:=by
  unfold move;rw [←show move l u.reverse v.reverse p=project (twist l u.reverse v.reverse (unproject p)) from rfl,read_move,forth,unproject_left]
private theorem pair_scale (w q:Phase R) (r:R):spin w (Z.scale r q.val)=Z.scale r (w*q).val:=by
  change w.val.mul (Z.scale r q.val)=Z.scale r (w.val.mul q.val)
  apply Z.ext <;> dsimp [Z.mul,Z.scale] <;> grind
theorem on_torus {l r:R} (h:Radii l r) (u v:Rotor R) (q:Phase R×Phase R):
    move l u v (project (pairL l r q))=project (pairL l r (u.turn 1*q.1,v.turn 1*q.2)):=by
  have c:=Field.mul_inv_cancel (a:=l) (by have i:=h.left;grind)
  have s:weight l (pairL l r q)=1:=by change (Z.scale l q.1.val).norm*l⁻¹*l⁻¹=1;rw [Z.scale_norm,q.1.property];grind
  unfold move;rw [unproject_right _ (actual_sphere h q) (by have a:=torus_avoids_north h q;grind)]
  dsimp only [twist];rw [s]
  exact congrArg project (Prod.ext (pair_scale ..) (pair_scale ..))
#print axioms away_from_pole
#print axioms inverse_move
#print axioms on_torus
end LQG.Kinematics.Trefoil.TorusKnot.Rotation
