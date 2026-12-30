import LQG.Canonical.ChangingSpinPacketWindow
/-! Normalized trial estimate and matching global lower form bound on
the very same changing-spin operator. The packet is embedded at an
actual high-spin descendant in the bare graph in the next module. -/
namespace LQG.Canonical.SpinForm
open Lean.Grind Std ConeHP ConePencil
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
abbrev dir {J:RatLift R}(Q:Roots J):Nat→Bool→R:=direction (signed Q) (outgoing Q)
abbrev trial {J:RatLift R}(Q:Roots J)(g:R)(L s:Nat):V L→R:=packet nextT (dir Q) g L s
abbrev eng {J:RatLift R}(Q:Roots J)(g:R)(L s:Nat)(f:V L→R):R:=energy nextT (onSite Q) (signed Q) g L s f

theorem units {J:RatLift R}(Q:Roots J)(t:Nat):
    (dir Q t true)^2+(dir Q t false)^2=1 ∧ signed Q t true*dir Q t true+signed Q t false*dir Q t false=outgoing Q t:=
  directions _ _ (fun s=>Preorder.ne_of_gt ((coefficients Q).1 s)) (coefficients Q).2.1 t
theorem W_nonnegative {J:RatLift R}(Q:Roots J)(L t:Nat)(f:V L→R):0≤weighted nextT (onSite Q) L t f:=by
  induction L generalizing t with
  | zero=>exact OrderedRing.mul_nonneg (Q.nonneg _ (cas_nneg _)) OrderedRing.sq_nonneg
  | succ L ih=>
    have r:=OrderedRing.mul_nonneg (Q.nonneg _ (cas_nneg (t+1))) (OrderedRing.sq_nonneg (a:=f .root))
    have p:=ih (nextT t true) (fun w=>f (.child true w))
    have d:=ih (nextT t false) (fun w=>f (.child false w))
    simp only [weighted,onSite] at *;grind

theorem critical_lower {J:RatLift R}(Q:Roots J)(g:R)(hg:2≤g)(L t:Nat)(f:V L→R):
    -mass nextT L t f≤eng Q g L t f:=by
  have p:=coefficients Q
  have bound:=form_bound nextT (onSite Q) (outgoing Q) (signed Q) p.1 p.2.1 p.2.2.1 p.2.2.2.1 L t f
  have z:=OrderedRing.mul_le_mul_of_nonneg_right hg (W_nonnegative Q L t f)
  dsimp only [eng,energy];dsimp only at bound;grind

theorem mass_trial {J:RatLift R}(Q:Roots J)(σ:R)(sg:σ^2=1)(L t:Nat):
    mass nextT L t (trial Q σ L t)=(L:R)+1:=packet_mass _ _ (fun s=>(units Q s).1) σ sg L t

theorem signed_trial {J:RatLift R}(Q:Roots J)(g:R)(L t:Nat):
    eng Q g L t (trial Q 1 L t)= -(eng Q (-g) L t (trial Q (-1) L t)):=by
  have up: (1:R)^2=1:=by grind
  have dn: (-1:R)^2=1:=by grind
  simp only [eng,energy,trial,diagonal_packet _ _ _ _ up,diagonal_packet _ _ _ _ dn,
    off_packet _ _ _ _ (fun s=>(units Q s).2) _ up,off_packet _ _ _ _ (fun s=>(units Q s).2) _ dn]
  grind

/-- For a packet of L+1 normalized layers supported at doubled-spin
offset 2S+L+1, the sign-adjusted negative kinetic dominates if g<2. -/
theorem trial_low {J:RatLift R}(Q:Roots J)(g:R)(hg:0≤g)(S L:Nat):
    let t:=2*S+L+1
    eng Q g L t (trial Q (-1) L t)≤g*((L:R)+1)*((S:R)+(L:R)+2)-2*(L:R)*(S:R):=by
  let t:=2*S+L+1
  let p:=dir Q
  have norm:=fun s=>(units Q s).1
  have win(k:Nat)(hk:k≤L)(q:V k):((S:R)≤onSite Q (tip nextT t q) ∧ onSite Q (tip nextT t q)≤(S:R)+(L:R)+2) ∧
      outgoing Q (tip nextT t q)=onSite Q (tip nextT t q):=physical_window Q S L k hk q
  have pot:nodeSum nextT p (onSite Q) L t≤((L:R)+1)*((S:R)+(L:R)+2):=
    (node_bounds nextT p norm (onSite Q) L t _ _ (fun q=>(win L (by omega) q).1)).2
  have hops:(L:R)*(S:R)≤lowerLayers nextT p (outgoing Q) L t:=by
    cases L with
    | zero=>simp only [lowerLayers,Semiring.natCast_zero,Semiring.zero_mul];exact Std.le_refl _
    | succ k=>
      have w(q:V k):(S:R)≤outgoing Q (tip nextT t q) ∧ outgoing Q (tip nextT t q)≤(S:R)+(k+1:Nat)+2:=by
        have e:=win k (by omega) q;rw [e.2];exact e.1
      change ((k+1:Nat):R)*(S:R)≤nodeSum nextT p (outgoing Q) k t
      rw [Semiring.natCast_succ];exact (node_bounds nextT p norm _ k t _ _ w).1
  let f:=trial Q (-1) L t
  have sd:(-1:R)^2=1:=by grind
  have d:weighted nextT (onSite Q) L t f=nodeSum nextT p (onSite Q) L t:=diagonal_packet _ _ _ _ sd L t
  have e:hopping nextT (signed Q) L t f=2*(-1:R)*lowerLayers nextT p (outgoing Q) L t:=
    off_packet _ _ _ _ (fun s=>(units Q s).2) _ sd L t
  have z:=OrderedRing.mul_le_mul_of_nonneg_left pot hg
  change g*weighted nextT (onSite Q) L t f+hopping nextT (signed Q) L t f≤_
  rw [d,e];grind

#print axioms critical_lower
#print axioms signed_trial
#print axioms trial_low
end LQG.Canonical.SpinForm
