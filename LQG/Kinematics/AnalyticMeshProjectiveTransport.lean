import LQG.Kinematics.AnalyticMeshReverseSubdivisions
/-! Chart-independent projective transport on arbitrary overlapping
coarse carriers within the local analytic atlas. Quantify over *any*
larger physical mark set, both subdivision trees and every assignment
of fine SU(2) data, not only almost all Haar connections. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem Rising.named_ends {f g:R→V R}{a b c d l h p q:R}{m:List (V R)}(k:Rising f g a b c d)
 (W:GeometricRead m)(T:Tree f m l h)(U:Tree g m p q)(fromHere:k.v l=p)(toHere:k.v h=q)
 (low:a≤l)(high:h≤b):readTree (W.value g) U=readTree (W.value f) T:=by
 subst p;subst q;exact k.any_subdivision W T U low high
theorem chart_independent (complete:orderComplete R){f g:R→V R}{m M:List (V R)}(a:Atom f m)(b:Atom g m)
 (same:sameCarrier a b)(sep:apart f g)(fi:embedding f)(gi:embedding g)
 (W:GeometricRead M)(T:Tree f M a.lo a.hi)(U:Tree g M b.lo b.hi):
 (f a.lo=g b.lo ∧ f a.hi=g b.hi ∧ readTree (W.value g) U=readTree (W.value f) T) ∨
 (f a.lo=g b.hi ∧ f a.hi=g b.lo ∧ readTree (W.value g) U=(readTree (W.value f) T)⁻¹):=by
 let v:=timeOf f g b.lo b.hi
 have matchAll (x:R)(hx:closedRange a.lo a.hi x):closedRange b.lo b.hi (v x) ∧ f x=g (v x):=
   time_hit f g b.lo b.hi x (same.1 x hx)
 have onto (s:R)(hs:closedRange b.lo b.hi s):∃t,closedRange a.lo a.hi t ∧ v t=s:=by
   obtain ⟨t,ht,eq⟩:=same.2 s hs;exact ⟨t,ht,move_unique f g b.lo b.hi t s gi b.begin0 b.end1 hs eq.symm⟩
 have bd:=b.direction;have d:=separated_ends b gi
 have orient:=matched_orientation a b fi same
 rcases actual_order complete a b same sep fi gi with ⟨l,inc⟩|⟨l,dec⟩
 · have h:f a.hi=g b.hi:=by
     rcases orient with qq|qq
     · exact qq.2
     · exact False.elim (d (l.symm.trans qq.1))
   let k:Rising f g a.lo a.hi b.lo b.hi:=⟨v,inc,b.begin0,b.end1,matchAll,onto⟩
   have vl:k.v a.lo=b.lo:=move_unique f g b.lo b.hi _ _ gi b.begin0 b.end1 ⟨by grind,by grind⟩ l
   have vu:k.v a.hi=b.hi:=move_unique f g b.lo b.hi _ _ gi b.begin0 b.end1 ⟨by grind,by grind⟩ h
   exact .inl ⟨l,h,k.named_ends W T U vl vu (by grind) (by grind)⟩
 · have h:f a.hi=g b.lo:=by
     rcases orient with qq|qq
     · exact False.elim (d (qq.1.symm.trans l))
     · exact qq.2
   have vl:v a.lo=b.hi:=move_unique f g b.lo b.hi _ _ gi b.begin0 b.end1 ⟨by grind,by grind⟩ l
   have vu:v a.hi=b.lo:=move_unique f g b.lo b.hi _ _ gi b.begin0 b.end1 ⟨by grind,by grind⟩ h
   let k:Rising f (flip g) a.lo a.hi (1-b.hi) (1-b.lo):={
     v:=fun t=>1-v t
     isIncreasing:=by intro x y hx hy e;have h:=dec x y hx hy e;change 1-v x<1-v y;grind
     below:=by have e:=b.end1;grind
     above:=by have e:=b.begin0;grind
     matchPoint:=by
       intro x hx;obtain ⟨bound,eq⟩:=matchAll x hx
       have flipT:1-(1-v x)=v x:=by grind
       exact ⟨reflect_closed.mpr (flipT.symm ▸ bound),by change f x=g (1-(1-v x));rwa [flipT]⟩
     onto:=by
       intro s hs;obtain ⟨x,hx,eq⟩:=onto (1-s) (reflect_closed.mp hs)
       exact ⟨x,hx,by change 1-v x=s;grind⟩ }
   have raw:readTree (W.value (flip g)) (mirrorTree U)=readTree (W.value f) T:=
     k.named_ends W T (mirrorTree U) (by change 1-v a.lo=1-b.hi;rw [vl]) (by change 1-v a.hi=1-b.lo;rw [vu]) (by grind) (by grind)
   rw [mirror_read W gi U] at raw
   have inv:=congrArg (fun x:Spin R=>x⁻¹) raw
   exact .inr ⟨l,h,by simpa only [inv_inv] using inv⟩
#print axioms chart_independent
end LQG.Kinematics.AnalyticMesh
