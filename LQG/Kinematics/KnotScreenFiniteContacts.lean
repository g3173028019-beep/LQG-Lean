import LQG.Kinematics.TorusKnotFluxNormal
/-! The transverse screen at a chosen knot point meets this entire closed
support in finitely many *actual* sites, without restricting to a small
parameter window. A rational first-order certificate with nonzero
derivative cannot vanish identically, using finite roots and a pole-free
remainder. The exceptional antipodal stereographic point is retained. -/
namespace LQG.Kinematics.Trefoil.TorusKnot
open Lean.Grind RationalContacts ClosedCarrier ClosedCarrier.Laws
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
private theorem above (xs:List R) (b:R):∃t:R,b<t ∧ ∀x∈xs,x<t:=by
  induction xs generalizing b with
  | nil=>exact ⟨b+1,by grind,by simp⟩
  | cons a xs ih=>
    by_cases e:a≤b
    · obtain ⟨t,g,J⟩:=ih b;exact ⟨t,g,fun x h=>by rcases List.mem_cons.mp h with rfl|p;grind;exact J x p⟩
    · obtain ⟨t,g,J⟩:=ih a;exact ⟨t,by grind,fun x h=>by rcases List.mem_cons.mp h with rfl|p;exact g;exact J x p⟩
theorem jet_not_flat {f:R→R} {b:R} (j:Jet f 0 b) (nz:b≠0):∃t,f t≠0:=by
  apply Classical.byContradiction;intro no
  have eq (x:R):f x=0:=Classical.byContradiction (fun hn=>no ⟨x,hn⟩)
  obtain ⟨r,rat,form⟩:=j
  let lin:=fun x=>b+x*r x
  have u:Rational lin:=(Jet.C b).add (Jet.X.mul rat)
  have at0:lin 0≠0:=by dsimp only [lin];grind
  obtain ⟨xs,finite⟩:=u.zero_list ⟨0,at0⟩
  obtain ⟨t,pos,gt⟩:=above xs 0
  have inv:=Field.mul_inv_cancel (a:=t) (by grind)
  have z:=eq t;rw [form] at z
  have h:lin t=0:=by dsimp [lin];grind
  exact (by have bad:=gt t (finite t h);grind)
theorem screen_at_base {l r:R} (h:Radii l r) (s:Slope) (t:Phase R) (b:Bool):
    screen b l r (coord b (winding s t)) (spacePoint s l r t)=0:=by
  unfold screen spacePoint;rw [read_phase h]
  have real (a:Phase R):(a.val.bar.mul a.val).im=0:=by dsimp [Z.bar,Z.mul];grind
  cases b
  · exact real _
  · exact real _
theorem finite_hits {l r:R} (h:Radii l r) (s:Slope) (t:Phase R) (b:Bool) (nz:slopeOf s b≠0):
    ∃xs:List (Space R),∀p,p∈xs ↔ equation s l r p=0 ∧ screen b l r (coord b (winding s t)) p=0:=by
  classical
  have W:=signed_jet (R:=R) (slopeOf s b)
  obtain ⟨roots,test⟩:=W.rational.zero_list (jet_not_flat W (rate_nonzero nz))
  let F:=fun x:R=>spacePoint s l r (t*base x)
  let candidates:=spacePoint s l r (t*excluded false)::roots.map F
  let pred:=fun p:Space R=>equation s l r p=0 ∧ screen b l r (coord b (winding s t)) p=0
  have finite (p:Space R) (ok:pred p):p∈candidates:=by
    obtain ⟨u,eu⟩:=(true_image h s p).mp ((zero_eq s l r p).mp ok.1)
    have tc:t*(t⁻¹*u)=u:=inv_right t u
    rcases chart_covers false (t⁻¹*u) with exc|⟨v,ev⟩
    · exact List.mem_cons.mpr (.inl (by rw [←eu,←exc,tc]))
    · change base v=t⁻¹*u at ev
      have ep:F v=p:=by dsimp only [F];rw [ev,tc,eu]
      have y:=screen_trace h s b t v
      change screen b l r (coord b (winding s t)) (F v)=_ at y
      rw [ep,ok.2] at y
      exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨v,test v y.symm,ep⟩))
  exact ⟨candidates.filter (fun p=>decide (pred p)),fun p=>by
    change _ ↔ pred p;simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun z=>z.2,fun ok=>⟨finite p ok,ok⟩⟩⟩
#print axioms jet_not_flat
#print axioms finite_hits
end LQG.Kinematics.Trefoil.TorusKnot
