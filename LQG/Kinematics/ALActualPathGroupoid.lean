import LQG.Kinematics.ALCompactConnectionRelations
/-! Endpoint-typed genuine composable paths on the spatial point set,
quotiented by geometric subdivision/reparametrization/inverse and
retracing. A point of the compact-consistency carrier provides a
single SU(2)-valued functor, simultaneously for every pair of points. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom.CompactConnection
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.ClosedCarrier LQG.Kinematics.ClosedCarrier.Laws
variable {P R:Type} [Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R]
 [OrderedRing R]{S:Space P}
def src (s:Leg S R):P:=if s.2 then s.1.path 0 else s.1.path 1
def dst (s:Leg S R):P:=if s.2 then s.1.path 1 else s.1.path 0
inductive Runs:P→Word S R→P→Prop
 | empty (p:P):Runs p [] p
 | step (s:Leg S R){w:Word S R}{r:P}:Runs (dst s) w r→Runs (src s) (s::w) r
theorem outgoing (s:Leg S R):Runs (src s) [s] (dst s):=.step s (.empty _)
theorem connected_append {p q r:P}{a b:Word S R}(u:Runs p a q)(v:Runs q b r):
 Runs p (a++b) r:=by
 induction u with
 | empty=>exact v
 | step s _ ih=>exact .step s (ih v)
theorem connected_inverse {p q:P}{w:Word S R}(u:Runs p w q):Runs q (turn w) p:=by
 induction u with
 | empty x=>exact .empty x
 | step s _ ih=>
   have rev:Runs (dst s) [backwards s] (src s):=by
     obtain ⟨e,b⟩:=s;cases b
     · exact outgoing (backwards ((e,false):Leg S R))
     · exact outgoing (backwards ((e,true):Leg S R))
   simpa [turn] using connected_append ih rev
theorem twice_turn (w:Word S R):turn (turn w)=w:=by
 have eq:(fun p:Leg S R=>backwards (backwards p))=id:=by
   funext s;obtain ⟨e,b⟩:=s;cases b <;> rfl
 simp only [turn,List.map_reverse,List.reverse_reverse,List.map_map,Function.comp_def,eq,List.map_id]
theorem erase_retrace (w:Word S R):Same (w++turn w) []:=by
 induction w with
 | nil=>exact .refl []
 | cons s w ih=>
   have a:=Same.join (Same.join (Same.refl [s]) ih) (Same.refl [backwards s])
   apply Same.trans _ (Same.undo s)
   simpa [turn,List.append_assoc] using a
def raw (S:Space P)(R:Type)[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R]
 [OrderedRing R](p q:P):= {w:Word S R // Runs p w q}
def equivPath (p q:P):Setoid (raw S R p q) where
 r a b:=Same a.1 b.1
 iseqv:=⟨fun a=>Same.refl a.1,fun h=>h.symm,fun a b=>a.trans b⟩
def Paths (S:Space P)(R:Type)[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R]
 [OrderedRing R](p q:P):Type:=Quotient (equivPath (S:=S) (R:=R) p q)
def tag {p q:P}(v:raw S R p q):Paths S R p q:=Quotient.mk _ v
def stationary (p:P):Paths S R p p:=tag ⟨[],Runs.empty p⟩
def compose {p q r:P}(a:Paths S R p q)(b:Paths S R q r):Paths S R p r:=
 Quotient.liftOn₂ a b (fun x y=>tag ⟨x.1++y.1,connected_append x.2 y.2⟩)
 (by intro x y u v hx hy;exact Quotient.sound (Same.join hx hy))
def inverse {p q:P}(a:Paths S R p q):Paths S R q p:=
 Quotient.liftOn a (fun x=>tag ⟨turn x.1,connected_inverse x.2⟩)
 (by intro x y h;exact Quotient.sound (Same.flip h))
theorem associativity {p q r t:P}(a:Paths S R p q)(b:Paths S R q r)(c:Paths S R r t):
 compose (compose a b) c=compose a (compose b c):=by
 obtain ⟨a⟩:=a;obtain ⟨b⟩:=b;obtain ⟨c⟩:=c;apply Quotient.sound
 change Same ((a.1++b.1)++c.1) (a.1++(b.1++c.1))
 rw [List.append_assoc];exact .refl _
theorem units {p q:P}(a:Paths S R p q):
 compose (stationary p) a=a ∧ compose a (stationary q)=a:=by
 obtain ⟨x⟩:=a;constructor <;> apply Quotient.sound
 · exact .refl _
 · change Same (x.1++[]) x.1
   rw [List.append_nil];exact .refl _
theorem true_inverse {p q:P}(a:Paths S R p q):
 compose a (inverse a)=stationary p ∧ compose (inverse a) a=stationary q:=by
 obtain ⟨x⟩:=a;constructor <;> apply Quotient.sound
 · exact erase_retrace x.1
 · change Same (turn x.1++x.1) []
   simpa only [twice_turn] using erase_retrace (turn x.1)
def hol {A:Edge S R→Spin R}(good:Realizable A){p q:P}(v:Paths S R p q):Spin R:=
 Quotient.liftOn v (fun x=>eval A x.1) (fun _ _ h=>all_path_relations good h)
theorem functor_laws {A:Edge S R→Spin R}(good:Realizable A){p q r:P}
 (a:Paths S R p q)(b:Paths S R q r):
 hol good (stationary p)=1 ∧ hol good (compose a b)=hol good a*hol good b ∧
 hol good (inverse a)=(hol good a)⁻¹:=by
 obtain ⟨x⟩:=a;obtain ⟨y⟩:=b
 exact ⟨rfl,add_path A x.1 y.1,turn_path A x.1⟩
#print axioms true_inverse
#print axioms functor_laws
end LQG.Kinematics.AnalyticMesh.AtlasGeom.CompactConnection
