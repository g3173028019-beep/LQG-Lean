import LQG.Kinematics.WilsonComponentGraphOrbits
/-! The component banks used by Wilson tomography exist on the graph
itself. No route oracle, maximal tree, connectivity, ordering, or
preferred basepoints are part of the hypotheses. Covers isolated
vertices, parallel edges and self-loops. -/
noncomputable section
namespace LQG.Kinematics.PetalOrientation.Graph
universe u v w
variable {V:Type v}{E:Type w}
def joined (Γ:Graph V E)(u v:V):Prop:=Nonempty (Walk Γ u v)
def components (Γ:Graph V E):Setoid V where
 r:=Γ.joined
 iseqv:=⟨fun v=>⟨Walk.nil v⟩,fun ⟨p⟩=>⟨p.rev⟩,fun ⟨p⟩ ⟨q⟩=>⟨p.concat q⟩⟩
abbrev Component (Γ:Graph V E):=Quotient Γ.components
def label (Γ:Graph V E)(v:V):Γ.Component:=Quotient.mk Γ.components v
theorem label_eq (Γ:Graph V E)(u v:V):Γ.label u=Γ.label v ↔ Nonempty (Walk Γ u v):=
 by
  constructor
  · intro h;exact Quotient.exact h
  · intro h;exact @Quotient.sound _ Γ.components u v h
theorem along_edge (Γ:Graph V E)(e:E):Γ.label (Γ.s e)=Γ.label (Γ.t e):=
 (Γ.label_eq ..).2 ⟨.forward e (.nil _)⟩
theorem has_base (Γ:Graph V E)(c:Γ.Component):∃v:V,Γ.label v=c:=
 Quotient.inductionOn c (fun v=>⟨v,rfl⟩)
def base (Γ:Graph V E)(c:Γ.Component):V:=Classical.choose (Γ.has_base c)
theorem based (Γ:Graph V E)(c:Γ.Component):Γ.label (Γ.base c)=c:=Classical.choose_spec (Γ.has_base c)
def actualRoutes (Γ:Graph V E):Routes Γ Γ.Component where
 comp:=Γ.label
 root:=Γ.base
 same:=Γ.along_edge
 path v:=Classical.choice ((Γ.label_eq _ v).1 (Γ.based (Γ.label v)))
theorem every_graph {R:Type u} [Lean.Grind.CommRing R] [Euclidean R]
 (cinj:∀a b:R,2*a=2*b→a=b)(Γ:Graph V E)(A B:E→Spin R):
 (∃g:V→Spin R,B=Γ.gauge g A) ↔ Γ.actualRoutes.Short A B:=Γ.actualRoutes.complete cinj A B
/-- Each probe is a genuine closed route. Two disconnected collections of
Wilson readings must never be aligned in one common internal frame. -/
theorem true_bases (Γ:Graph V E)(e:E):Γ.label (Γ.actualRoutes.root (Γ.actualRoutes.comp (Γ.s e)))=Γ.label (Γ.t e):=
 (Γ.based _).trans (Γ.along_edge e)
#print axioms actualRoutes
#print axioms every_graph
end LQG.Kinematics.PetalOrientation.Graph
