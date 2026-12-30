import LQG.Kinematics.GraphHolonomy

/-! Maximal-tree gauge fixing without abelianizing the residual gauge group.
A rooted-tree certificate supplies actual tree paths to all vertices and
orientation-compatible parent/child extensions. For this combinatorial
data the non-tree holonomies modulo a *single simultaneous conjugation*
classify the full vertex-gauge orbits on configurations. -/
namespace LQG.Kinematics.Graph
variable {V E : Type*} {Γ : Graph V E} {G : Type*} [Group G]

def Step.edge {x y} : Γ.Step x y → E
  | .fwd e => e
  | .bwd e => e

def Walk.inside (P : E → Prop) {x y} : Γ.Walk x y → Prop
  | .nil _ => True
  | .cons s p => P s.edge ∧ p.inside P

theorem Walk.agree_on_path {P : E → Prop} {x y} (p : Γ.Walk x y)
    (hp : p.inside P) (A B : E → G) (hab : ∀ e, P e → A e = B e) :
    p.eval A = p.eval B := by
  induction p with
  | nil => rfl
  | cons s q ih =>
    have h := ih hp.2
    have hs : s.eval A = s.eval B := by
      cases s with
      | fwd e => exact hab e hp.1
      | bwd e => exact congrArg Inv.inv (hab e hp.1)
    simp [Walk.eval,hs,h]

structure RootedTree (Γ : Graph V E) (r : V) where
  chosen : E → Prop
  path : (v : V) → Γ.Walk r v
  atRoot : path r = .nil r
  pathIn : ∀ v, (path v).inside chosen
  extend : ∀ e, chosen e →
    path (Γ.target e) = (path (Γ.source e)).append (.single (.fwd e)) ∨
    path (Γ.source e) = (path (Γ.target e)).append (.single (.bwd e))

namespace RootedTree
variable {r : V} (T : RootedTree Γ r)

def frame (A : E → G) (v : V) : G := (T.path v).eval A
def fix (A : E → G) : E → G := Γ.gauge (T.frame A) A
def loopAt (e : E) : Γ.Walk r r :=
  ((T.path (Γ.source e)).append (.single (.fwd e))).append (T.path (Γ.target e)).rev

theorem frame_root (A : E → G) : T.frame A r = 1 := by simp [frame,T.atRoot,Walk.eval]

theorem fixed_loop (A : E → G) (e : E) : (T.loopAt e).eval A = T.fix A e := by
  simp [loopAt,Walk.eval_append,Walk.eval_rev,Walk.eval_single,Step.eval,fix,gauge,frame,mul_assoc]

theorem fixed_tree (A : E → G) (e : E) (he : T.chosen e) : T.fix A e = 1 := by
  rcases T.extend e he with hh | hh
  · simp [fix,gauge,frame,hh,Walk.eval_append,Walk.eval_single,Step.eval,mul_assoc]
  · simp [fix,gauge,frame,hh,Walk.eval_append,Walk.eval_single,Step.eval,mul_assoc]

theorem frame_uses_tree {A B : E → G} (h : ∀ e, T.chosen e → A e = B e) :
    T.frame A = T.frame B := funext fun v => (T.path v).agree_on_path (T.pathIn v) A B h

theorem fixed_covariant (A : E → G) (g : V → G) (e : E) :
    T.fix (Γ.gauge g A) e = g r * T.fix A e * (g r)⁻¹ := by
  rw [← T.fixed_loop, Walk.eval_gauge, T.fixed_loop]

/-- Only the conjugation action at the chosen basepoint survives. No
diagonalization of each chord separately, especially in the nonabelian case. -/
theorem orbit_iff_chords (A B : E → G) :
    (∃ g : V → G, B = Γ.gauge g A) ↔
      ∃ u : G, ∀ e, ¬T.chosen e → T.fix B e = u * T.fix A e * u⁻¹ := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g r, fun e _ => T.fixed_covariant A g e⟩
  · rintro ⟨u,hu⟩
    have H (e : E) : T.fix B e = u * T.fix A e * u⁻¹ := by
      by_cases he : T.chosen e
      · rw [T.fixed_tree _ e he,T.fixed_tree _ e he]; simp
      · exact hu e he
    refine ⟨fun v => (T.frame B v)⁻¹ * u * T.frame A v, ?_⟩
    funext e
    calc
      B e = (T.frame B (Γ.source e))⁻¹ * T.fix B e * T.frame B (Γ.target e) := by
        simp [fix,gauge,mul_assoc]
      _ = _ := by rw [H]; simp [fix,gauge,mul_assoc]

#print axioms fixed_tree
#print axioms frame_uses_tree
#print axioms orbit_iff_chords
end RootedTree
end LQG.Kinematics.Graph
