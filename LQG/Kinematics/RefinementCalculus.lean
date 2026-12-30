import LQG.Kinematics.HaarRefinement

/-! Finite disjoint-coordinate calculus for genuine graph Haar refinements.
An edge may be subdivided, reversed, deleted, or grouped with other edges.
The grammar deliberately excludes duplicating a Haar variable into two
independent coordinates: arbitrary algebraic path substitutions need not
preserve the Haar law. -/
noncomputable section
namespace LQG.Kinematics.Graph.Refine
open MeasureTheory
inductive Block where | empty | edge | pair (a b : Block)

namespace Block
def Config : Block → Type
  | .empty => Unit
  | .edge => SU2
  | .pair a b => a.Config × b.Config

@[instance_reducible] def sigma : (a : Block) → MeasurableSpace a.Config
  | .empty => inferInstanceAs (MeasurableSpace Unit)
  | .edge => su2Measurable
  | .pair a b =>
    letI := sigma a
    letI := sigma b
    inferInstanceAs (MeasurableSpace (a.Config × b.Config))

instance (a : Block) : MeasurableSpace a.Config := sigma a

def law : (a : Block) → Measure a.Config
  | .empty => Measure.dirac ()
  | .edge => H
  | .pair a b => (law a).prod (law b)

instance probability (a : Block) : IsProbabilityMeasure a.law := by
  induction a with
  | empty => change IsProbabilityMeasure (Measure.dirac ()); infer_instance
  | edge => exact su2Probability
  | pair a b ha hb =>
    change IsProbabilityMeasure (a.law.prod b.law)
    infer_instance
end Block

/-- The source of each arrow is the finer edge configuration. -/
inductive Move : Block → Block → Type where
  | id (a : Block) : Move a a
  | empty (a : Block) : Move a .empty
  | invert : Move .edge .edge
  | split : Move (.pair .edge .edge) .edge
  | forget (a b : Block) : Move (.pair a b) a
  | swap (a b : Block) : Move (.pair a b) (.pair b a)
  | assoc (a b c : Block) : Move (.pair (.pair a b) c) (.pair a (.pair b c))
  | unassoc (a b c : Block) : Move (.pair a (.pair b c)) (.pair (.pair a b) c)
  | tensor {a b c d : Block} : Move a b → Move c d → Move (.pair a c) (.pair b d)
  | seq {a b c : Block} : Move a b → Move b c → Move a c

namespace Move
def project {a b : Block} : Move a b → a.Config → b.Config
  | .id _ => _root_.id
  | .empty _ => fun _ => ()
  | .invert => @Inv.inv SU2 inferInstance
  | .split => contract
  | .forget _ _ => Prod.fst
  | .swap _ _ => Prod.swap
  | .assoc _ _ _ => fun x => (x.1.1,x.1.2,x.2)
  | .unassoc _ _ _ => fun x => ((x.1,x.2.1),x.2.2)
  | .tensor f g => Prod.map f.project g.project
  | .seq f g => g.project ∘ f.project

theorem preserves {a b : Block} (δ : Move a b) :
    MeasurePreserving δ.project a.law b.law := by
  induction δ with
  | id a => exact MeasurePreserving.id a.law
  | empty a =>
    constructor
    · exact measurable_const
    · change a.law.map (fun _ => ()) = Measure.dirac ()
      rw [Measure.map_const a.law (),measure_univ,one_smul]
  | invert => exact reverse_haar
  | split => exact contract_haar
  | forget a b => exact measurePreserving_fst
  | swap a b => exact Measure.measurePreserving_swap
  | assoc a b c => exact measurePreserving_prodAssoc a.law b.law c.law
  | unassoc a b c => exact (measurePreserving_prodAssoc a.law b.law c.law).symm _
  | tensor f g hf hg => exact hf.prod hg
  | seq f g hf hg => exact hg.comp hf

def pull {a b : Block} (δ : Move a b) : Lp ℂ 2 b.law →ₗᵢ[ℂ] Lp ℂ 2 a.law :=
  Lp.compMeasurePreservingₗᵢ ℂ _ δ.preserves

theorem pull_comp {a b c : Block} (δ : Move a b) (ε : Move b c) (ψ : Lp ℂ 2 c.law) :
    (δ.seq ε).pull ψ = δ.pull (ε.pull ψ) :=
  Lp.compMeasurePreserving_comp_apply ψ ε.preserves δ.preserves

theorem pull_rep {a b : Block} (δ : Move a b) (ψ : Lp ℂ 2 b.law) :
    δ.pull ψ =ᵐ[a.law] ψ ∘ δ.project := Lp.coeFn_compMeasurePreserving _ _

#print axioms preserves
#print axioms pull_comp
#print axioms pull_rep
end Move
end LQG.Kinematics.Graph.Refine
