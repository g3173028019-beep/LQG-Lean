import LQG.Kinematics.InfiniteGraphLoops
import LQG.Kinematics.PathAtlasMeasure

/-! A spatial 3D example with cycles: all positively oriented coordinate
links on the actual integer lattice (physical spacing 2^{-level}). Every
coarse link has two distinct children; new transverse links are integrated
out rather than assumed absent. -/
noncomputable section
namespace LQG.Kinematics.Graph.Cubic
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Infinite
abbrev Vertex := Fin 3 → ℤ
abbrev Edge := Fin 3 × Vertex
def next (i : Fin 3) (v : Vertex) (j : Fin 3) : ℤ := v j + if i=j then 1 else 0
def twice (v : Vertex) (j : Fin 3) : ℤ := 2*v j
def lattice : Graph Vertex Edge := ⟨Prod.snd,fun p => next p.1 p.2⟩
def child (e : Edge) (b : Fin 2) : Edge :=
  (e.1,fun j => 2*e.2 j + if j=e.1 then (b.val : ℤ) else 0)

private theorem bit_unique (l r : ℤ) (a b : Fin 2)
    (e : 2*l+(a.val:ℤ)=2*r+(b.val:ℤ)) : a=b := by
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num at e; omega)

theorem child_injective : Function.Injective (fun q : Edge × Fin 2 => child q.1 q.2) := by
  rintro ⟨⟨i,v⟩,a⟩ ⟨⟨j,w⟩,b⟩ h
  have hax := congrArg Prod.fst h
  change i=j at hax; subst j
  have he (k : Fin 3) : 2*v k + (if k=i then (a.val:ℤ) else 0) = 2*w k + (if k=i then (b.val:ℤ) else 0) :=
    congrFun (congrArg Prod.snd h) k
  have hab := bit_unique (v i) (w i) a b (by simpa using he i)
  subst b; have eq : v=w := by
    funext k; have e := he k; omega
  subst w; rfl

theorem child_endpoints (e : Edge) :
    lattice.source (child e 0) = twice (lattice.source e) ∧
    lattice.target (child e 0) = lattice.source (child e 1) ∧
    lattice.target (child e 1) = twice (lattice.target e) := by
  constructor
  · funext j; simp [lattice,child,twice]
  constructor <;> funext j <;> by_cases hj : j=e.1 <;> simp [lattice,child,twice,next,hj,Ne.symm,eq_comm] <;> omega

def physical (level : ℕ) (v : Vertex) (j : Fin 3) : ℝ := (v j : ℝ) / 2^level
theorem physical_double (n : ℕ) (v : Vertex) : physical (n+1) (twice v) = physical n v := by
  funext i; simp only [physical,twice,Int.cast_mul,Int.cast_ofNat,pow_succ]; ring_nf

def coarse (u : Edge → SU2) (e : Edge) := u (child e 0) * u (child e 1)

theorem coarse_gauge (u : Edge → SU2) (g : Vertex → SU2) :
    coarse (lattice.gauge g u) = lattice.gauge (g ∘ twice) (coarse u) := by
  funext e
  have h := child_endpoints e
  simp only [coarse,Graph.gauge,h.1,h.2.1,h.2.2,Function.comp_apply,mul_assoc,inv_mul_cancel_left]

theorem reindex {T I : Type*} (p : I ↪ T) :
    MeasurePreserving (fun u : T → SU2 => fun i => u (p i)) (edgeLaw T) (edgeLaw I) := by
  have hind := (iIndepFun_infinitePi (P := fun _ : T => H)
    (X := fun _ (u : SU2) => u) (fun _ => measurable_id)).precomp p.injective
  have m (i : I) : HasLaw (fun u : T → SU2 => u (p i)) H (edgeLaw T) :=
    (measurePreserving_eval_infinitePi (fun _ : T => H) (p i)).hasLaw
  have hm : Measurable (fun u : T → SU2 => fun i => u (p i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (p i)
  exact ⟨hm,(hind.hasLaw_infinitePi m hm.aemeasurable).map_eq⟩

theorem coarse_haar : MeasurePreserving coarse (edgeLaw Edge) (edgeLaw Edge) := by
  let idx : Edge × Fin 2 ↪ Edge := ⟨_,child_injective⟩
  let k : (Edge×Fin 2 → SU2) ≃ᵐ (Edge → Fin 2 → SU2) := MeasurableEquiv.curry _ _ _
  have regroup : MeasurePreserving k (edgeLaw (Edge×Fin 2)) (infinitePi fun _:Edge => edgeLaw (Fin 2)) :=
    ⟨k.measurable,infinitePi_map_curry (fun (_:Edge) (_:Fin 2) => H)⟩
  have pair : MeasurePreserving (fun q : Fin 2 → SU2 => q 0*q 1) (edgeLaw (Fin 2)) H := by
    simpa [edgeLaw,infinitePi_eq_pi,graphHaar,Infinite.ordered] using Infinite.ordered_Haar 1
  have probs := infinitePi_map_pi (fun _:Edge => edgeLaw (Fin 2)) (fun _:Edge => pair.measurable)
  simp_rw [pair.map_eq] at probs
  have hp : MeasurePreserving (fun q : Edge → Fin 2 → SU2 => fun i => q i 0*q i 1)
      (infinitePi fun _:Edge => edgeLaw (Fin 2)) (edgeLaw Edge) :=
    ⟨measurable_pi_iff.mpr (fun i => pair.measurable.comp (measurable_pi_apply i)),probs⟩
  exact hp.comp (regroup.comp (reindex idx))

#print axioms child_injective
#print axioms coarse_gauge
#print axioms coarse_haar
end LQG.Kinematics.Graph.Cubic
