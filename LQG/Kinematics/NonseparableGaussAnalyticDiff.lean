import LQG.Kinematics.FivePetalSpinSupport
import LQG.Kinematics.CountableOrbitSupport
/-! Genuine nonseparability *after* both the Gauss constraint and the
entire regular real-analytic spatial diffeomorphism group have been
imposed. A family of sets of five actual closed Wilson petals changes its
high-valence first-jet modulus. No extended nonsmooth diffeomorphisms or
Hamiltonian averaging are used. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Tangents
open PL Set Orbits
open scoped Pointwise
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
theorem contributes {p:Orbits.Packet} {o:Orbits.Class} (h:reduce p o≠0):∃m∈p.support,cls m=o:=by
  by_contra! none;apply h;rw [read_class];apply Finset.sum_eq_zero;intro m hm;rw [if_neg (none m hm)]
theorem finite_per_orbit (o:Orbits.Class):Set.Finite {s:ℝ|rig (witness s) o≠0}:=by
  apply (finitely_fit o.out.support).subset
  intro s hit;obtain ⟨m,hm,c⟩:=contributes (show reduce (coeff (witness s)) o≠0 from hit)
  have hc:cls o.out=cls m:=(Quotient.out_eq o).trans c.symm
  obtain ⟨F,e⟩:=(same _ _).mp hc
  refine ⟨F,?_⟩;intro i;rw [←e]
  change (perm F) (flagAt s i 0)∈m.support.map (perm F).toEmbedding
  exact Finset.mem_map.mpr ⟨_,all_marked hm i,rfl⟩
theorem nonseparable:¬TopologicalSpace.SeparableSpace physicalGauss:=by
  intro h;letI:=h;obtain ⟨R,count,sub⟩:=separable_carrier physicalGauss
  have covers:(Set.univ:Set ℝ)⊆⋃o∈R,{s:ℝ|rig (witness s) o≠0}:=by
    intro s _
    have used:∃o:Orbits.Class,rig (witness s) o≠0:=by
      by_contra! all;apply survives_five s;ext o;exact all o
    obtain ⟨o,ho⟩:=used
    have mem:o∈R:=sub (quotientImage (witness s)) (show o∈Function.support (((quotientImage (witness s)).val):Orbits.Class→ℂ) from ho)
    exact mem_iUnion_of_mem o (mem_iUnion_of_mem mem ho)
  exact not_countable (Set.countable_univ_iff.mp ((count.biUnion (fun o _=>(finite_per_orbit o).countable)).mono covers))
#print axioms finite_per_orbit
#print axioms nonseparable
end LQG.Kinematics.Graph.AnalyticLines.Tangents
