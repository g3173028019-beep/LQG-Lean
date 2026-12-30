import LQG.Kinematics.LocalFluxOrbit
import LQG.Kinematics.NonseparableGauss
/-! The Haar mean of the spatial Weyl orbit of a positive-spin puncture
is the zero Hilbert vector. This uses actual compact-group one-edge Haar
integration with both split-edge holonomies, not a derivative ansatz. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory Spin Spin.PW Finset
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false

theorem scalar_spin_zero (s:Label) (h:s.twiceJ=0) (u:SU2) : coefficient s u=1 := by
  obtain ⟨n,l,r⟩:=s; change n=0 at h; subst n
  have one (j:I 0) : j=0 := by apply Fin.ext; have q:=j.isLt; change j.val<1 at q; change j.val=0; omega
  have hl:=one l; have hr:=one r
  rw [hl,hr]; simpa [character,Matrix.trace,Matrix.diag_apply,I,coefficient] using spin0_character u

theorem nontrivial_mean (s:Label) (h:s.twiceJ≠0) :
    (∫ u,coefficient s u ∂H)=0 := by
  let z : Label:=⟨0,0,0⟩
  have ne : s≠z := by intro e; exact h (congrArg Label.twiceJ e)
  simpa only [scalar_spin_zero z rfl,star_one,mul_one,ite_eq_right ne] using schur_label s z

theorem avg_one {J:Finset Segment} (i:Atoms J) (s:Atoms J→Label) (h:(s i).twiceJ≠0) :
    (∫ g,currOne i (graphCoefficient _ s) g ∂H)=0 := by
  ext z
  rw [ContinuousMap.integral_apply ((currOne i _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  let C:=∏ e∈univ.erase i,coefficient (s e) (z.1 e)
  let x:=z.2.1 i; let y:=z.2.2 i
  have atg (g:SU2) : currOne i (graphCoefficient _ s) g z=coefficient (s i) (x*g*y)*C := by
    change (∏ e,coefficient (s e) (replaceOne i (g,z) e))=_
    have hz : ∏e ∈ univ.erase i,coefficient (s e) (replaceOne i (g,z) e)=C := by
      apply Finset.prod_congr rfl; intro e he
      simp only [replaceOne,Function.update_of_ne (ne_of_mem_erase he)]
    rw [←mul_prod_erase univ (fun e=>coefficient (s e) (replaceOne i (g,z) e)) (mem_univ i),hz,replaceOne,Function.update_self]
  simp only [atg,integral_mul_const]
  have m : MeasurePreserving (fun g:SU2=>x*g*y) H H :=
    (measurePreserving_mul_right H y).comp (measurePreserving_mul_left H x)
  have hm := integral_map m.measurable.aemeasurable
    ((coefficientC (s i)).continuous.aestronglyMeasurable (μ:=H.map (fun g:SU2=>x*g*y)))
  rw [m.map_eq] at hm
  change (∫g,coefficient (s i) (x*g*y) ∂H)*C=0
  change (∫g,coefficient (s i) g ∂H)=(∫g,coefficient (s i) (x*g*y) ∂H) at hm
  rw [←hm,nontrivial_mean _ h,zero_mul]

theorem avg_cylinder {J:Finset Segment} {i:Atoms J} {n:Plane} {p:Point} (pick:Isolates J i n p)
    (s:Atoms J→Label) (h:(s i).twiceJ≠0) :
    (∫g,U n (spike p g) (finitePull J (embed (graphCoefficient _ s))) ∂H)=0 := by
  simp_rw [orbitOne pick]
  have m: Integrable (currOne i (graphCoefficient _ s)) H :=
    (currOne i _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [(fromJoint n J).integral_comp_comm m,avg_one i s h,map_zero]

#print axioms nontrivial_mean
#print axioms avg_cylinder
end LQG.Kinematics.Graph.PL.Surface
