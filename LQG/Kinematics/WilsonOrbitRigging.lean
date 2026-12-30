import LQG.Kinematics.TranslatedSpinLoops
import Mathlib.Analysis.InnerProductSpace.l2Space
/-! Distributional orbit counting gives a nonzero reduced Hilbert space
in contrast to atomless parameter averaging. For the concrete gauge-
invariant family of vertical translates of colored triangular loops, one
nonzero half-integer color survives per orbit. The group here is the
spatial vertical translation subgroup, not all spatial diffeomorphisms. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Wilson
open MeasureTheory Finset
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false

abbrev Packet := Label →₀ ℂ
abbrev ColorH := lp (fun _:ℕ=>ℂ) 2
def kin : Packet →ₗ[ℂ] Hilbert := Finsupp.linearCombination ℂ colored
def colorKet (i:Label) : ColorH := lp.single 2 i.1 1
def reduced : Packet →ₗ[ℂ] ColorH := Finsupp.linearCombination ℂ colorKet

theorem orbit_pair (i j:Label) :
    HasSum (fun t:ℝ=>inner ℂ (trans t (colored i)) (colored j)) (inner ℂ (colorKet i) (colorKet j)) := by
  have overlap (t:ℝ) : inner ℂ (trans t (colored i)) (colored j)=
      if (i.1,t+i.2)=j then 1 else 0 := by rw [color_shift]; exact orthonormal_iff_ite.mp colored_orthonormal _ _
  let gap := j.2-i.2
  have off (t:ℝ) (ne:t≠gap) : inner ℂ (trans t (colored i)) (colored j)=0 := by
    rw [overlap,ite_eq_right]; intro eq
    have e : t+i.2=j.2 := congrArg Prod.snd eq
    exact ne (by dsimp [gap]; linarith)
  have diag : inner ℂ (trans gap (colored i)) (colored j)=inner ℂ (colorKet i) (colorKet j) := by
    rw [overlap]; unfold colorKet; rw [lp.inner_single_left,lp.coeFn_single,RCLike.inner_apply]
    by_cases c:i.1=j.1
    · have pair : (i.1,gap+i.2)=j := Prod.ext c (by dsimp [gap]; ring)
      rw [ite_eq_left pair]; simp [c]
    · have pair : (i.1,gap+i.2)≠j := fun eq=>c (@congrArg Label ℕ (i.1,gap+i.2) j Prod.fst eq)
      rw [ite_eq_right pair]; simp [c,Pi.single_eq_of_ne]
  rw [←diag]; exact hasSum_single gap off

private theorem expand {X:Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (A B:Label→X) (u v:Packet) :
    inner ℂ (Finsupp.linearCombination ℂ A u) (Finsupp.linearCombination ℂ B v) =
    ∑ i∈u.support,∑ j∈v.support,star (u i)*(v j)*inner ℂ (A i) (B j) := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    Finset.mul_sum,mul_assoc,Complex.star_def]
  rw [Finset.sum_comm]; simp_rw [mul_left_comm (v _) ((starRingEnd ℂ) (u _))]

private theorem slide_packet (t:ℝ) (u:Packet) :
    trans t (kin u)=Finsupp.linearCombination ℂ (fun i=>trans t (colored i)) u := by
  simp only [kin,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]

theorem orbit_counting (u v:Packet) :
    HasSum (fun t:ℝ=>inner ℂ (trans t (kin u)) (kin v)) (inner ℂ (reduced u) (reduced v)) := by
  simp only [slide_packet]; simp only [kin,reduced,expand]
  let f (i j:Label) (t:ℝ) := star (u i)*v j*inner ℂ (trans t (colored i)) (colored j)
  let a (i j:Label) := star (u i)*v j*inner ℂ (colorKet i) (colorKet j)
  have row (i:Label) : HasSum (fun t:ℝ=>∑j∈v.support,f i j t) (∑j∈v.support,a i j) :=
    hasSum_sum (f:=f i) (a:=a i) (s:=v.support) (fun j _=>(orbit_pair i j).mul_left (star (u i)*v j))
  exact hasSum_sum (f:=fun i t=>∑j∈v.support,f i j t) (a:=fun i=>∑j∈v.support,a i j) (s:=u.support) (fun i _=>row i)

theorem orbit_tsum (u v:Packet) : (∑'t:ℝ,inner ℂ (trans t (kin u)) (kin v))=inner ℂ (reduced u) (reduced v) :=
  (orbit_counting u v).tsum_eq

theorem null_iff (u:Packet) : (∑'t:ℝ,inner ℂ (trans t (kin u)) (kin u))=0 ↔ reduced u=0 := by
  rw [orbit_tsum,inner_self_eq_zero]

theorem reduced_at (u:Packet) (n:ℕ) : reduced u n = ∑ i∈u.support, if i.1=n then u i else 0 := by
  classical
  simp only [reduced,Finsupp.linearCombination_apply,Finsupp.sum,lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,
    colorKet,lp.coeFn_single,smul_eq_mul]
  apply Finset.sum_congr rfl; intro i _
  by_cases h:i.1=n
  · simp [h]
  · simp [h,Pi.single_eq_of_ne (Ne.symm h)]

theorem all_colors : (LinearMap.range reduced).topologicalClosure=⊤ := by
  apply (LinearMap.range reduced).topologicalClosure_eq_top_iff.mpr; apply bot_unique
  intro v h
  have each (n:ℕ) : v n=0 := by
    have mem : colorKet (n,0)∈LinearMap.range reduced := ⟨Finsupp.single (n,0) 1,by simp [reduced]⟩
    have z := (Submodule.mem_orthogonal _ _).mp h _ mem
    change inner ℂ (lp.single 2 n (1:ℂ)) v=0 at z
    simpa [lp.inner_single_left,RCLike.inner_apply] using z
  change v=0
  ext n; exact each n

#print axioms orbit_counting
#print axioms null_iff
#print axioms all_colors
end LQG.Kinematics.Graph.PL.Wilson
