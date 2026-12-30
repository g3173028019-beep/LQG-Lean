import LQG.SpinFoam.AngularParityPartners
import LQG.SpinFoam.GlobalAngularBranches

/-! Global angular classification on the genuine measured boundary. A
non-collinear triangle for every two free nodes distinguishes all four
star rapidities and forces their parity choices to agree. The explicit
Lorentzian 5:2 simplex meets the criterion at all six pairs. -/
namespace LQG.SpinFoam.AngularTriangle
open Complex Matrix GroupHessian Benchmark
noncomputable section
theorem centre_gram(T:Tet→Frame)(i j:Fin 4):rapidityGram (centre T) i j=rapidityGram T i j:=by
  unfold rapidityGram centre;rw [gauge_cosh,gauge_cosh,gauge_cosh]
theorem parity_star{R:Corners}{T:Tet→Frame}{s:Fin 4→ℂˣ}(k:∀a b,CompactFrame (R a b))(h:Star R T s):
    Star R (parityFrame ∘ T) (fun i=>mate (s i)):=by
  intro i
  simpa only [Function.comp_apply,parity_mul',parity_compact (k _ _),parity_diagonal] using congrArg parityFrame (h i)
attribute [local irreducible] rapidityGram ca cb plus
set_option maxHeartbeats 380000 in
theorem complete_pair{R:Corners}{T:Tet→Frame}(M:Matched R T)(k:∀a b,CompactFrame (R a b))
    (g:∀i j:Fin 4,i≠j→0<rapidityGram T i j)
    (X:Tet→Frame)(x:X∈realization R):
    (∀a,Signed (X a) (centre T a)) ∨ (∀a,Signed (X a) (parityFrame (centre T a))):=by
  have b:=centre_identity T
  have y:centre T∈realization R:=⟨b,centre_matched M⟩
  have z:parityFrame ∘ centre T∈realization R:=⟨by rw [Function.comp_apply,b,parity_compact compact_one],flip_matched y.2 k⟩
  obtain ⟨s,h⟩:=star_exists y
  apply all_same_branch y z h (parity_star k h) _ _ X x
  · intro i;obtain ⟨j,ne⟩:=exists_ne i
    exact star_split (R:=R) (T:=centre T) (i:=i) (j:=j) b k (by rw [centre_gram];exact g i j ne.symm) (s i) (h i)
  · exact fun i j e=>plus_nonzero (R:=R) (T:=T) M k i j e (g i j e)
theorem benchmark_all_grams(i j:Fin 4)(e:i≠j):0<rapidityGram frames i j:=by
  rcases lt_or_gt_of_ne e with l|l
  · rw [benchmark_gram i j l];norm_num
  · rw [gram_at_base,swap_last frames 0 i.succ j.succ,←gram_at_base,benchmark_gram j i l];norm_num
theorem benchmark_only_two(X:Tet→Frame)(x:X∈realization (corner data)):
    (∀a,Signed (X a) (centre frames a)) ∨ (∀a,Signed (X a) (parityFrame (centre frames a))):=
  complete_pair (all_angles_match data (fun e=>(wedge e).saturates) (fun e=>(wedge e).critical)) (compact_axes data) benchmark_all_grams X x
#print axioms complete_pair
#print axioms benchmark_only_two
end
end LQG.SpinFoam.AngularTriangle
