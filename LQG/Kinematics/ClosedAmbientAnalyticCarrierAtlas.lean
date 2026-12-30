import LQG.Kinematics.IntrinsicClosedCircleCrossings
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Interval.Set.Infinite
/-! Unparametrized closed carriers in the ambient analytic diffeomorphism orbit of the
unit circle. Distinct carriers meet in only finitely many actual spatial points,
not just for a generic relative embedding or a particular rotation. Analytic
continuation is applied in BOTH directions; no ambient line clock on a compact
circle, global inverse angle, or transversality assumption is needed. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.CircleCrossings.ClosedAtlas
open Set PL
set_option backward.isDefEq.respectTransparency false
def arc (s : ℝ) : Point := ![Real.cos s,Real.sin s,0]
theorem arc_analytic : AnalyticOnNhd ℝ arc univ := by
  intro t _
  apply analyticAt_pi_iff.mpr;intro i;fin_cases i
  · exact Real.analyticAt_cos
  · exact Real.analyticAt_sin
  · exact analyticAt_const
theorem arc_circle (s : ℝ) : arc s∈circle := ⟨Real.cos_sq_add_sin_sq _,rfl⟩
def window : Set ℝ := Icc (-Real.pi) Real.pi
theorem covered : arc '' window = circle := by
  ext p;constructor
  · rintro ⟨t,_,rfl⟩;exact arc_circle _
  · rintro ⟨h,z⟩
    let u : ℂ:=⟨p 0,p 1⟩
    have n : ‖u‖=1 := by
      have q : ‖u‖^2=1 := by rwa [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
      nlinarith [norm_nonneg u]
    have nz:u≠0:=by intro e;simpa [e] using n
    refine ⟨u.arg,⟨(Complex.neg_pi_lt_arg u).le,Complex.arg_le_pi u⟩,?_⟩
    funext i;fin_cases i
    · change Real.cos u.arg=u.re;simp [Complex.cos_arg nz,n]
    · change Real.sin u.arg=u.im;simp [Complex.sin_arg,n]
    · exact z.symm

theorem circle_infinite : circle.Infinite := by
  intro hf
  apply (Icc_infinite (show (-1:ℝ)<1 by norm_num))
  apply (hf.image (fun p=>p 0)).subset
  rintro x ⟨lo,hi⟩
  have n : 0≤1-x^2:=by nlinarith [mul_nonneg (show 0≤x+1 by linarith) (show 0≤1-x by linarith)]
  exact ⟨![x,Real.sqrt (1-x^2),0],⟨by change x^2+Real.sqrt (1-x^2)^2=1;rw [Real.sq_sqrt n];ring,rfl⟩,rfl⟩

def carrier (F:Diff) : Set Point := F.val '' circle
def param (F:Diff) (s:ℝ):Point:=F.val (arc s)
theorem param_analytic (F:Diff):AnalyticOnNhd ℝ (param F) univ :=
  F.property.1.comp arc_analytic (mapsTo_univ _ _)
theorem covered_image (F:Diff): param F '' window=carrier F:=by
  change (F.val ∘ arc) '' window=F.val '' circle
  rw [←image_image,covered]
theorem image_infinite (F:Diff): (carrier F).Infinite := circle_infinite.image F.val.injective.injOn
theorem membership (F:Diff) (p:Point):p∈carrier F ↔ F.val.symm p∈circle:=by
  constructor
  · rintro ⟨t,ht,rfl⟩;simpa using ht
  · intro h;exact ⟨F.val.symm p,h,F.val.apply_symm_apply _⟩

/-- Finite coincidence on a compact parameter window whenever the entire
first support fails to lie in the second. -/
theorem param_hits (F G:Diff) (missing : ¬carrier F ⊆ carrier G)
    {K:Set ℝ} (hk:IsCompact K) : {s | s∈K ∧ param F s∈carrier G}.Finite := by
  let h:=fun s=>G.val.symm (param F s)
  have analytic : AnalyticOnNhd ℝ h univ:=G.property.2.comp (param_analytic F) (mapsTo_univ _ _)
  have coord (i:Fin 3):AnalyticOnNhd ℝ (fun s=>h s i) univ:=
    fun t ht=>analyticAt_pi_iff.mp (analytic t ht) i
  let a:=fun s=>(h s 0)^2+(h s 1)^2
  have both : ¬ (a=(fun _=>1) ∧ (fun s=>h s 2)=(fun _=>0)) := by
    rintro ⟨x,y⟩;apply missing;intro p hp
    rw [←covered_image] at hp;obtain ⟨s,_,rfl⟩:=hp
    exact (membership ..).mpr ⟨congrFun x s,congrFun y s⟩
  by_cases e:a=(fun _=>1)
  · have z:(fun s=>h s 2)≠(fun _=>0):=fun v=>both ⟨e,v⟩
    apply (Curved.analytic_coincidences (coord 2) analyticOnNhd_const z hk).subset
    intro s hs;exact ⟨hs.1,((membership ..).mp hs.2).2⟩
  · have radial:AnalyticOnNhd ℝ a univ:=((coord 0).pow 2).add ((coord 1).pow 2)
    apply (Curved.analytic_coincidences radial analyticOnNhd_const e hk).subset
    intro s hs;exact ⟨hs.1,((membership ..).mp hs.2).1⟩

private theorem finite_one (F G:Diff) (ne:¬carrier F⊆carrier G) :
    (carrier F∩carrier G).Finite:=by
  apply ((param_hits F G ne (K:=window) isCompact_Icc).image (param F)).subset
  rintro p ⟨hf,hg⟩;rw [←covered_image] at hf;obtain ⟨s,hs,rfl⟩:=hf
  exact ⟨s,⟨hs,hg⟩,rfl⟩
theorem compact_intersection (F G:Diff) (ne:carrier F≠carrier G) :
    (carrier F∩carrier G).Finite:=by
  by_cases inc:carrier F⊆carrier G
  · rw [inter_comm];exact finite_one G F (fun rev=>ne (Subset.antisymm inc rev))
  · exact finite_one F G inc
theorem no_proper_inclusion {F G:Diff} (inc:carrier F⊆carrier G):carrier F=carrier G:=by
  by_contra ne
  apply image_infinite F
  exact (compact_intersection F G ne).subset (fun p h=>⟨h,inc h⟩)
theorem finite_contacts_on_arc {F G:Diff} (ne:carrier F≠carrier G)
    {K:Set ℝ} (h:IsCompact K):{s|s∈K ∧ param F s∈carrier G}.Finite :=
  param_hits F G (fun inc=>ne (no_proper_inclusion inc)) h
#print axioms covered
#print axioms compact_intersection
#print axioms no_proper_inclusion
#print axioms finite_contacts_on_arc
end LQG.Kinematics.Graph.AnalyticLines.CircleCrossings.ClosedAtlas
