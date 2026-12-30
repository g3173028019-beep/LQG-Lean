import LQG.Kinematics.ShearStabilizerBridge
/-! Genuine orientation-preserving ambient dilations. Together with the
quadratic shear these form the non-free affine group of a Wilson orbit. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.AffineOrbit
open PL Set MeasureTheory
open Symmetry (G)
set_option backward.isDefEq.respectTransparency false
def dil (b:ℝ) (p:Point):Point:=![p 0,p 1,Real.exp b*p 2]
theorem dil_add (b c:ℝ) (p:Point):dil b (dil c p)=dil (b+c) p:=by
  funext i;fin_cases i <;> simp [dil,Real.exp_add,mul_assoc]
theorem dil_zero (p:Point):dil 0 p=p:=by funext i;fin_cases i <;> simp [dil]
theorem analytic (b:ℝ):AnalyticOnNhd ℝ (dil b) univ:=by
  intro p _;apply analyticAt_pi_iff.mpr;intro i
  have ev (j:Fin 3):AnalyticAt ℝ (fun q:Point=>q j) p:=((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) j).toContinuousLinearMap).analyticAt p
  fin_cases i
  · exact ev 0
  · exact ev 1
  · exact analyticAt_const.mul (ev 2)
def homeo (b:ℝ):Point≃ₜPoint where
  toFun:=dil b
  invFun:=dil (-b)
  left_inv p:=by rw [dil_add,neg_add_cancel,dil_zero]
  right_inv p:=by rw [dil_add,add_neg_cancel,dil_zero]
  continuous_toFun:=continuousOn_univ.mp (analytic b).continuousOn
  continuous_invFun:=continuousOn_univ.mp (analytic (-b)).continuousOn
def scaleX (b:ℝ) (c:XGraph):XGraph:=⟨c.y,fun t=>Real.exp b*c.z t,c.ya,fun t ht=>analyticAt_const.mul (c.za t ht)⟩
def trackMap (b:ℝ):Track→Track
  | .X c=>.X (scaleX b c)
  | .Y x m k=>.Y x (Real.exp b*m) (Real.exp b*k)
  | .Z x y=>.Z x y
def time (b:ℝ):Track→ℝ→ℝ
  | .Z ..,t=>Real.exp b*t
  | _,t=>t
theorem phys (b:ℝ) (j:Track) (t:ℝ):point (trackMap b j) (time b j t)=dil b (point j t):=by
  cases j <;> funext i <;> fin_cases i <;> simp [point,dil,time,trackMap,scaleX] <;> ring
theorem onto (b:ℝ) (j:Track):Function.Surjective (time b j):=by
  cases j with
  | X _=>exact Function.surjective_id
  | Y x m k=>exact Function.surjective_id
  | Z x y=>intro u;refine ⟨u/Real.exp b,?_⟩;change Real.exp b*(u/Real.exp b)=u;field_simp
theorem supports (b:ℝ) (j:Track):support (trackMap b j)=dil b '' support j:=by
  ext p;constructor
  · rintro ⟨t,rfl⟩;obtain ⟨s,rfl⟩:=onto b j t;exact ⟨point j s,mem_range_self s,(phys b j s).symm⟩
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩;exact ⟨time b j s,phys b j s⟩
def D (b:ℝ):G:=⟨homeo b,⟨fun j=>⟨trackMap b j,supports b j⟩,fun j=>⟨trackMap (-b) j,supports (-b) j⟩⟩⟩
theorem dest_D (b:ℝ) (j:Track):Symmetry.dest (D b) j=trackMap b j:=support_injective ((Symmetry.dest_support (D b) j).trans (supports b j).symm)
theorem param_D (b:ℝ) (j:Track) (t:ℝ):Symmetry.param (D b) j t=time b j t:=by
  apply point_inj (trackMap b j);have e:=Symmetry.actual (D b) j t;rw [dest_D] at e;exact e.trans (phys b j t).symm
abbrev S (s:ℝ):G:=Symmetry.fiber (quad s)
def elem (a b:ℝ):G:=S a * D b
theorem formula (a b:ℝ) (p:Point):(elem a b).val p=![p 0,p 1,Real.exp b*p 2 + a*(p 0)^2]:=by
  change spatial (quad a) (dil b p)=_;funext i;fin_cases i <;> simp [spatial,quad,dil]
theorem elem_comp (a b c d:ℝ):elem a b*elem c d=elem (a+Real.exp b*c) (b+d):=by
  apply Subtype.ext;apply Homeomorph.ext;intro p
  change (elem a b).val ((elem c d).val p)=(elem _ _).val p
  simp only [formula,Real.exp_add];funext i;fin_cases i <;> simp <;> ring
theorem commute (b s:ℝ):D b*S s=S (Real.exp b*s)*D b:=by
  apply Subtype.ext;apply Homeomorph.ext;intro p
  change dil b (spatial (quad s) p)=spatial (quad _) (dil b p)
  funext i;fin_cases i <;> simp [dil,spatial,quad] <;> ring
#print axioms supports
#print axioms elem_comp
end LQG.Kinematics.Graph.Curved.Atlas.AffineOrbit

