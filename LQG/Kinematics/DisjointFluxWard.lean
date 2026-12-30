import LQG.Kinematics.FluxAxisGauge
import LQG.Kinematics.JointFluxLinear
/-! Local Gauss invariance forbids cancellations of divergent variances
between disjoint surface patches. The domain of their sum on singlets is
exactly the intersection, and the two flux-excited vectors are orthogonal.
We do not assume statistical independence of arbitrary Gauss states. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Reflection
open SpinAxis Spatial Joint Wilson
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable (n:Plane) (d:Point→Direction)
theorem sign_twice (S:Set Point) (a:Point→ℝ) : signProfile S (signProfile S a)=a:=by
  funext p;by_cases h:p∈S <;> simp [signProfile,h]
theorem sign_transport (S:Set Point) (a:Point→ℝ) (t:ℝ) (v:GlobalH):
    spatialGauge (flipGauge d S) (weighted n d a t v)=weighted n d (signProfile S a) t (spatialGauge (flipGauge d S) v):=by
  have h:=covariance n (flipGauge d S) (fun p=>curve (d p) (signProfile S a p*t)) v
  rw [conjugate_profile,sign_twice] at h;exact h
theorem sign_graph {a:Point→ℝ} {v w:GlobalH} (h:graphPair n d a v w) (S:Set Point):
    graphPair n d (signProfile S a) (spatialGauge (flipGauge d S) v) (spatialGauge (flipGauge d S) w) := by
  let G:=spatialGauge (flipGauge d S)
  have D:=(graph_iff n d a v w).mp h
  have R:=(G.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) D
  change HasDerivAt (fun t=>G (weighted n d a t v)) (G (Complex.I • w)) 0 at R
  apply (graph_iff n d ..).mpr
  simpa only [G,sign_transport,map_smul] using R
def plus (a b:Point→ℝ):Point→ℝ:=fun p=>a p+b p
def minus (a b:Point→ℝ):Point→ℝ:=fun p=>a p-b p

theorem flip_sum {a b:Point→ℝ} (disj:∀p,b p≠0→a p=0):
    signProfile (Function.support b) (plus a b)=minus a b:=by
  funext p;by_cases h:b p=0 <;> simp [signProfile,Function.mem_support,h,plus,minus,disj]
theorem separated_domain {a b:Point→ℝ} (disj:∀p,b p≠0→a p=0) (v:fixedSpace):
    v.val∈(Spectrum.generator n d (plus a b)).domain ↔
      v.val∈(Spectrum.generator n d a).domain ∧ v.val∈(Spectrum.generator n d b).domain := by
  constructor
  · intro h
    let y:=Spectrum.generator n d (plus a b) ⟨v.val,h⟩
    have H:graphPair n d (plus a b) v.val y:=of_domain n d ⟨v.val,h⟩
    have K:=sign_graph n d H (Function.support b)
    rw [v.property,flip_sum disj] at K
    have A:=graph_linear n d H K (1/2) (1/2)
    have B:=graph_linear n d H K (1/2) (-(1/2))
    have e₁:(fun p=>1/2*plus a b p+1/2*minus a b p)=a:=by funext p;unfold plus minus;ring
    have e₂:(fun p=>1/2*plus a b p+ -(1/2)*minus a b p)=b:=by funext p;unfold plus minus;ring
    rw [e₁] at A;rw [e₂] at B
    exact ⟨(domain_of_graph n d A).choose,(domain_of_graph n d B).choose⟩
  · rintro ⟨ha,hb⟩
    have A:=of_domain n d (a:=a) ⟨v.val,ha⟩
    have B:=of_domain n d (a:=b) ⟨v.val,hb⟩
    have C:=graph_linear n d A B 1 1
    simp only [one_mul] at C
    exact (domain_of_graph n d C).choose

theorem separated_orthogonal {a b:Point→ℝ} (disj:∀p,b p≠0→a p=0)
    (u:(Spectrum.generator n d a).domain) (v:(Spectrum.generator n d b).domain) (hu:u.val∈fixedSpace) (hv:v.val∈fixedSpace):
    inner ℂ (Spectrum.generator n d a u) (Spectrum.generator n d b v)=0 := by
  let S:=Function.support b;let G:=spatialGauge (flipGauge d S)
  let x:=Spectrum.generator n d a u;let y:=Spectrum.generator n d b v
  have A:graphPair n d a u.val x:=of_domain n d u
  have B:graphPair n d b v.val y:=of_domain n d v
  have ex:signProfile S a=a:=by funext p;by_cases h:b p=0 <;> simp [signProfile,S,Function.mem_support,h,disj]
  have ey:signProfile S b=fun p=> -b p:=by funext p;by_cases h:b p=0 <;> simp [signProfile,S,Function.mem_support,h]
  have E:=sign_graph n d A S;rw [hu _,ex] at E
  have F:=sign_graph n d B S;rw [hv _,ey] at F
  have N:=graph_linear n d B B 0 (-1);simp only [zero_mul,neg_one_mul,zero_add,Complex.ofReal_zero,Complex.ofReal_neg,Complex.ofReal_one,zero_smul,neg_one_smul] at N
  have gx:G x=x:=Diagonal.unique _ _ E A
  have gy:G y= -y:=Diagonal.unique _ _ F N
  have same:=G.inner_map_map x y
  rw [gx,gy,inner_neg_right] at same
  change inner ℂ x y=0
  linear_combination -same/2
#print axioms separated_domain
#print axioms separated_orthogonal
end LQG.Kinematics.Graph.PL.Surface.Reflection
