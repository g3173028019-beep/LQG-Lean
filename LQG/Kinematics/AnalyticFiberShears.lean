import LQG.Kinematics.AnalyticCarrierAtlas
/-! Infinite-dimensional additive group of ambient analytic
diffeomorphisms: translate the two transverse directions by arbitrary
global analytic functions of x. This takes every affine or analytic
carrier to an actual carrier in the atlas; the parameter adjustment on
y-lines and z-lines is determined geometrically. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas
open PL Set
set_option backward.isDefEq.respectTransparency false
def sum (η θ:XGraph):XGraph:=⟨fun t=>η.y t+θ.y t,fun t=>η.z t+θ.z t,fun t ht=>(η.ya t ht).add (θ.ya t ht),fun t ht=>(η.za t ht).add (θ.za t ht)⟩
def neg (η:XGraph):XGraph:=⟨fun t=>-η.y t,fun t=>-η.z t,fun t ht=>(η.ya t ht).neg,fun t ht=>(η.za t ht).neg⟩
def zero:XGraph:=⟨fun _=>0,fun _=>0,analyticOnNhd_const,analyticOnNhd_const⟩
def spatial (η:XGraph) (p:Point):Point:=![p 0,p 1+η.y (p 0),p 2+η.z (p 0)]
theorem spatial_analytic (η:XGraph):AnalyticOnNhd ℝ (spatial η) univ:=by
  intro p _;apply analyticAt_pi_iff.mpr;intro i
  have ev (j:Fin 3):AnalyticAt ℝ (fun q:Point=>q j) p:=((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) j).toContinuousLinearMap).analyticAt p
  fin_cases i
  · exact ev 0
  · exact (ev 1).add ((η.ya _ (mem_univ _)).comp (ev 0))
  · exact (ev 2).add ((η.za _ (mem_univ _)).comp (ev 0))
theorem spatial_sum (η θ:XGraph) (p:Point):spatial η (spatial θ p)=spatial (sum η θ) p:=by
  funext i;fin_cases i <;> simp [spatial,sum] <;> ring
theorem spatial_zero (p:Point):spatial zero p=p:=by funext i;fin_cases i <;> simp [spatial,zero]
theorem neg_sum (η:XGraph):sum (neg η) η=zero:=XGraph.ext (funext fun _=>neg_add_cancel _) (funext fun _=>neg_add_cancel _)
theorem sum_neg (η:XGraph):sum η (neg η)=zero:=XGraph.ext (funext fun _=>add_neg_cancel _) (funext fun _=>add_neg_cancel _)
def diffeo (η:XGraph):Point≃ₜPoint where
  toFun:=spatial η
  invFun:=spatial (neg η)
  left_inv p:=by rw [spatial_sum,neg_sum,spatial_zero]
  right_inv p:=by rw [spatial_sum,sum_neg,spatial_zero]
  continuous_toFun:=continuousOn_univ.mp (spatial_analytic η).continuousOn
  continuous_invFun:=continuousOn_univ.mp (spatial_analytic (neg η)).continuousOn
def move (η:XGraph):Track→Track
  | .X c=>.X (sum c η)
  | .Y x m b=>.Y x m (b+η.z x-m*η.y x)
  | .Z x y=>.Z x (y+η.y x)
def reparam (η:XGraph):Track→ℝ→ℝ
  | .X _,t=>t
  | .Y x _ _,t=>t+η.y x
  | .Z x _,t=>t+η.z x
theorem geometric (η:XGraph) (j:Track) (t:ℝ):point (move η j) (reparam η j t)=spatial η (point j t):=by
  cases j <;> funext i <;> fin_cases i <;> simp [point,move,reparam,spatial,sum] <;> ring
def incident (η:XGraph) (p:Track×ℝ):Track×ℝ:=(move η p.1,reparam η p.1 p.2)
theorem incident_zero (p:Track×ℝ):incident zero p=p:=by
  rcases p with ⟨j,t⟩;cases j with
  | X c=>
    change (Track.X (sum c zero),t)=(Track.X c,t)
    apply congrArg (fun d:XGraph=>(Track.X d,t));apply XGraph.ext <;> funext u <;> simp [sum,zero]
  | Y x m b=>simp [incident,move,reparam,zero]
  | Z x y=>simp [incident,move,reparam,zero]
theorem incident_sum (η θ:XGraph) (p:Track×ℝ):incident η (incident θ p)=incident (sum η θ) p:=by
  rcases p with ⟨j,t⟩;cases j with
  | X c=>
    change (Track.X (sum (sum c θ) η),t)=(Track.X (sum c (sum η θ)),t)
    apply congrArg (fun d:XGraph=>(Track.X d,t));apply XGraph.ext <;> funext u <;> simp [sum] <;> ring
  | Y x m b=>simp [incident,move,reparam,sum];constructor <;> ring
  | Z x y=>simp [incident,move,reparam,sum];constructor <;> ring
def incidenceEquiv (η:XGraph):(Track×ℝ)≃(Track×ℝ) where
  toFun:=incident η
  invFun:=incident (neg η)
  left_inv p:=by rw [incident_sum,neg_sum,incident_zero]
  right_inv p:=by rw [incident_sum,sum_neg,incident_zero]
#print axioms diffeo
#print axioms geometric
#print axioms incidenceEquiv
end LQG.Kinematics.Graph.Curved.Atlas
