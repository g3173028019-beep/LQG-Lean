import LQG.Continuum.HypercubeStarTopology
import LQG.Continuum.HaarPathIntegral
/-! Seven independent pinned Haar frame variables enter twenty-four *shared*
corner distances. A three-tree bound reduces their absolute joint integral
to a one-kernel L³ integral; no product measure on the 24 edges is used. -/
noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace LQG.Continuum.CubeStar
open HaarPath
variable {G:Type*}[Group G]
def edgeValue (k:G→ℝ≥0∞)(v:Half→G)(e:Edge):ℝ≥0∞:=k ((v e.1)⁻¹*v e.2)
def pin (x:Fin 7→G):Half→G:=Fin.cases 1 x
def star (k:G→ℝ≥0∞)(x:Fin 7→G):ℝ≥0∞:=∏e∈edges,edgeValue k (pin x) e
theorem canon_value {k:G→ℝ≥0∞}(s:∀g,k g⁻¹=k g)(v:Half→G)(a b:Half):
 edgeValue k v (canon a b)=k ((v a)⁻¹*v b):=by
  by_cases e:a≤b
  · simp [canon,e,edgeValue]
  · simp only [canon,e,↓reduceIte,edgeValue]
    simpa using s ((v a)⁻¹*v b)
theorem route_walk {k:G→ℝ≥0∞}(s:∀g,k g⁻¹=k g)(v:Half→G):
 ∀n a (y:Fin n→Half),((route n a y).map (edgeValue k v)).prod=walk k n (v a) (fun i=>v (y i))
 | 0,_,_=>rfl
 | n+1,a,y=>by
   rw [route, List.map_cons,List.prod_cons,canon_value s,route_walk s v];rfl
def trail (k:G→ℝ≥0∞)(b:Fin 3)(x:Fin 7→G):ℝ≥0∞:=walk k 7 1 (fun i=>x (order b i))
theorem triple (a b c:ℝ≥0∞):a*b*c≤a^3+b^3+c^3:=by
  let m:=max a (max b c)
  have A:a≤m:=le_max_left ..;have B:b≤m:=(le_max_left ..).trans (le_max_right ..)
  have C:c≤m:=(le_max_right ..).trans (le_max_right ..)
  apply le_trans (show a*b*c≤m*m*m by gcongr)
  rw [show m*m*m=m^3 by ring]
  have E:m=a ∨ m=b ∨ m=c:=by
    by_cases p:a≤max b c
    · dsimp [m];rw [max_eq_right p];by_cases q:b≤c
      · exact Or.inr (Or.inr (max_eq_right q))
      · exact Or.inr (Or.inl (max_eq_left (le_of_not_ge q)))
    · exact Or.inl (max_eq_left (le_of_not_ge p))
  rcases E with e|e|e
  · rw [e];calc _=a^3+0+0:=by simp
                _≤_:=by gcongr <;>exact bot_le
  · rw [e];calc _=0+b^3+0:=by simp
                _≤_:=by gcongr <;>exact bot_le
  · rw [e];calc _=0+0+c^3:=by simp
                _≤_:=by gcongr <;>exact bot_le
theorem coupled_bound (k:G→ℝ≥0∞)(h:∀g,k g≤1)(s:∀g,k g⁻¹=k g)(x:Fin 7→G):
 star k x≤trail k 0 x^3+trail k 1 x^3+trail k 2 x^3:=by
  have E(b:Fin 3):((chain b).map (edgeValue k (pin x))).prod=trail k b x:=by
    rw [chain,route_walk s];rfl
  have R:(remainder.map (edgeValue k (pin x))).prod≤1:=by
    change _*(_*(_*1))≤1
    apply (mul_le_mul' (h _) (mul_le_mul' (h _) (mul_le_mul' (h _) le_rfl))).trans_eq
    simp
  rw [star,factorization,E,E,E]
  exact ((mul_le_mul' le_rfl R).trans_eq (mul_one _)).trans (triple _ _ _)
theorem walk_power (k:G→ℝ≥0∞):∀n (a:G)(y:Fin n→G),
 (walk k n a y)^3=walk (fun g=>k g^3) n a y
 | 0,_,_=>by simp [walk]
 | n+1,a,y=>by rw [walk,walk,mul_pow,walk_power k]
variable [MeasurableSpace G][MeasurableMul₂ G][MeasurableInv G]
theorem joint_majorant (μ:Measure G)[SigmaFinite μ][μ.IsMulLeftInvariant]
 (k:G→ℝ≥0∞)(hm:Measurable k)(h:∀g,k g≤1)(s:∀g,k g⁻¹=k g):
 (∫⁻x,star k x ∂(Measure.pi fun _:Fin 7=>μ))≤
 (∫⁻t,k t^3 ∂μ)^7+(∫⁻t,k t^3 ∂μ)^7+(∫⁻t,k t^3 ∂μ)^7:=by
  have W(b:Fin 3):Measurable (trail k b):= (joint k hm 7).comp (measurable_const.prodMk
      (Measurable.of_eval (fun i:Fin 7=>measurable_pi_apply (order b i))))
  have I(b:Fin 3):(∫⁻x,trail k b x^3 ∂(Measure.pi fun _:Fin 7=>μ))=(∫⁻t,k t^3 ∂μ)^7:=by
    unfold trail;simp_rw [walk_power];exact permutation_int μ _ (hm.pow_const 3) 7 1 (perm b)
  apply (lintegral_mono (coupled_bound k h s)).trans_eq
  rw [lintegral_add_left (f:=fun x=>trail k 0 x^3+trail k 1 x^3) (((W 0).pow_const 3).add ((W 1).pow_const 3)),lintegral_add_left (f:=fun x=>trail k 0 x^3) ((W 0).pow_const 3),I,I,I]
#print axioms joint_majorant
end LQG.Continuum.CubeStar
