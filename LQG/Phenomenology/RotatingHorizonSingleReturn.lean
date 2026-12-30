import LQG.Phenomenology.RotatingHorizonAllColorChernoff
import LQG.Phenomenology.HorizonJointAreaLevel

/-! # A physical return puncture controls the subextensive-spin sector
A puncture of doubled colour c can fuse with the marked external c to the
vacuum. Its true cost is u√[c(c+2)], independent of k. No degeneracy factor
is inserted. Upper bounds use a zero angular tilt and hence no unphysical
factor growing with the moving external representation. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Finset Filter
open scoped BigOperators Topology
noncomputable section

theorem insert_return {k c:ℕ}(hc:c≤k){A u:ℝ}(hu:0<u)(hp:colorArea u c≤A):
    (micro k u hu (A-colorArea u c) 0:ℝ)≤micro k u hu A c:=by
  cases c with
  | zero=>simp [colorArea]
  | succ c=>
    have hA:0≤A:=(cArea_pos hu c).le.trans hp
    let f:=fun a d=>if colorArea u a≤A then (micro k u hu (A-colorArea u a) d:ℝ) else 0
    have hfun (a d:ℕ):0≤f a d:=by dsimp [f];split <;> positivity
    rw [micro_step k hu hA,ite_eq_right (by omega : c+1≠0),zero_add]
    calc _=f (c+1) (output (c+1) (c+1) 0):=by simp [f,hp,output,low]
         _≤∑j∈range (width k (c+1) (c+1)+1),f (c+1) (output (c+1) (c+1) j):=single_le_sum (fun j _=>hfun _ _) (by simp : 0∈range (width k (c+1) (c+1)+1))
         _≤edgeSum k (c+1) f:=single_le_sum (fun i _=>sum_nonneg (fun j _=>hfun _ _)) (mem_range.mpr (by omega : c<k))

theorem uniform_spin_upper {u β t:ℝ}(hu:0<u)(hb:0<β)(hr:classicalPressure u β=1)(ht:β<t):
    ∃C:ℝ,0<C ∧ ∀(k:ℕ)(A:ℝ)(c:ℕ),0≤A→c≤k→(micro k u hu A c:ℝ)≤C*exp (t*A):=by
  have hQ:classicalPressure u t<1:=hr ▸ classic_strict hu hb ht
  have hP(k:ℕ):tiltPressure k u t 0≤classicalPressure u t:=by
    have E:tiltPressure k u t 0=∑i∈range k,classicalTerm u t i:=by
      unfold tiltPressure;apply sum_congr rfl;intro i _;unfold classicalTerm;congr 1;simp [tiltCharacter] <;> ring
    rw [E];exact (classic_summable hu (hb.trans ht)).sum_le_tsum _ (fun j _=>(classic_pos _ _ _).le)
  refine ⟨(1-classicalPressure u t)⁻¹,inv_pos.mpr (sub_pos.mpr hQ),?_⟩
  intro k A c ha hc;simpa using tilted_micro_bound hu (hb.trans ht).le hQ k (hP k) A ha c hc

theorem small_charge_cost {ι:Type*}{l:Filter ι}{A:ι→ℝ}{c:ι→ℕ}(hA:Tendsto A l atTop)
    (hJ:Tendsto (fun i=>(c i:ℝ)/A i) l (𝓝 0)){u:ℝ}(hu:0<u):
    Tendsto (fun i=>colorArea u (c i)/A i) l (𝓝 0):=by
  have h2:=hA.const_div_atTop 2
  have H:=(hJ.add h2).const_mul u;rw [zero_add,mul_zero] at H
  apply squeeze_zero' _ _ H
  · filter_upwards [hA.eventually_gt_atTop 0] with i hi;unfold colorArea;positivity
  · filter_upwards [hA.eventually_gt_atTop 0] with i hi
    rw [←add_div,←mul_div_assoc];apply div_le_div_of_nonneg_right _ hi.le
    exact area_upper hu (le_refl (c i))

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.insert_return
#print axioms LQG.Phenomenology.Horizon.AllSpin.small_charge_cost
