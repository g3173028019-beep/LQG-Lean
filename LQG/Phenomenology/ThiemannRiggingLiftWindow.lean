import LQG.Phenomenology.ThiemannRiggingTrace

/-! # Common, bounded kinematic lift of every positive physical shell state
With v=p+ω>0, y=p−ω, the quadratic constraint is vy. Lift f(v) to
√(2v) f(v) on |y|≤min(v,1/v), zero elsewhere. The shrinking transverse
tail is essential for arbitrary physical L² data at infinity. This leaf
computes the exact length clipped by the spectral projector, controls
the lift norm, and exhibits the nonuniform threshold interval. -/
namespace LQG.Phenomenology.TRLift
open Std Lean.Grind
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
noncomputable def mn (x y:R):R:=by classical exact if x≤y then x else y
noncomputable def width(v:R):R:=mn v (1/v)
noncomputable def crop(e v:R):R:=mn (width v) (e/v)
noncomputable def mass(v:R):R:=v*width v
noncomputable def filterWeight(e v:R):R:=v*crop e v/e

private theorem mn_of_le {x y:R}(h:x≤y):mn x y=x:=by classical simp only [mn,ite_eq_left h]
private theorem mn_of_ge {x y:R}(h:y≤x):mn x y=y:=by
  classical
  by_cases e:x≤y
  · rw [mn_of_le e];exact Std.le_antisymm e h
  · simp only [mn,ite_eq_right e]

theorem mn_bounds (u v:R):mn u v≤u ∧ mn u v≤v:=by
  rcases (show u≤v ∨ v≤u from le_total) with h|h
  · rw [mn_of_le h];exact ⟨le_refl _,h⟩
  · rw [mn_of_ge h];exact ⟨h,le_refl _⟩

theorem into_mn {a b c:R}(h:a≤b)(j:a≤c):a≤mn b c:=by
  rcases (show b≤c ∨ c≤b from le_total) with e|e
  · rwa [mn_of_le e]
  · rwa [mn_of_ge e]

private theorem mul_mn (a b c:R)(A:0≤a):a*mn b c=mn (a*b) (a*c):=by
  rcases (show b≤c ∨ c≤b from le_total) with e|e
  · rw [mn_of_le e,mn_of_le (OrderedRing.mul_le_mul_of_nonneg_left e A)]
  · rw [mn_of_ge e,mn_of_ge (OrderedRing.mul_le_mul_of_nonneg_left e A)]

private theorem div_nn {x y:R}(X:0≤x)(Y:0<y):0≤x/y:=by
  rw [Field.div_eq_mul_inv];exact OrderedRing.mul_nonneg X (le_of_lt (Field.IsOrdered.inv_pos_iff.mpr Y))

/-- Signed raw spectral coordinates, no informal δ-function rule. -/
theorem true_cut {e v y:R}(V:0<v):
    (-width v≤y ∧ y≤width v ∧ -e≤v*y ∧ v*y≤e) ↔
    -crop e v≤y ∧ y≤crop e v:=by
  have F:e/v*v=e:=Field.div_mul_cancel (Preorder.ne_of_gt V)
  have E: -e≤v*y ↔ -(e/v)≤y:=by
    constructor
    · intro h;apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right V).mp;grind
    · intro h;have :=OrderedRing.mul_le_mul_of_nonneg_right h (le_of_lt V);grind
  have T:v*y≤e ↔ y≤e/v:=by
    constructor
    · intro h;apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right V).mp;grind
    · intro h;have :=OrderedRing.mul_le_mul_of_nonneg_right h (le_of_lt V);grind
  rw [E,T]
  have m:=mn_bounds (width v) (e/v)
  constructor
  · rintro ⟨a,b,c,d⟩
    have l:=into_mn (show -y≤width v by grind) (show -y≤e/v by grind)
    exact ⟨by unfold crop;grind,into_mn b d⟩
  · rintro ⟨a,b⟩;unfold crop at *;grind

theorem lift_mass {v:R}(V:0<v):mass v=mn (v*v) 1:=by
  unfold mass width;rw [mul_mn _ _ _ (le_of_lt V)]
  have H:1/v*v=1:=Field.div_mul_cancel (Preorder.ne_of_gt V)
  congr 1;grind

theorem box_raw {v e:R}(V:0<v)(E:0<e):
    filterWeight e v=mn (mass v/e) 1:=by
  have J:e/v*v=e:=Field.div_mul_cancel (Preorder.ne_of_gt V)
  have I:=Field.mul_inv_cancel (Preorder.ne_of_gt E)
  have K:0≤e⁻¹:=le_of_lt (Field.IsOrdered.inv_pos_iff.mpr E)
  have G:v*crop e v=mn (mass v) e:=by unfold crop;rw [mul_mn _ _ _ (le_of_lt V)]
                                      congr 1;grind
  unfold filterWeight;rw [G,Field.div_eq_mul_inv]
  calc _=e⁻¹*mn (mass v) e:=by grind
       _=mn (e⁻¹*mass v) (e⁻¹*e):=mul_mn _ _ _ K
       _=_:=by congr 1 <;> grind

theorem physical_filter {v e:R}(V:0<v)(E:0<e)(E1:e≤1):
    filterWeight e v=mn ((v*v)/e) 1:=by
  have N:=Preorder.ne_of_gt E
  have S:1/e*e=1:=Field.div_mul_cancel N
  have H:(v*v)/e*e=v*v:=Field.div_mul_cancel N
  rw [box_raw V E,lift_mass V]
  rcases (show (v*v)≤1 ∨ 1≤(v*v) from le_total) with d|d
  · rw [mn_of_le d]
  · rw [mn_of_ge d]
    have p:1≤1/e:=by apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right E).mp;grind
    have j:1≤(v*v)/e:=by apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right E).mp;grind
    rw [mn_of_ge p,mn_of_ge j]

theorem exact_on_core {v e:R}(V:0<v)(E:0<e)(B:e≤1)(D:e≤v*v):
    filterWeight e v=1:=by
  rw [physical_filter V E B]
  apply mn_of_ge
  have H:=Field.div_mul_cancel (x:=v*v) (Preorder.ne_of_gt E)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right E).mp;grind

theorem contractive {v e:R}(V:0<v)(E:0<e):
    (0≤mass v ∧ mass v≤1) ∧ (0≤filterWeight e v ∧ filterWeight e v≤1):=by
  have p:0≤mass v:=by
    rw [lift_mass V]
    exact into_mn (le_of_lt (OrderedRing.mul_pos V V)) (le_of_lt OrderedRing.zero_lt_one)
  constructor
  · exact ⟨p,by rw [lift_mass V];exact (mn_bounds _ _).2⟩
  · rw [box_raw V E]
    exact ⟨into_mn (div_nn p E) (le_of_lt OrderedRing.zero_lt_one),(mn_bounds _ _).2⟩

end LQG.Phenomenology.TRLift
#print axioms LQG.Phenomenology.TRLift.true_cut
#print axioms LQG.Phenomenology.TRLift.exact_on_core
#print axioms LQG.Phenomenology.TRLift.contractive
