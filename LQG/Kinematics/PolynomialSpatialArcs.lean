import LQG.Kinematics.EmbeddedPolygonalGraph
import Mathlib.Algebra.Polynomial.Roots
/-! Nonlinear real-analytic spatial graphs t ↦ (t,P(t),Q(t)). Distinct
maximal curves cannot share an interval and meet in a finite set, even
without bounded parameter ranges. They are also separated from every
straight segment in the existing R³ polygonal atlas. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved
open Polynomial PL AffineSubspace
open scoped Polynomial
def affine (m c:ℝ):ℝ[X]:=C m*X+C c
@[ext] structure Curve where
  y:ℝ[X]
  z:ℝ[X]
  nonlinear:¬ ∃m a k b:ℝ,y=affine m a ∧ z=affine k b
def site (c:Curve) (t:ℝ):Point:=![t,c.y.eval t,c.z.eval t]
theorem site_injective (c:Curve):Function.Injective (site c):=fun _ _ h=>congrFun h 0
theorem graph_unique {c d:Curve} {s t:ℝ} (e:site c s=site d t):s=t:=congrFun e 0
theorem coordinates_separate (c d:Curve) (ne:c≠d):c.y≠d.y ∨ c.z≠d.z:=by
  by_contra! h;exact ne (Curve.ext h.1 h.2)
theorem finite_coincidence {P Q:ℝ[X]} (ne:P≠Q):Set.Finite {t:ℝ|P.eval t=Q.eval t}:=by
  apply (finite_setOfPred_isRoot (sub_ne_zero.mpr ne)).subset;intro t ht
  change (P-Q).eval t=0;rw [eval_sub];exact sub_eq_zero.mpr ht
theorem mutual_cuts (c d:Curve) (ne:c≠d):Set.Finite {t|site c t∈Set.range (site d)}:=by
  rcases coordinates_separate c d ne with yy|zz
  · apply (finite_coincidence yy).subset;rintro t ⟨s,hs⟩
    obtain rfl:=graph_unique hs;exact (congrFun hs 1).symm
  · apply (finite_coincidence zz).subset;rintro t ⟨s,hs⟩
    obtain rfl:=graph_unique hs;exact (congrFun hs 2).symm

def slope (u v:Point) (i:Fin 3):ℝ:=(v i-u i)/(v 0-u 0)
def intercept (u v:Point) (i:Fin 3):ℝ:=u i-slope u v i*u 0
def linePoly (u v:Point) (i:Fin 3):ℝ[X]:=affine (slope u v i) (intercept u v i)
private theorem eval_linePoly (u v:Point) (ne:v 0≠u 0) (i:Fin 3) (s:ℝ):
    (linePoly u v i).eval ((AffineMap.lineMap u v s) 0)=(AffineMap.lineMap u v s) i:=by
  simp [linePoly,affine,slope,intercept,AffineMap.lineMap_apply_module',smul_eq_mul]
  field_simp [sub_ne_zero.mpr ne];ring
theorem mixed_cuts (c:Curve) (u v:Point):Set.Finite {t|site c t∈carrier u v}:=by
  by_cases h:v 0=u 0
  · apply (Set.finite_singleton (u 0)).subset;intro t ht
    obtain ⟨s,hs⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp ht
    have e:=congrFun hs 0
    change t=u 0
    simpa [site,AffineMap.lineMap_apply_module',smul_eq_mul,h] using e.symm
  · have rule (t:ℝ) (ht:site c t∈carrier u v) (i:Fin 3):
        (site c t) i=(linePoly u v i).eval t:=by
      obtain ⟨s,hs⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp ht
      have h0:((AffineMap.lineMap u v s) 0)=t:=congrFun hs 0
      rw [←h0,eval_linePoly _ _ h i s,hs];rfl
    have one:c.y≠linePoly u v 1 ∨ c.z≠linePoly u v 2:=by
      by_contra! e;exact c.nonlinear ⟨_,_,_,_,e.1,e.2⟩
    rcases one with yy|zz
    · exact (finite_coincidence yy).subset (fun t ht=>rule t ht 1)
    · exact (finite_coincidence zz).subset (fun t ht=>rule t ht 2)

def parabola:Curve:=⟨X^2,0,by
  rintro ⟨m,b,_,_,eq,_⟩
  have e:=congrArg (fun p:ℝ[X]=>p.coeff 2) eq
  norm_num [affine,coeff_X_pow,coeff_C_mul,coeff_add,coeff_X,coeff_C] at e⟩
#print axioms mutual_cuts
#print axioms mixed_cuts
#print axioms parabola
end LQG.Kinematics.Graph.Curved
