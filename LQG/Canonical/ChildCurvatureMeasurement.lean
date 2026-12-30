import LQG.Canonical.ActualChildGauss
import LQG.Canonical.ChildBandReadout
import LQG.Canonical.SixValentChild
/-! The three Haar readouts are genuine child-curvature invariant
sectors, not numerical labels: the opened six-flag state is Gauss,
the three orthogonal idempotents preserve Gauss and resolve the identity,
and H acts in each sector by an explicit incidence-dependent scalar. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Canonical.SixChild (H maskedProj level)
def e0:Equiv.Perm (Fin 6):=Equiv.swap 0 4
def e1:Equiv.Perm (Fin 6):=Equiv.swap 1 5
def bands (k:Fin 3) (v:Index 6→ℂ):Index 6→ℂ:=match k with
  | 0=>(1/4:ℂ) •(v+perm e0 v+perm e1 v+perm e1 (perm e0 v))
  | 1=>(1/2:ℂ) •(v-perm e1 (perm e0 v))
  | 2=>(1/4:ℂ) •(v-perm e0 v-perm e1 v+perm e1 (perm e0 v))
theorem local_swaps (q:Pair) (z:Four):
    six q z ∘e0=six q (leftX z) ∧ six q z ∘e1=six q (rightX z):=by
  constructor <;>funext a <;>fin_cases a <;>rfl
theorem in_chart (k:Fin 3) (v:Index 6→ℂ) (q:Pair):chart (bands k v) q=band k (chart v q):=by
  funext z;fin_cases k <;>simp [chart,bands,band,perm,(local_swaps _ _).1,(local_swaps _ _).2] <;>ring
theorem preserve (k:Fin 3) (v:Index 6→ℂ) (h:gauss leg v):gauss leg (bands k v):=by
  have a0:=perm_gauss e0 _ h;have a1:=perm_gauss e1 _ h
  have ab:=perm_gauss e1 _ a0
  intro a;fin_cases k <;>simp [bands,mulVec_smul,mulVec_add,mulVec_sub,h a,a0 a,a1 a,ab a]
theorem projector_law (i j:Fin 3) (v:Index 6→ℂ):bands i (bands j v)=if i=j then bands j v else 0:=by
  funext p;rw [←assemble p];change chart (bands i (bands j v)) (pass p) (active p)=_
  rw [in_chart,in_chart]
  have read (k:Fin 3) (q:Pair) (z:Four):bands k v (six q z)=band k (chart v q) z:=congrFun (in_chart k v q) z
  fin_cases i <;>fin_cases j <;>
    simp [read,band,leftX,rightX] <;>ring
theorem resolve (v:Index 6→ℂ):bands 0 v+bands 1 v+bands 2 v=v:=by
  funext p;simp [bands];ring
theorem on_masked (k:Fin 3) (v:Index 6→ℂ):maskedProj*ᵥbands k v=(k.val:ℂ) •bands k v:=by
  funext p;rw [←assemble p];rw [maskedProj,add_mulVec,singlet 0 4 (by decide),singlet 1 5 (by decide)]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,part,HalfArray.swap,neg_one_mul,←sub_eq_add_neg]
  have a:=local_swaps (pass p) (active p)
  change ((chart (bands k v) (pass p) (active p)-(bands k v) (six (pass p) (active p) ∘e0))/2+
    (chart (bands k v) (pass p) (active p)-(bands k v) (six (pass p) (active p) ∘e1))/2)=
    (k.val:ℂ)*chart (bands k v) (pass p) (active p)
  rw [a.1,a.2];change ((chart (bands k v) (pass p) (active p)-chart (bands k v) (pass p) (leftX (active p)))/2+
    (chart (bands k v) (pass p) (active p)-chart (bands k v) (pass p) (rightX (active p)))/2)=_
  rw [in_chart];fin_cases k <;>norm_num [band,leftX,rightX] <;>ring
theorem curvature_band (c:ℝ) (k:Fin 3) (v:Index 6→ℂ) (hv:gauss leg v):
    H c*ᵥbands k v=level c k.val •bands k v:=
  SixChild.on_pair_sector c _ (preserve k v hv) _ (on_masked k v)
theorem physical_bands (c:ℝ) (k:Fin 3) (w:Index 4→ℂ) (hw:gauss leg w):
    H c*ᵥbands k (lift w)=level c k.val •bands k (lift w):=curvature_band c k _ (lift_gauss w hw)
#print axioms projector_law
#print axioms on_masked
#print axioms physical_bands
end
end LQG.Canonical.ChildOpen
