import LQG.Kinematics.SingleIntrinsicPunctureInsertion
import LQG.Kinematics.FiniteAnalyticPunctures
/-! On each finite graph, the true nonabelian pulse at a private puncture
inserts an SU(2) element on exactly one open edge. A single smooth compact
smearing agrees on all queried arcs, even for nongeneric surfaces. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.PrivateCut
open PL Set MeasureTheory Slices
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def hitSet (S:Curved.Level) (e:Arc):Finset Point:=(Curved.GeneralSurface.Profile.arcHits (level S e.c)
  (template,(chart e.c).clock e.start,(chart e.c).clock e.finish)).image (fun p=>(chart e.c).path (p 0))
theorem only_hits (S:Curved.Level) (e:Arc) {h k:Point→SU2} (eq:Set.EqOn h k (hitSet S e)) (A:Connection):pulse S h A e=pulse S k A e:=by
  apply Curved.GeneralSurface.Profile.arc_local
  intro p hp;exact eq (Finset.mem_image_of_mem _ hp)
theorem graph_smooth {I:Type*} [Fintype I] (M:Mesh I) (S:Curved.Level) (p:Point) (g:SU2):
    ∃h:Surface.SmoothSmear,∀A,M.read (pulse S h.field A)=M.read (pulse S (Surface.spike p g) A):=by
  let P:=Finset.univ.biUnion (fun i:M.Edges=>hitSet S (M.edge i))
  obtain ⟨h,eq⟩:=Surface.interpolate P p g
  refine ⟨h,?_⟩;intro A;funext i;apply only_hits S (M.edge i)
  intro q hq;exact eq q (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩)
theorem near_side {n:ℕ} (v:Fin (n+1)↪o ℝ) (i k:Fin n) {x:ℝ}
    (inside:x∈Ioo (v i.castSucc) (v i.succ)) (ki:k≠i):x<v k.castSucc ↔ x<v k.succ:=by
  rcases lt_or_gt_of_ne ki with smaller|larger
  · have le:k.succ ≤ i.castSucc:=smaller
    have a:v k.succ<x:=(v.monotone le).trans_lt inside.1
    exact iff_of_false (not_lt_of_ge ((v.strictMono Fin.castSucc_lt_succ).trans a).le) a.not_gt
  · have le:i.succ ≤ k.castSucc:=larger
    have a:x<v k.castSucc:=inside.2.trans_le (v.monotone le)
    exact iff_of_true a (a.trans (v.strictMono Fin.castSucc_lt_succ))
def leftPart {I:Type*} (M:Mesh I) (j:M.Edges) (x:ℝ):Arc:=atPoint (M.lines j.1) (M.time j.1 j.2.castSucc) x
def rightPart {I:Type*} (M:Mesh I) (j:M.Edges) (x:ℝ):Arc:=atPoint (M.lines j.1) x (M.time j.1 j.2.succ)
theorem one_edge {I:Type*} [Fintype I] (M:Mesh I) (j:M.Edges) {x:ℝ}
    (inside:x∈Ioo (M.time j.1 j.2.castSucc) (M.time j.1 j.2.succ)) (away:∀i:I,i≠j.1→(chart (M.lines j.1)).path x∉(M.lines i).val)
    (g:SU2) (w:Bank):
    M.read (pulse (slice (M.lines j.1) x) (Surface.spike ((chart (M.lines j.1)).path x) g) (observe w))=
    Function.update (M.read (observe w)) j (observe w (leftPart M j x)*g*observe w (rightPart M j x)):=by
  rcases j with ⟨d,n⟩;funext k;rcases k with ⟨i,k⟩
  by_cases id:i=d
  · subst i;by_cases kn:k=n
    · subst k;rw [Function.update_self];exact crosses _ inside.1 inside.2 g _
    · rw [Function.update_of_ne (show (⟨d,k⟩:M.Edges)≠⟨d,n⟩ from fun e=>kn (by simpa using e))]
      exact misses _ _ _ _ (near_side _ n k inside kn) _ _
  · rw [Function.update_of_ne (show (⟨i,k⟩:M.Edges)≠⟨d,n⟩ from fun e=>id (congrArg Sigma.fst e))]
    exact other_line _ _ _ (away i id) _ _ _ _
#print axioms graph_smooth
#print axioms one_edge
end LQG.Kinematics.Graph.AnalyticLines.PrivateCut
