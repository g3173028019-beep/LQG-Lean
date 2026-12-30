import LQG.SpinFoam.BenchmarkGlobalVariations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! One real manifold chart for the benchmark vertex, with exactly four
SL₂(C) Lie triples and ten projective coordinates. The fixed tetrahedron
has no coordinates. Along straight lines the pulled-back kernel agrees
with the physical shared-node curves used in the Hessian certificate. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Filter Finset Benchmark Laplace
open scoped Topology Matrix
noncomputable section

abbrev Triple:=ℂ × ℂ × ℂ
abbrev LieDomain:=(Fin 4 → Triple) × (Face → ℂ)
def readTriple(q:Triple):Jet:=⟨q.1,q.2.1,q.2.2⟩
def node(q:LieDomain):Tet→Triple:=Fin.cases 0 q.1
def velocity(q:LieDomain)(i:Tet):Mat2:=lie (readTriple (node q i))
theorem velocity_trace(q:LieDomain)(i:Tet):(velocity q i).trace=0:=by simp [velocity,lie,trace_fin_two]
theorem velocity_fixed(q:LieDomain):velocity q 0=0:=by
  ext i j;fin_cases i <;>fin_cases j <;> simp [velocity,readTriple,lie,node]
theorem velocity_detects(q:LieDomain)(v:velocity q=0)(w:q.2=0):q=0:=by
  apply Prod.ext _ w;funext i
  have z:=congrFun v i.succ
  exact Prod.ext (congrArg (fun M:Mat2=>M 0 0) z) (Prod.ext (congrArg (fun M:Mat2=>M 0 1) z) (congrArg (fun M:Mat2=>M 1 0) z))

def entryChart(i:Tet)(q:LieDomain):Mat2:=(frames i).valᴴ*raw 1 (readTriple (node q i)) 1
def rayChart(e:Face)(q:LieDomain):Spinor:=cutRay (atlas e).P (q.2 e) 1
def chartEnds(e:Face)(q:LieDomain):Ends:=(act (entryChart e.1.1 q) (rayChart e q),act (entryChart e.1.2 q) (rayChart e q))

theorem node_smul(q:LieDomain)(t:ℝ)(i:Tet):node (t • q) i=t • node q i:=by
  refine Fin.cases (by simp [node]) (fun _=>rfl) i
theorem model_line(q:Triple)(t:ℝ):raw 1 (readTriple (t • q)) 1=raw 1 (readTriple q) t:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [raw,readTriple,h,hi,Complex.real_smul,Prod.smul_fst,Prod.smul_snd,mul_assoc]
theorem read_lie(v:Jet):readJet (lie v)=v:=by cases v;rfl
theorem entry_line(i:Tet)(q:LieDomain)(t:ℝ):entryChart i (t • q)=commonMatrix (frames i) (velocity q i) t:=by
  rw [entryChart,node_smul,model_line,commonMatrix,velocity,read_lie]
theorem ray_line(e:Face)(q:LieDomain)(t:ℝ):rayChart e (t • q)=cutRay (atlas e).P (q.2 e) t:=by
  simp [rayChart,cutRay,sharedRay,Complex.real_smul]
theorem ends_line(e:Face)(q:LieDomain)(t:ℝ):chartEnds e (t • q)=endPath
  (commonMatrix (frames e.1.1) (velocity q e.1.1)) (commonMatrix (frames e.1.2) (velocity q e.1.2)) (cutRay (atlas e).P (q.2 e)) t:=by
  simp only [chartEnds,entry_line,ray_line,endPath]

def projectiveProbe (e:Face)(z:ℂ):LieDomain:=(0,fun n=>if n=e then z else 0)
theorem nodes_probe (q:LieDomain)(e:Face)(t s:ℝ)(z:ℂ)(i:Tet):node (t • q+s • projectiveProbe e z) i=node (t • q) i:=by
  refine Fin.cases rfl (fun j=>?_) i;change t • q.1 j+s • (0:Triple)=t • q.1 j;simp
theorem ray_probe_line(n e:Face)(q:LieDomain)(t s:ℝ)(z:ℂ):rayChart n (t • q+s • projectiveProbe e z)=
    sharedRay (atlas n).P (q.2 n) (if n=e then z else 0) t s:=by
  have E:((t • q+s • projectiveProbe e z).2 n)=(t:ℂ)*q.2 n+(s:ℂ)*(if n=e then z else 0):=by
    simp only [Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,projectiveProbe,Complex.real_smul,smul_eq_mul]
  simp only [rayChart,cutRay,sharedRay,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero,E]

theorem mixed_line(n e:Face)(q:LieDomain)(t s:ℝ)(z:ℂ):
    chartEnds n (t • q+s • projectiveProbe e z)=observed
      (commonMatrix (frames n.1.1) (velocity q n.1.1)) (commonMatrix (frames n.1.2) (velocity q n.1.2))
      (atlas n).P (q.2 n) (if n=e then z else 0) t s:=by
  have M(i:Tet):entryChart i (t • q+s • projectiveProbe e z)=entryChart i (t • q):=by rw [entryChart,entryChart,nodes_probe]
  simp only [chartEnds,M,entry_line,ray_probe_line,observed]

#print axioms velocity_detects
#print axioms ends_line
#print axioms mixed_line
end
end LQG.SpinFoam.GroupHessian
