import LQG.Kinematics.ClosedCarrierFinitePunctures
/-! A cyclic mesh has exactly N independent group coordinates: reading the N
oriented links and reconstructing the complete groupoid holonomy (all endpoints,
all signed windings) are inverse, even for one marked vertex. Moreover every
labelling of any embedded finite cyclic mesh actually extends to a closed
carrier connection on *every* phase. No continuity requirement is imposed on
a generalized connection, and the extension need not be canonical. -/
namespace LQG.Kinematics.ClosedCarrier.CyclicWord
universe u v
open Laws
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
variable (N:Nat) (hn:0<N)
theorem fields_separated (A B:Field (Fin N) G)
    (h:∀i,edge N hn A i=edge N hn B i): A=B:=by
  let b:=base N hn
  have walking (j:Nat):∀hj:j<N,A.frame b ⟨j,hj⟩=B.frame b ⟨j,hj⟩:=by
    induction j with
    | zero=>
      intro hj;change A.hol b b 0=B.hol b b 0;rw [A.unit,B.unit]
    | succ j ih=>
      intro hj
      let i:Fin N:=⟨j,by omega⟩
      let t:Fin N:=⟨j+1,hj⟩
      have hi:i.val+1<N:=hj
      have ix:successor N hn i=t:=by simp only [successor,hi,dif_pos];rfl
      have localEq:=h i
      simp only [edge,hi,if_pos,ix] at localEq
      have fa:=A.glue b i t 0 0
      have fb:=B.glue b i t 0 0
      change A.hol b t 0=B.hol b t 0
      rw [show 0+(0:Int)=0 from rfl] at fa fb
      rw [←fa,←fb,localEq]
      exact congrArg (fun z=>z*B.hol i t 0) (ih i.isLt)
  have frames (i:Fin N):A.frame b i=B.frame b i:=walking i i.isLt
  let last:Fin N:=⟨N-1,by omega⟩
  have wrap:¬last.val+1<N:=by dsimp [last];omega
  have endEq:=h last
  simp only [edge,if_neg wrap] at endEq
  have loops:A.monodromy b=B.monodromy b:=by
    have fa:=A.glue b last b 0 1
    have fb:=B.glue b last b 0 1
    change A.hol b b 1=B.hol b b 1
    rw [Int.zero_add] at fa fb
    rw [←fa,←fb,endEq]
    exact congrArg (fun z=>z*B.hol last b 1) (frames last)
  have every:A.hol=B.hol:=by
    funext i j n;rw [A.normal b,B.normal b,frames,frames,loops]
  cases A;cases B;congr
theorem restore_all (A:Field (Fin N) G):field N hn (edge N hn A)=A:=
  fields_separated N hn _ _ (actual_edges N hn _)

def pull {P:Type v} (A:Field (Fin N) G) (f:P→Fin N):Field P G where
  hol x y n:=A.hol (f x) (f y) n
  unit x:=A.unit _
  glue x y z n m:=A.glue _ _ _ _ _

noncomputable def retract {P:Type v} (sites:Fin N→P) (p:P):Fin N:=by
  classical
  exact if h:∃i,sites i=p then Classical.choose h else base N hn
theorem retract_at {P:Type v} (sites:Fin N→P)
    (inj:∀u v,sites u=sites v→u=v) (i:Fin N):retract N hn sites (sites i)=i:=by
  classical
  have found:∃j,sites j=sites i:=⟨i,rfl⟩
  unfold retract
  rw [dif_pos found]
  exact inj _ _ (Classical.choose_spec found)
/-- Prescribes all finitely sampled links, including the exceptional closing link.
Subdivisions added after choosing the extension obey field.glue pointwise. -/
theorem cylinder_surjective {P:Type v} (sites:Fin N→P)
    (inj:∀u v,sites u=sites v→u=v) (labels:Fin N→G):
    ∃A:Field P G, ∀i j n,A.hol (sites i) (sites j) n=(field N hn labels).hol i j n:=by
  refine ⟨pull N (field N hn labels) (retract N hn sites),?_⟩
  intro i j n;simp only [pull,retract_at N hn sites inj]
#print axioms fields_separated
#print axioms restore_all
#print axioms cylinder_surjective
end LQG.Kinematics.ClosedCarrier.CyclicWord
