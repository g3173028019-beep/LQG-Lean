import LQG.SpinFoam.MelonCycleResidueCounts

/-! Winding arithmetic for the explicit square-root inverse of the
cycle phase map. The six independent target cycle phases determine
the first three edge phases via three square roots. A target loop
with integer winding k flips their signs according to the parity of
kT2+kT3−kQ0, kT1+kT3−kQ1, and kT1+kT2−kQ2. The winding relation
sum T=sum Q is preserved by the elementary loop that winds one free
cycle and compensates in a selected omitted free cycle. No actual
continuous lifting claim is made in this arithmetic file. -/
namespace LQG.SpinFoam.BulkParity

structure CycleWindings where
  t0 : Int
  t1 : Int
  t2 : Int
  t3 : Int
  q0 : Int
  q1 : Int
  q2 : Int
  deriving DecidableEq, Repr

def windingRelation (k : CycleWindings) : Prop :=
  k.t0+k.t1+k.t2+k.t3=k.q0+k.q1+k.q2

instance (k : CycleWindings) : Decidable (windingRelation k) := by unfold windingRelation;infer_instance

def windingBit (n : Int) : Bool := n%2==1

private theorem winding_bit_add (m n : Int) :
    windingBit (m+n)=(windingBit m ^^ windingBit n) := by
  have hm : m%2=0 ∨ m%2=1 := by omega
  have hn : n%2=0 ∨ n%2=1 := by omega
  rcases hm with hm|hm <;> rcases hn with hn|hn <;>
    simp only [windingBit,Int.add_emod m n 2,hm,hn] <;> decide

private theorem winding_bit_neg (m : Int) : windingBit (-m)=windingBit m := by
  have hm : m%2=0 ∨ m%2=1 := by omega
  rcases hm with hm|hm
  · have h : (-m)%2=0 := by omega
    simp [windingBit,hm,h]
  · have h : (-m)%2=1 := by omega
    simp [windingBit,hm,h]

def rootMonodromy (k : CycleWindings) : Syndrome :=
  ⟨windingBit (k.t2+k.t3-k.q0),
   windingBit (k.t1+k.t3-k.q1),
   windingBit (k.t1+k.t2-k.q2)⟩

def signContribution (i : Fin 7) : Syndrome :=
  if i.val=0 then ⟨false,false,false⟩
  else if i.val=1 then ⟨false,true,true⟩
  else if i.val=2 then ⟨true,false,true⟩
  else if i.val=3 then ⟨true,true,false⟩
  else if i.val=4 then ⟨true,false,false⟩
  else if i.val=5 then ⟨false,true,false⟩
  else ⟨false,false,true⟩

def relationSign (i : Fin 7) : Int := if i.val<4 then 1 else -1

def unitWinding (i : Fin 7) : CycleWindings :=
  ⟨if i=0 then 1 else 0,if i=1 then 1 else 0,if i=2 then 1 else 0,
   if i=3 then 1 else 0,if i=4 then 1 else 0,if i=5 then 1 else 0,if i=6 then 1 else 0⟩

def addWindings (a b:CycleWindings) : CycleWindings :=
  ⟨a.t0+b.t0,a.t1+b.t1,a.t2+b.t2,a.t3+b.t3,a.q0+b.q0,a.q1+b.q1,a.q2+b.q2⟩

def scaleWindings (r:Int) (a:CycleWindings) : CycleWindings :=
  ⟨r*a.t0,r*a.t1,r*a.t2,r*a.t3,r*a.q0,r*a.q1,r*a.q2⟩

def elementaryWinding (i omitted : Fin 7) : CycleWindings :=
  addWindings (unitWinding i) (scaleWindings (-(relationSign i*relationSign omitted)) (unitWinding omitted))

theorem elementary_relation (i omitted : Fin 7) : windingRelation (elementaryWinding i omitted) := by
  rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases seven_cases omitted with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem elementary_root_flip (i omitted : Fin 7) :
    rootMonodromy (elementaryWinding i omitted)=
      xorSyndrome (signContribution i) (signContribution omitted) := by
  rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases seven_cases omitted with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem root_flip_add (a b : CycleWindings) :
    rootMonodromy (addWindings a b)=xorSyndrome (rootMonodromy a) (rootMonodromy b) := by
  unfold rootMonodromy addWindings xorSyndrome
  dsimp only
  have H0 : a.t2+b.t2+(a.t3+b.t3)-(a.q0+b.q0)=
      (a.t2+a.t3-a.q0)+(b.t2+b.t3-b.q0) := by omega
  have H1 : a.t1+b.t1+(a.t3+b.t3)-(a.q1+b.q1)=
      (a.t1+a.t3-a.q1)+(b.t1+b.t3-b.q1) := by omega
  have H2 : a.t1+b.t1+(a.t2+b.t2)-(a.q2+b.q2)=
      (a.t1+a.t2-a.q2)+(b.t1+b.t2-b.q2) := by omega
  rw [H0,H1,H2,winding_bit_add,winding_bit_add,winding_bit_add]

def windingWeight (w : CycleWindings) (i:Fin 7) : Int :=
  if i=0 then w.t0 else if i=1 then w.t1 else if i=2 then w.t2 else if i=3 then w.t3
  else if i=4 then w.q0 else if i=5 then w.q1 else w.q2

theorem elementary_only_free (i omitted j : Fin 7) (hi : j≠i) (ho : j≠omitted) :
    windingWeight (elementaryWinding i omitted) j=0 := by
  rcases seven_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases seven_cases omitted with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact False.elim (hi rfl) | exact False.elim (ho rfl) | decide

def windingChart (w : CycleWindings) (omitted : Fin 7) : CycleWindings :=
  addWindings (addWindings (addWindings (addWindings (addWindings (addWindings
    (scaleWindings w.t0 (elementaryWinding 0 omitted))
    (scaleWindings w.t1 (elementaryWinding 1 omitted)))
    (scaleWindings w.t2 (elementaryWinding 2 omitted)))
    (scaleWindings w.t3 (elementaryWinding 3 omitted)))
    (scaleWindings w.q0 (elementaryWinding 4 omitted)))
    (scaleWindings w.q1 (elementaryWinding 5 omitted)))
    (scaleWindings w.q2 (elementaryWinding 6 omitted))

private theorem fi0 : (0:Fin 7).val=0 := rfl
private theorem fi1 : (1:Fin 7).val=1 := rfl
private theorem fi2 : (2:Fin 7).val=2 := rfl
private theorem fi3 : (3:Fin 7).val=3 := rfl
private theorem fi4 : (4:Fin 7).val=4 := rfl
private theorem fi5 : (5:Fin 7).val=5 := rfl
private theorem fi6 : (6:Fin 7).val=6 := rfl

theorem all_windings_reconstruct (w : CycleWindings) (omitted : Fin 7) (h : windingRelation w) :
    windingChart w omitted=w := by
  unfold windingRelation at h
  rcases seven_cases omitted with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [windingChart,addWindings,scaleWindings,elementaryWinding,unitWinding,relationSign,
      fi0,fi1,fi2,fi3,fi4,fi5,fi6] <;> cases w <;> dsimp only at * <;> congr 1 <;> omega

#print axioms all_windings_reconstruct
#print axioms elementary_relation
#print axioms elementary_root_flip
#print axioms root_flip_add
#print axioms elementary_only_free
end LQG.SpinFoam.BulkParity
