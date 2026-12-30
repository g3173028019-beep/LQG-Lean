import LQG.SpinFoam.MixedSideFullPressureRows
import LQG.SpinFoam.RepairMelonGlobalSchatten

/-! Real evaluation of the exact previously certified local mixed-side
pressure inequalities. The source/middle/sink/end gain assumptions
are the explicit physical rows (2)-(3) of the existing analytic proof;
the branch constraints are the actual compact polygon cases. -/
namespace LQG.SpinFoam.RepairMixedSidePressure
open Finset
noncomputable section

abbrev X := Fin 18  →  ℝ
abbrev Row := List (Fin 18 × ℤ)
def R (i:Fin 3):Fin 18 := Fin.ofNat 18 i.val
def M (rev:Bool)(i:Fin 3):Fin 18 := Fin.ofNat 18 (i.val+if rev then 6 else 3)
def N (rev:Bool)(i:Fin 3):Fin 18 := M (!rev) i
def D (rev:Bool)(i:Fin 3):Fin 18 := Fin.ofNat 18 (i.val+if rev then 13 else 10)
def F (rev:Bool):Fin 18 := if rev then 17 else 16
def distinct (a b c:Fin 3):Prop:=a ≠ b ∧ a ≠ c ∧ b ≠ c
instance (a b c:Fin 3):Decidable (distinct a b c):=by unfold distinct;infer_instance

def eval (x:X)(r:Row):ℝ := (r.map (fun (i,k)=>(k:ℝ)*x i)).sum
def coeff (r:Row)(j:Fin 18):ℤ := (r.map (fun (i,k)=>if i=j then k else 0)).sum

lemma eval_coeff (x:X)(r:Row):eval x r = ∑j:Fin 18,(coeff r j:ℝ)*x j := by
  classical
  induction r with
  | nil => simp [eval,coeff]
  | cons a l ih =>
    rcases a with ⟨i,k⟩
    simp only [eval,List.map_cons,List.sum_cons,coeff] at ih ⊢
    simp only [Int.cast_add,add_mul,sum_add_distrib]
    rw [ih]
    simp only [Int.cast_ite,Int.cast_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

/-- Log coordinates have the preserved original order: three radial,
three input, three output, h, D^A_1..3, D^B_1..3, F_A,F_B. -/
structure Gains (x:X):Prop where
  nonneg : ∀i,0 ≤ x i
  source : ∀ rev a b c, distinct a b c  → 
    2*x (D rev a)  ≥  2*x 9+2*x (M rev a)+max (x (N rev a)) (max (x (R b)) (x (R c)))+
      x (R c)+x (R a)+2*x (N rev c)+max (x (M rev c)) (max (x (R a)) (x (R b)))
  middle : ∀ rev a b c, distinct a b c  → 
    2*x (D rev b)  ≥  2*x 9+x (M rev a)+max (x (R b)) (x (R c))+
      x (R c)+x (R a)+2*x (N rev c)+max (x (M rev c)) (max (x (R a)) (x (R b)))
  sink : ∀ rev a b c, distinct a b c  → 
    2*x (D rev c)  ≥  2*x 9+x (M rev a)+max (x (R b)) (x (R c))+
      x (R c)+x (R a)+x (N rev c)+max (x (R a)) (x (R b))
  terminal : ∀ rev a b c, distinct a b c  → 
    2*x (F rev)  ≥  2*x 9+x (M rev a)+max (x (R b)) (x (R c))+
      x (R c)+x (R a)+2*x (N rev c)+max (x (M rev c)) (max (x (R a)) (x (R b)))

structure Branch where
  order : Fin 3
  side : Fin 8
  capA : Fin 3
  capB : Fin 3

def rank (b:Branch)(i:Fin 3):ℕ :=
  if b.order=0 then i.val else if b.order=1 then
    (if i=0 then 0 else 3-i.val) else (if i=0 then 1 else if i=1 then 0 else 2)

def high (b:Branch)(i:Fin 3):Prop:=b.side.val/2^(2-i.val)%2=1
instance (b:Branch)(i:Fin 3):Decidable (high b i):=by unfold high;infer_instance

/-- Exact physical polygon case after bounded log idealization. -/
structure Polygon (x:X)(b:Branch):Prop where
  radial : ∀i j:Fin 3, rank b i ≤ rank b j  →  x (R i) ≤ x (R j)
  spread : ∀i s r, distinct i s r  →  rank b s ≤ rank b r  → 
    x (R r)-x (R s) ≤ x (M false i)+x (N false i)
  highSide : ∀i s r,distinct i s r → rank b s ≤ rank b r → high b i → 
    x (M false i)=x (N false i) ∧ x (R r) ≤ x (M false i)
  lowSide : ∀i s r,distinct i s r → rank b s ≤ rank b r → ¬high b i → 
    x (M false i) ≤ x (R r) ∧ x (N false i) ≤ x (R r)
  capA : x 9 ≤ x (M false b.capA)
  capB : x 9 ≤ x (N false b.capB)

inductive Kind where
  | source (rev:Bool)(a b c:Fin 3)(p q:Fin 18)
  | middle (rev:Bool)(a b c:Fin 3)(p q:Fin 18)
  | sink (rev:Bool)(a b c:Fin 3)(p q:Fin 18)
  | terminal (rev:Bool)(a b c:Fin 3)(p q:Fin 18)
  | positive (i:Fin 18)
  | order (i j:Fin 3)
  | spread (i s r:Fin 3)
  | highSide (i s r:Fin 3)(p q:Fin 18)
  | lowSide (i s r:Fin 3)(q:Fin 18)
  | cap (p:Fin 18)
  deriving DecidableEq

def pairChoice (p a b:Fin 18):Prop:=p=a∨p=b
def tripleChoice (p a b c:Fin 18):Prop:=p=a∨p=b∨p=c
instance (p a b:Fin 18):Decidable (pairChoice p a b):=by unfold pairChoice;infer_instance
instance (p a b c:Fin 18):Decidable (tripleChoice p a b c):=by unfold tripleChoice;infer_instance

def valid (B:Branch):Kind → Prop
  | .source rev a b c p q => distinct a b c ∧
    tripleChoice p (N rev a) (R b) (R c) ∧ tripleChoice q (M rev c) (R a) (R b)
  | .middle rev a b c p q | .terminal rev a b c p q =>
    distinct a b c ∧ pairChoice p (R b) (R c) ∧ tripleChoice q (M rev c) (R a) (R b)
  | .sink rev a b c p q =>
    distinct a b c ∧ pairChoice p (R b) (R c) ∧ pairChoice q (R a) (R b)
  | .positive _ => True
  | .order i j => rank B i ≤ rank B j
  | .spread i s r => distinct i s r ∧ rank B s ≤ rank B r
  | .highSide i s r p q => distinct i s r ∧ rank B s ≤ rank B r ∧ high B i ∧
    pairChoice p (M false i) (N false i) ∧ tripleChoice q (M false i) (N false i) (R r)
  | .lowSide i s r q => distinct i s r ∧ rank B s ≤ rank B r ∧ ¬high B i ∧
    pairChoice q (M false i) (N false i)
  | .cap p => pairChoice p (M false B.capA) (N false B.capB)

instance (B:Branch)(k:Kind):Decidable (valid B k):=by cases k <;> unfold valid <;> infer_instance

def row : Kind → Row
  | .source rev a _ c p q => [(D rev a,2),(9,-2),(M rev a,-2),(p,-1),(R c,-1),(R a,-1),(N rev c,-2),(q,-1)]
  | .middle rev a b c p q => [(D rev b,2),(9,-2),(M rev a,-1),(p,-1),(R c,-1),(R a,-1),(N rev c,-2),(q,-1)]
  | .sink rev a _ c p q => [(D rev c,2),(9,-2),(M rev a,-1),(p,-1),(R c,-1),(R a,-1),(N rev c,-1),(q,-1)]
  | .terminal rev a _ c p q => [(F rev,2),(9,-2),(M rev a,-1),(p,-1),(R c,-1),(R a,-1),(N rev c,-2),(q,-1)]
  | .positive i => [(i,1)]
  | .order i j => [(R j,2),(R i,-2)]
  | .spread i s r => [(M false i,2),(N false i,2),(R r,-2),(R s,2)]
  | .highSide _ _ _ p q => [(p,2),(q,-2)]
  | .lowSide _ _ r q => [(R r,2),(q,-2)]
  | .cap p => [(p,2),(9,-2)]

lemma pair_max (x:X)(p a b:Fin 18)(h:pairChoice p a b) : x p ≤ max (x a) (x b) := by
  rcases h with rfl|rfl
  · exact le_max_left _ _
  · exact le_max_right _ _
lemma triple_max (x:X)(p a b c:Fin 18)(h:tripleChoice p a b c) :
    x p ≤ max (x a) (max (x b) (x c)) := by
  rcases h with rfl|rfl|rfl
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- All true physical branch rows are nonnegative, as actual real
quantities, not just integer digit identities. -/
theorem row_nonnegative (x:X)(B:Branch)(g:Gains x)(h:Polygon x B)(k:Kind)(hk:valid B k):
    0 ≤ eval x (row k) := by
  cases k with
  | source rev a b c p q =>
    obtain ⟨hd,hp,hq⟩:=hk
    have h1:=triple_max x p _ _ _ hp
    have h2:=triple_max x q _ _ _ hq
    have h3:=g.source rev a b c hd
    norm_num [row,eval]
    linarith
  | middle rev a b c p q =>
    obtain ⟨hd,hp,hq⟩:=hk
    have h1:=pair_max x p _ _ hp
    have h2:=triple_max x q _ _ _ hq
    have h3:=g.middle rev a b c hd
    norm_num [row,eval]
    linarith
  | sink rev a b c p q =>
    obtain ⟨hd,hp,hq⟩:=hk
    have h1:=pair_max x p _ _ hp
    have h2:=pair_max x q _ _ hq
    have h3:=g.sink rev a b c hd
    norm_num [row,eval]
    linarith
  | terminal rev a b c p q =>
    obtain ⟨hd,hp,hq⟩:=hk
    have h1:=pair_max x p _ _ hp
    have h2:=triple_max x q _ _ _ hq
    have h3:=g.terminal rev a b c hd
    norm_num [row,eval]
    linarith
  | positive i => simpa [row,eval] using g.nonneg i
  | order i j =>
    have h1:=h.radial i j hk
    norm_num [row,eval]
    linarith
  | spread i s r =>
    obtain ⟨hd,hr⟩:=hk
    have h1:=h.spread i s r hd hr
    norm_num [row,eval]
    linarith
  | highSide i s r p q =>
    obtain ⟨hd,hr,hh,hp,hq⟩:=hk
    have h1:=h.highSide i s r hd hr hh
    have he:x q ≤ x p:=by
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> linarith [h1.1,h1.2]
    norm_num [row,eval]
    linarith
  | lowSide i s r q =>
    obtain ⟨hd,hr,hh,hq⟩:=hk
    have h1:=h.lowSide i s r hd hr hh
    have he:x q ≤ x (R r):=by rcases hq with rfl|rfl;exact h1.1;exact h1.2
    norm_num [row,eval]
    linarith
  | cap p =>
    have he:x 9 ≤ x p:=by rcases hk with rfl|rfl;exact h.capA;exact h.capB
    norm_num [row,eval]
    linarith

def goalRow:Row := [(0,-33),(1,-49),(2,-33),(3,-25),(4,-25),(5,-25),(6,-25),(7,-25),
  (8,-25),(9,-190),(10,12),(11,20),(12,12),(13,12),(14,20),(15,12),(16,4),(17,4)]

def weighted (ts:List (Kind×Nat))(j:Fin 18):ℤ :=
  (ts.map (fun (k,w)=>(w:ℤ)*coeff (row k) j)).sum

lemma sum_eval (x:X)(ts:List (Kind×Nat)):
    (ts.map (fun (k,w)=>(w:ℝ)*eval x (row k))).sum =
      ∑j:Fin 18,(weighted ts j:ℝ)*x j := by
  induction ts with
  | nil => simp [weighted]
  | cons a ts ih =>
    rcases a with ⟨k,w⟩
    simp only [List.map_cons,List.sum_cons,weighted]
    rw [eval_coeff,ih]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_sum,add_mul,sum_add_distrib]
    congr 1
    exact sum_congr rfl (fun _ _=>by ring)

def certified (B:Branch)(ts:List (Kind×Nat))(d:Nat):Prop :=
  0<d ∧ (∀p∈ts,valid B p.1) ∧ ∀j,weighted ts j=(d:ℤ)*coeff goalRow j
instance (B:Branch)(ts:List (Kind×Nat))(d:Nat):Decidable (certified B ts d):=by
  unfold certified
  infer_instance

theorem certificate_sound (x:X)(B:Branch)(g:Gains x)(p:Polygon x B)
    (ts:List (Kind×Nat))(d:Nat)(hc:certified B ts d):0 ≤ eval x goalRow := by
  have h0:0 ≤ (ts.map (fun (k,w)=>(w:ℝ)*eval x (row k))).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨⟨k,w⟩,hm,rfl⟩:=List.mem_map.mp hz
    exact mul_nonneg (Nat.cast_nonneg _) (row_nonnegative x B g p k (hc.2.1 _ hm))
  rw [sum_eval] at h0
  have he:(∑j:Fin 18,(weighted ts j:ℝ)*x j)=(d:ℝ)*eval x goalRow := by
    rw [eval_coeff,mul_sum]
    exact sum_congr rfl (fun j _=>by rw [hc.2.2,Int.cast_mul,Int.cast_natCast];ring)
  rw [he] at h0
  exact nonneg_of_mul_nonneg_right h0 (Nat.cast_pos.mpr hc.1)

def gain (x:X):ℝ:=(3*(x 10+x 13)+5*(x 11+x 14)+3*(x 12+x 15)+x 16+x 17)/24
def cost (x:X):ℝ:=x 0/3+x 1/2+x 2/3+(x 3+x 4+x 5+x 6+x 7+x 8)/4
def surplus (x:X):ℝ:=x 0+x 1+x 2+x 3+x 4+x 5+x 6+x 7+x 8-2*x 9
theorem strict_gain_of_certificate (x:X)(B:Branch)(g:Gains x)(p:Polygon x B)
    (ts:List (Kind×Nat))(d:Nat)(hc:certified B ts d):
    gain x-cost x ≥ 2*x 9+surplus x/96 := by
  have h:=certificate_sound x B g p ts d hc
  norm_num [eval,goalRow] at h
  unfold gain cost surplus
  linarith
#print axioms row_nonnegative
#print axioms strict_gain_of_certificate
end
end LQG.SpinFoam.RepairMixedSidePressure
