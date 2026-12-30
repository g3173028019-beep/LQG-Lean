import LQG.Geometry.AllHalfMagneticProjector

/-! Resolution of the arbitrary-valence spin-half projector as a positive
sum of valence-bond outer products. Each matching pairs actual distinct
slots, with multiplicity even when their spinors agree. A contraction of
epsilon factors at the first two magnetic words is nonzero precisely when
the two paired bicolors are complementary. Thus matchKernel sums all
surviving eps(A_i,A_j) eps(B_i,B_j), with their physical signs. -/
namespace LQG.Geometry.AllHalfMatchingResolution
open LQG.Geometry.AllHalfProjectorCoefficients
open LQG.Geometry.AllHalfMagneticProjector
def opposite (p:BitPair) : BitPair := (!p.1,!p.2)
def diagN (p:BitPair) : Nat := if p.1=p.2 then 1 else 0
def offN (p:BitPair) : Nat := if p.1=p.2 then 0 else 1
def eps (a b:Bool) : Int := if a=b then 0 else if a then 1 else -1
def localSign (p:BitPair) : Int := if p.1=p.2 then 1 else -1

theorem eps_rule (p q:BitPair) :
    eps p.1 q.1*eps p.2 q.2=if q=opposite p then localSign p else 0 := by
  rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def matchKernel : Nat→Word→Int
  | 0,v => if v=[] then 1 else 0
  | _+1,[] => 0
  | n+1,p::t => ((holes t).map (fun h=>eps p.1 h.1.1*eps p.2 h.1.2*matchKernel n h.2)).sum

def aligned (v:Word) := occ (true,true) v=occ (false,false) v ∧ occ (true,false) v=occ (false,true) v

theorem occ_hole (z:BitPair) (v:Word) (h:BitPair×Word) (hh:h∈holes v) :
    occ z v=occ z (h.1::h.2) := by
  induction v generalizing h with
  | nil => simp [holes] at hh
  | cons p t ih =>
    simp only [holes,List.mem_cons,List.mem_map] at hh
    rcases hh with rfl|⟨old,hm,rfl⟩
    · rfl
    · have ho:=ih old hm
      unfold occ at *
      simp only [List.count_cons] at ho ⊢
      omega

theorem remove_pair (p:BitPair) (t:Word) (h:BitPair×Word)
    (hm:h∈holes t) (hc:h.1=opposite p) :
    occ (true,true) (p::t)=occ (true,true) h.2+diagN p ∧
    occ (false,false) (p::t)=occ (false,false) h.2+diagN p ∧
    occ (true,false) (p::t)=occ (true,false) h.2+offN p ∧
    occ (false,true) (p::t)=occ (false,true) h.2+offN p := by
  have ht:=occ_hole (true,true) t h hm
  have hf:=occ_hole (false,false) t h hm
  have hl:=occ_hole (true,false) t h hm
  have hr:=occ_hole (false,true) t h hm
  rw [hc] at ht hf hl hr
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [diagN,offN,opposite,occ] at * <;> omega

theorem partner_count (p:BitPair) (t:Word) (ha:aligned (p::t)) :
    occ (opposite p) t = if p.1=p.2 then occ (true,true) (p::t) else occ (true,false) (p::t) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [opposite,aligned,occ] at * <;> omega

theorem head_budgets (p:BitPair) (t:Word) (ha:aligned (p::t)) :
   diagN p≤occ (true,true) (p::t) ∧ offN p≤occ (true,false) (p::t) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [diagN,offN,aligned,occ] at * <;> apply List.count_pos_iff.mp <;> omega

theorem slot_sum (t:Word) (q:BitPair) (x:Int) :
    ((holes t).map (fun h=>if h.1=q then x else 0)).sum=(occ q t:Int)*x := by
  have hh:(holes t).map (fun h=>if h.1=q then x else 0)=t.map (fun p=>if p=q then x else 0) := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map (fun p=>if p=q then x else 0)) (holes_slots t)
  rw [hh]
  clear hh
  induction t with
  | nil => simp [occ]
  | cons p t ih =>
    by_cases h:p=q
    · subst p;simp [occ] at * <;> grind
    · simp [occ,h] at * <;> grind

/-- Integer all-matchings Gram identity at arbitrary number and arrangement
of spin-half slots. In the balanced magnetic block this is exactly K. -/
theorem matching_formula (n:Nat) (v:Word) (ha:aligned v)
    (hn:occ (true,true) v+occ (true,false) v=n) :
    matchKernel n v=fac (occ (true,true) v)*sfac (occ (true,false) v) := by
  induction n generalizing v with
  | zero =>
    have H:=total v
    unfold l at H;unfold aligned at ha
    have hz:v.length=0 := by omega
    have hv:v=[]:=List.length_eq_zero_iff.mp hz
    subst v;decide
  | succ n ih =>
    cases v with
    | nil => simp [occ] at hn
    | cons p t =>
      let a:=occ (true,true) (p::t)
      let b:=occ (true,false) (p::t)
      let x:=localSign p*(fac (a-diagN p)*sfac (b-offN p))
      have hb:=head_budgets p t ha
      have hu:diagN p+offN p=1 := by unfold diagN offN;split <;> decide
      have hterm : (holes t).map (fun h=>eps p.1 h.1.1*eps p.2 h.1.2*matchKernel n h.2)=
          (holes t).map (fun h=>if h.1=opposite p then x else 0) := by
        apply List.map_congr_left
        intro h hm
        rw [eps_rule]
        by_cases e:h.1=opposite p
        · rw [if_pos e,if_pos e]
          have hc:=remove_pair p t h hm e
          have al:aligned h.2 := by unfold aligned at ha ⊢;omega
          have ct:=ih h.2 al (by omega)
          rw [ct]
          have ea:a-diagN p=occ (true,true) h.2 := by dsimp [a];omega
          have eb:b-offN p=occ (true,false) h.2 := by dsimp [b];omega
          simp only [x,ea,eb]
        · simp [e]
      rw [matchKernel,hterm,slot_sum,partner_count p t ha]
      change (↑(if p.1=p.2 then a else b):Int)*x=fac a*sfac b
      by_cases e:p.1=p.2
      · have hp:1≤a := by simpa [diagN,e,a] using hb.1
        obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:a≠0)
        simp [x,diagN,offN,localSign,e,hk,fac];grind
      · have hp:1≤b := by simpa [offN,e,b] using hb.2
        obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:b≠0)
        simp [x,diagN,offN,localSign,e,hk,sfac];grind

theorem matching_is_full_kernel (n:Nat) (v:Word) (hb:balanced n v) :
    matchKernel n v=coeff n (l v) := by
  rcases hb with ⟨hlen,hA,hB⟩
  have tot:=total v
  unfold left l at hA
  unfold right l at hB
  unfold l at tot
  have al:aligned v := by unfold aligned;omega
  have h:occ (true,false) v=n-occ (true,true) v := by omega
  rw [matching_formula n v al hA,h];rfl
#print axioms eps_rule
#print axioms matching_is_full_kernel
end LQG.Geometry.AllHalfMatchingResolution
