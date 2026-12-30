import LQG.Geometry.SpinOneCartesianGauss
/-! Complete four-spin-one singlet space in an 81-component Cartesian wave.
The short integer witnesses are combinations of the 243 true Gauss rows;
their sparse linear identities are normalized and checked inside Lean.
The sole denominators in these certificates divide two. -/
namespace LQG.Geometry.SpinOneSingletSpace
open Lean.Grind LQG.Geometry.SpinOneCartesianGauss
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
attribute [local instance] Ring.intCast Semiring.natCast
def gRow (r:Nat) : Form := if r<243 then generator r else []
def witness : Nat → (Int × List (Nat × Int))
  | 0 => (1, [(15,1),(29,1),(83,1),(113,-1),(115,1),(119,-1),(179,-1),(185,-1),(187,1)])
  | 1 => (1, [(2,-1)])
  | 2 => (1, [(1,1)])
  | 3 => (1, [(6,-1)])
  | 4 => (1, [(5,-1),(119,-1),(179,-1)])
  | 5 => (1, [(84,1),(104,1),(140,1),(236,2)])
  | 6 => (1, [(3,1)])
  | 7 => (1, [(4,1),(84,-1),(104,-1),(140,-1),(236,-2)])
  | 8 => (1, [(119,-1),(179,-1)])
  | 9 => (1, [(18,-1)])
  | 10 => (1, [(11,-1),(113,-1),(185,-1)])
  | 11 => (1, [(12,-1),(84,-1),(98,1),(140,-1),(224,1),(236,-1)])
  | 12 => (1, [])
  | 13 => (1, [(148,1)])
  | 14 => (1, [(13,-1),(17,-1),(23,-1),(215,-2)])
  | 15 => (1, [(12,1),(84,1),(140,1),(236,1)])
  | 16 => (1, [(13,1),(23,1),(215,1)])
  | 17 => (2, [(14,1),(16,1),(22,-1),(148,1)])
  | 18 => (1, [(9,1)])
  | 19 => (1, [(10,1),(12,1),(84,1),(98,-1),(140,1),(224,-1),(236,1)])
  | 20 => (1, [(113,-1),(185,-1)])
  | 21 => (1, [(84,-1),(140,-1),(236,-1)])
  | 22 => (1, [(13,1),(17,1),(215,1)])
  | 23 => (2, [(14,1),(16,-1),(22,1),(148,1)])
  | 24 => (1, [(15,1)])
  | 25 => (2, [(14,-1),(16,1),(22,1),(148,1)])
  | 26 => (1, [(215,-1)])
  | 27 => (1, [(54,-1)])
  | 28 => (1, [(15,1),(115,1),(187,1)])
  | 29 => (1, [(4,1),(10,1),(12,1),(28,1),(82,1),(98,-1),(104,-1),(224,-1),(236,-1)])
  | 30 => (1, [])
  | 31 => (1, [(130,1)])
  | 32 => (1, [(13,1),(17,1),(59,-1),(85,1),(215,1),(233,-1)])
  | 33 => (1, [(30,1),(84,1),(104,1),(236,1)])
  | 34 => (1, [(31,1),(59,1),(233,1)])
  | 35 => (2, [(14,-1),(16,-1),(22,1),(148,-1),(170,2)])
  | 36 => (1, [])
  | 37 => (1, [(124,1)])
  | 38 => (1, [(13,1),(23,1),(31,1),(37,1),(59,1),(91,1),(109,1),(215,1),(233,1)])
  | 39 => (1, [(122,1)])
  | 40 => (1, [(41,-1),(95,-1),(113,-1),(119,-1)])
  | 41 => (1, [(120,-1)])
  | 42 => (1, [(13,-1),(23,-1),(31,-1),(37,-1),(59,-1),(91,-1),(109,-1),(117,-1),(215,-1),(233,-1)])
  | 43 => (1, [(118,-1)])
  | 44 => (1, [(119,-1)])
  | 45 => (1, [(36,1),(90,1),(98,1),(224,1)])
  | 46 => (1, [(31,-1),(59,-1),(109,-1),(233,-1)])
  | 47 => (2, [(14,-1),(16,1),(22,-1),(148,-1),(182,2)])
  | 48 => (1, [(13,-1),(17,-1),(59,1),(85,-1),(111,-1),(215,-1),(233,1)])
  | 49 => (1, [(112,-1)])
  | 50 => (1, [(113,-1)])
  | 51 => (2, [(14,1),(16,-1),(22,-1),(148,-1),(186,2)])
  | 52 => (1, [(15,1),(187,1)])
  | 53 => (1, [(188,1)])
  | 54 => (1, [(27,1)])
  | 55 => (1, [(4,-1),(10,-1),(12,-1),(82,-1),(98,1),(104,1),(224,1),(236,1)])
  | 56 => (1, [(15,1),(29,1),(115,1),(187,1)])
  | 57 => (1, [(84,-1),(104,-1),(236,-1)])
  | 58 => (1, [(13,-1),(17,-1),(85,-1),(215,-1)])
  | 59 => (2, [(14,1),(16,1),(22,-1),(32,2),(130,2),(148,1),(170,-2)])
  | 60 => (1, [(33,1)])
  | 61 => (2, [(14,1),(16,1),(22,-1),(34,2),(130,2),(148,1),(170,-2)])
  | 62 => (1, [(233,-1)])
  | 63 => (1, [(90,-1),(98,-1),(224,-1)])
  | 64 => (1, [(13,-1),(23,-1),(91,-1),(215,-1)])
  | 65 => (2, [(14,-1),(16,-1),(22,1),(32,-2),(130,-2),(148,-1),(170,2),(218,2)])
  | 66 => (1, [(13,1),(17,1),(23,1),(93,-1),(215,2)])
  | 67 => (1, [(94,-1)])
  | 68 => (1, [(95,-1)])
  | 69 => (2, [(14,-1),(16,-1),(22,1),(34,-2),(130,-2),(148,-1),(170,2),(222,2)])
  | 70 => (1, [(11,-1),(97,-1),(113,-1),(185,-1)])
  | 71 => (1, [(224,1)])
  | 72 => (1, [(45,1)])
  | 73 => (2, [(14,1),(16,-1),(22,1),(46,2),(124,2),(148,1),(182,-2)])
  | 74 => (1, [(239,-1)])
  | 75 => (2, [(14,-1),(16,1),(22,-1),(46,-2),(124,-2),(148,-1),(182,2),(234,2)])
  | 76 => (1, [(5,-1),(103,-1),(119,-1),(179,-1)])
  | 77 => (1, [(236,1)])
  | 78 => (1, [(241,-1)])
  | 79 => (1, [(240,1)])
  | 80 => (1, [(15,1),(53,1),(113,-1),(119,-1),(187,1)])
  | _ => (0, [])
def rest (p:Nat) := scaled (witness p).1 (discrepancy p) ++
    scaled (-1) (combo gRow (witness p).2)
theorem certificate_table : (List.range 81).all (fun p=>
    (witness p).1==1 || (witness p).1==2) = true ∧
    (List.range 81).all (fun p=> (reduce (rest p)).isEmpty)=true := by decide

variable {R:Type} [CommRing R]
def physical (w:Nat→R) := ∀r, r<243 → val w (generator r)=0
def wave (a b c:R) (p:Nat) := a*(A p:R)+b*(B p:R)+c*(C p:R)

theorem from_components (a b c:R) : physical (wave a b c) := by
 have cast3 (s:Form) : val (wave a b c) s =
    a*(val (R:=Int) A s:R)+b*(val (R:=Int) B s:R)+c*(val (R:=Int) C s:R) := by
   induction s with
   | nil=>simp [val];grind
   | cons hd s ih=>
     rcases hd with ⟨k,u⟩
     have hu: ((u:Int):Int)=u := rfl
     simp only [val,wave,Ring.intCast_add,Ring.intCast_mul,hu] at ih ⊢
     change _=a*((u:R)*(A k:R)+_)+b*((u:R)*(B k:R)+_)+c*((u:R)*(C k:R)+_)
     rw [ih];grind
 intro r hr
 have z:=List.all_eq_true.mp invariant_table r (List.mem_range.mpr hr)
 rw [Bool.and_eq_true,Bool.and_eq_true] at z
 rw [cast3,eq_of_beq z.1.1,eq_of_beq z.1.2,eq_of_beq z.2];grind

theorem constraint_at (w:Nat→R) (hw:physical w) (p:Nat) (hp:p<81) :
    ((witness p).1:R)*val w (discrepancy p)=0 := by
 have h0:=List.all_eq_true.mp certificate_table.2 p (List.mem_range.mpr hp)
 have he:reduce (rest p)=[] := by cases hz:reduce (rest p) <;> simp [hz] at *
 have e:=val_reduce w (rest p)
 rw [he] at e
 have r0:∀r,val w (gRow r)=0 := by
   intro r;by_cases hr:r<243
   · simpa [gRow,hr] using hw r hr
   · simp [gRow,hr,val]
 simp only [rest,val_append,val_scaled,val_combo,val_vanishing _ _ r0,val] at e;grind

/-- Every amplitude of a Gauss singlet is fixed by three actual tensor
entries. This is not just a count of three intertwiners. -/
theorem complete (w:Nat→R) (hw:physical w) (p:Nat) (hp:p<81)
    (half:R) (halfLaw:half*2=1) :
    w p=wave (w 36) (w 30) (w 12) p := by
 have e:=constraint_at w hw p hp
 have hc:=List.all_eq_true.mp certificate_table.1 p (List.mem_range.mpr hp)
 rw [Bool.or_eq_true] at hc
 have z:val w (discrepancy p)=0 := by
   rcases hc with h|h
   · rw [eq_of_beq h] at e;grind
   · rw [eq_of_beq h] at e
     have ee:=congrArg (fun t:R=>half*t) e
     have h2:((2:Int):R)=2 := by grind
     simp only [h2] at ee;grind
 simp only [discrepancy,val,Ring.intCast_neg] at z
 unfold wave;grind

theorem independent (a b c:R) : wave a b c 36=a ∧ wave a b c 30=b ∧ wave a b c 12=c := by
 have h:=pivots
 simp only [Prod.mk.injEq] at h
 rcases h with ⟨⟨a0,b0,c0⟩,⟨a1,b1,c1⟩,⟨a2,b2,c2⟩⟩
 simp only [wave,a0,b0,c0,a1,b1,c1,a2,b2,c2];grind
#print axioms complete
#print axioms from_components
end LQG.Geometry.SpinOneSingletSpace
