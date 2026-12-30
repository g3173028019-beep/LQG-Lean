import LQG.Geometry.DipoleProductDensity
/-! The actual pure Haar dipole F=3 S⊗S+T⊗T and the normalized identity
mixture written as explicit full tensor density coefficients. Each array
carries the same norm 576; no omission of off-diagonal coherences. -/
namespace LQG.Geometry.IsotropicDipoleCoefficients
open Lean.Grind
open LQG.Geometry.DipoleShapeTomographicBasis LQG.Geometry.DipoleProductDensity
open LQG.Geometry.DipoleSeparableShapeBound LQG.Geometry.TetraDipoleJointReadout
open LQG.Geometry.TetraShapeMagnetic LQG.Geometry.TetraShapePolarization
open LQG.Geometry.HermitianSpinorCriterion
variable {R C:Type} [Field R] [Field C]
attribute [local instance] Semiring.natCast Ring.intCast

def pick : Bool→Bool→Pos | false,false=>.ss | false,true=>.st | true,false=>.ts | true,true=>.tt
def coeffF : Bool→Bool→Int | false,false=>3 | true,true=>1 | _,_=>0
def thermal : Pos→Int | .ss=>3 | .tt=>1 | _=>0
def bell : Pos→Pos→Int
  | .ss,.ss=>18 | .st,.st | .ts,.ts=>6 | .tt,.tt=>2 | _,_=>0
def density (v:R) (p q:Pos) : R :=
  (1-v)*(thermal p:R)*(thermal q:R)+v*(bell p q:R)
theorem outer (a b c d:Bool) :
    bell (pick a b) (pick c d)=2*coeffF a c*coeffF b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def setting : Obs→Option Setting | .unit=>none | .angle01=>some .e01 | .angle12=>some .e12 | .orient=>some .orientation
def tab2 (v:R) (o q:Obs) : R := match setting o,setting q with
  | none,none=>2 | some a,some b=>v*(correlation2 a b:R) | _,_=>0

theorem dipole_table (i v:R) (hi:i*i= -1) (o q:Obs) :
    2*joint i (density v) o q=576*tab2 v o q := by
  have h:=actual_grams
  cases o <;> cases q <;> simp only [DipoleShapeTomographicBasis.joint,response,form,h.1,h.2.1,h.2.2.1,h.2.2.2.2,
    select,density,bell,thermal,tab2,setting,correlation2] <;> grind

theorem mapNat (e:Inclusion R C) (n:Nat) : e.f (n:R)=(n:C) := by
  induction n with
  | zero=>simpa only [Semiring.natCast_zero] using e.zero
  | succ n ih=>simp only [Semiring.natCast_succ,e.add,e.one,ih]
theorem mapNeg (e:Inclusion R C) (z:R) : e.f (-z)= -e.f z := by
  have h:=e.add z (-z);rw [show z+ -z=0 by grind,e.zero] at h;grind
theorem mapInt (e:Inclusion R C) (z:Int) : e.f (z:R)=(z:C) := by
  cases z with
  | ofNat n=>simp only [Int.ofNat_eq_natCast,Ring.intCast_natCast,mapNat]
  | negSucc n=>simp only [Int.negSucc_eq,Ring.intCast_neg,Ring.intCast_add,Ring.intCast_one,Ring.intCast_natCast,
    mapNeg,e.add,e.one,mapNat]
theorem mapTwo (e:Inclusion R C) : e.f (2:R)=2 := by simpa only [Semiring.natCast_eq_ofNat] using mapNat e 2
theorem natural_table (e:Inclusion R C) (v:R) (o q:Obs) : e.f (tab2 v o q)=tab2 (e.f v) o q := by
  unfold tab2;cases setting o <;> cases setting q <;> simp only [e.mul,e.zero,mapTwo,mapInt]

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem target_double (v:R) (L:List (Term R)) (hm:model (noisy v) L) (o q:Obs) :
    2*sumF L (fun z=>z.w*localValue z.l o*localValue z.r q)=tab2 v o q := by
  have h0 (s t:Setting) : 2*correlation L s t=v*(correlation2 s t:R) := by
    rw [hm.2.2.2 s t];simp only [noisy,Field.div_eq_mul_inv];have h:=invTwo (R:=R);grind
  have h1 (s:Setting) :=hm.2.2.1 s
  have hw:=hm.2.1
  cases o <;> cases q <;> simp only [localValue,tab2,setting,Semiring.mul_one,Semiring.one_mul]
  all_goals first | exact h0 _ _ | change 2*weight L=2;rw [hw];grind |
    change 2*marginal L Term.l _=0;rw [(h1 _).1];grind |
    change 2*marginal L Term.r _=0;rw [(h1 _).2];grind

#print axioms outer
#print axioms dipole_table
#print axioms target_double
end LQG.Geometry.IsotropicDipoleCoefficients
