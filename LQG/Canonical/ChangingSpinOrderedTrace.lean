import LQG.Canonical.ChangingSpinWordWard
import LQG.Canonical.ChangingSpinInteriorLaw
/-! Arbitrary ordered physical histories, not just the strictly raising
test sequence. The initial condition at any old interior vertex is
bounded by the optical identity, without controlling the maximum spin
or the branching pattern seen in its earlier history. -/
namespace LQG.Canonical.OrderedTrace
open Lean.Grind Std ConeHP ConePencil AllWordGreen FullTrace SpinForm BulkSpin WordWard
variable {K R:Type}[CommRing K][Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def tipAt(σ:Nat→Bool):Nat→Nat
  | 0=>0 | i+1=>nextT (tipAt σ i) (σ i)
theorem step2(t:Nat)(b:Bool):nextT t b≤t+2 ∧ t≤nextT t b+2:=by
  unfold nextT ShellRates.next;cases b <;>simp <;>omega
theorem drift2(σ:Nat→Bool)(i k:Nat):
    tipAt σ (i+k)≤tipAt σ i+2*k ∧ tipAt σ i≤tipAt σ (i+k)+2*k:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have h:=step2 (tipAt σ (i+k)) (σ (i+k))
    change nextT (tipAt σ (i+k)) (σ (i+k))≤_ ∧ _≤nextT (tipAt σ (i+k)) (σ (i+k))+_;omega
theorem drift_between(σ:Nat→Bool)(i j:Nat)(h:i≤j):
    tipAt σ j≤tipAt σ i+2*(j-i) ∧ tipAt σ i≤tipAt σ j+2*(j-i):=by
  have b:=drift2 σ i (j-i);rwa [show i+(j-i)=j by omega] at b
theorem root_distance(σ:Nat→Bool)(i:Nat):tipAt σ i≤2*i:=by
  have h:=(drift2 σ 0 i).1;simpa only [tipAt,Nat.zero_add] using h
def path(σ:Nat→Bool)(n j:Nat):(k:Nat)→V (n+k)
  | 0=>.root | k+1=>.child (σ j) (path σ n (j+1) k)
def value(σ:Nat→Bool)(a:Nat→Bool→K)(M:Nat→Nat→K)(D:Nat):Nat→K
  | 0=>M D 0
  | i+1=>update (a (tipAt σ i) (σ i)) (M (D-(i+1)) (tipAt σ (i+1))) (value σ a M D i)
theorem follow_path (σ:Nat→Bool)(a:Nat→Bool→K)(M:Nat→Nat→K)(D n k i:Nat)(fit:D=i+(n+k)):
    follow nextT a M (n+k) (tipAt σ i) (value σ a M D i) (path σ n i k)=value σ a M D (i+k):=by
  induction k generalizing i with
  | zero=>rfl
  | succ k ih=>
    change follow nextT a M (n+k) (tipAt σ (i+1))
      (update (a (tipAt σ i) (σ i)) (M (n+k) (tipAt σ (i+1))) (value σ a M D i)) (path σ n (i+1) k)=_
    have reached:update (a (tipAt σ i) (σ i)) (M (n+k) (tipAt σ (i+1))) (value σ a M D i)=value σ a M D (i+1):=by
      simp only [value,show D-(i+1)=n+k by omega]
    rw [reached];simpa only [show i+1+k=i+(k+1) by omega] using ih (i+1) (by omega)

theorem path_entry (σ:Nat→Bool)(a:Nat→Bool→K)(M:Nat→Nat→K)(n i:Nat):
    entry nextT a M (n+i) 0 (path σ n 0 i) (path σ n 0 i)=value σ a M (n+i) i:=by
  rw [FullTrace.diagonal]
  simpa only [Nat.zero_add,tipAt,value] using follow_path σ a M (n+i) n i 0 (by omega)
noncomputable def full {J:RatLift R}(L:Lift R K)(Q:Roots J)(g x y:R)(σ:Nat→Bool)(i spare:Nat):K:=
  let T:=tipAt σ i
  entry nextT (hopScaled L Q T) (greenScaled L Q T g x y) (spare+i) 0 (path σ spare 0 i) (path σ spare 0 i)
theorem prefix_cap {J:RatLift R}(L:Lift R K)(N:Magnitude K R)(Q:Roots J)(star:Adj L N)
    (embed:∀r:R,0≤r→N.norm (L.f r)=r)(σ:Nat→Bool)(T D i:Nat)(fit:i≤D)(g x y:R)(yp:0<y):
    N.norm (value σ (hopScaled L Q T) (greenScaled L Q T g x y) D i)≤y⁻¹:=by
  let a:=hopScaled L Q T;let w:=wtScaled Q T;let M:=greenScaled L Q T g x y
  let sh:=fun u=>x-g*casScaled Q T u
  have sq(j:Nat)(b:Bool):a j b*a j b=L.f (w j b):=by rw [←show (a j b)^2=a j b*a j b by grind,hop_sq]
  have wn(j:Nat)(b:Bool):0≤w j b:=OrderedRing.mul_nonneg OrderedRing.sq_nonneg OrderedRing.sq_nonneg
  have base:=homogeneous L nextT sh w y yp wn a sq
  let p:=path σ (D-i) 0 i
  let E:=entry nextT a M (D-i+i) 0 p
  have b:=diagonal_cap star embed nextT sh (fun u b=>scale T*signed Q u b) y yp (D-i+i) 0 p E
    (fun q=>all_rows nextT (diagonal L sh y) a M base (D-i+i) 0 p q)
  change N.norm (entry nextT a M (D-i+i) 0 (path σ (D-i) 0 i) (path σ (D-i) 0 i))≤y⁻¹ at b
  rw [path_entry,show D-i+i=D by omega] at b;exact b

theorem weight_near {J:RatLift R}(Q:Roots J)(k T u:Nat)(high:k+1≤T)(lo:T≤u+k)(hi:u≤T+k)(b:Bool):
    let e:=variation (R:=R) k T;let w:=wtScaled Q T u b;
    -13*e≤2*w-1 ∧ 2*w-1≤13*e ∧ 0≤w ∧ w≤4:=by
  have edge:=near_edge Q k T u high lo hi
  obtain ⟨_,_,_,sum,l,r,c⟩:=near_site Q k T u high lo hi
  have ep:0≤variation (R:=R) k T:=(variation_size Q k T high).1
  have wn(z:Bool):0≤wtScaled Q T u z:=OrderedRing.mul_nonneg OrderedRing.sq_nonneg OrderedRing.sq_nonneg
  have tr:=wn true;have fl:=wn false
  cases b <;>dsimp only at * <;>constructor <;>grind
#print axioms prefix_cap
#print axioms weight_near
end LQG.Canonical.OrderedTrace
