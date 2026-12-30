/- Structural rank test for any fully noncoplanar real ray chirotope.
Every wedge row has two zero entries and all other entries ±1.
The mod-two row equations force a primitive kernel vector (if any)
to have only odd coordinates and even length. Rational rank and
physical incidence identification are analytic in the note. -/
namespace LQG.Geometry.QSDGenericValenceParity

def isum (x:Nat→Int) : Nat→Int
 | 0=>0
 | n+1=>isum x n + x n

def omitted (x:Nat→Int) (i j:Nat) : Nat→Int
 | 0=>0
 | n+1=>omitted x i j n + (if n=i ∨ n=j then 0 else x n)

def row (a x:Nat→Int) (i j:Nat) : Nat→Int
 | 0=>0
 | n+1=>row a x i j n + (if n=i ∨ n=j then 0 else a n*x n)

theorem sign_mod_two (a x:Int) (h:a=1∨a= -1) :
 (a*x)%2 = x%2 := by
 rcases h with h|h
 · simp [h]
 · rw [h]; simp

theorem row_parity (a x:Nat→Int) (i j n:Nat)
 (h:∀ k<n, k≠i→k≠j→a k=1∨a k= -1) :
 row a x i j n %2=omitted x i j n %2 := by
 induction n with
 | zero => rfl
 | succ n ih =>
   have prev:=ih (fun k hk hi hj=>h k (by omega) hi hj)
   simp only [row,omitted]
   by_cases hh:n=i ∨ n=j
   · simp [hh,prev]
   · have hi:n≠i:=fun hh' =>hh (Or.inl hh')
     have hj:n≠j:=fun hh' =>hh (Or.inr hh')
     have hh2:=sign_mod_two (a n) (x n) (h n (by omega) hi hj)
     simp [hh]
     omega

theorem omitted_identity (x:Nat→Int) (i j n:Nat) (hij:i≠j) :
 omitted x i j n=isum x n-(if i<n then x i else 0)-(if j<n then x j else 0) := by
 induction n with
 | zero => simp [omitted,isum]
 | succ n ih =>
   simp only [omitted,isum]
   rw [ih]
   by_cases hi:n=i
   · subst i
     have hj:n≠j:=hij
     simp [hj]
     split <;> split <;> omega
   · by_cases hj:n=j
     · subst j
       simp [hi]
       split <;> split <;> omega
     · simp [hi,hj]
       split <;> split <;> split <;> split <;> omega

theorem row_equation (a x:Nat→Int) (i j n:Nat) (hi:i<n) (hj:j<n)
 (hij:i≠j) (h:∀ k<n,k≠i→k≠j→a k=1∨a k= -1)
 (hz:row a x i j n=0) :
 (isum x n-x i-x j)%2=0 := by
 have q:=row_parity a x i j n h
 rw [hz,omitted_identity x i j n hij] at q
 simp [hi,hj] at q
 exact q.symm

-- Abstract parity equations for distinct indices at any valence >=3.
theorem all_coordinate_parities (x:Nat→Int) (n:Nat) (hn:3≤n)
 (h:∀ i<n,∀ j<n, i≠j→(isum x n-x i-x j)%2=0)
 (i j:Nat) (hi:i<n) (hj:j<n) : x i%2=x j%2 := by
 by_cases hij:i=j
 · simp [hij]
 · let k:=if i≠0 ∧ j≠0 then 0 else if i≠1 ∧ j≠1 then 1 else 2
   have hk:k<n := by
     dsimp [k];split <;> try omega
     split <;> omega
   have hki:k≠i := by
     dsimp [k];split <;> try omega
     split <;> omega
   have hkj:k≠j := by
     dsimp [k];split <;> try omega
     split <;> omega
   have h1:=h i hi k hk (Ne.symm hki)
   have h2:=h j hj k hk (Ne.symm hkj)
   omega
theorem odd_sum (x:Nat→Int) (n:Nat) (h:∀ i<n,x i%2=1) :
 isum x n%2=(Int.ofNat n)%2 := by
 induction n with
 | zero => rfl
 | succ n ih =>
   have hp:=ih (fun i hi=>h i (by omega))
   have hx:=h n (by omega)
   change (isum x n+x n)%2=(Int.ofNat n+1)%2
   omega
theorem primitive_kernel_parity (x:Nat→Int) (n:Nat) (hn:3≤n)
 (h:∀ i<n,∀ j<n,i≠j→(isum x n-x i-x j)%2=0)
 (hodd:∃ i<n,x i%2=1) :
 (∀ i<n,x i%2=1) ∧ (Int.ofNat n)%2=0 := by
 obtain ⟨j,hj,ho⟩:=hodd
 have all:∀ i<n,x i%2=1:=fun i hi=>
  (all_coordinate_parities x n hn h i j hi hj).trans ho
 refine ⟨all,?_⟩
 have h0:=h 0 (by omega) 1 (by omega) (by decide)
 have p0:=all 0 (by omega)
 have p1:=all 1 (by omega)
 have q:=odd_sum x n all
 omega
-- The even-valence lower bound is sharp, but full rank is also
-- physically realizable. These are determinants of six actual rays.
abbrev V := Int×Int×Int
abbrev M := List (List Int)
def rays : List V := [(1,0,0),(0,1,0),(0,0,1),(-1,-1,-1),(-4,4,3),(-3,-4,-1)]
def v (i:Nat) := rays[i]?.getD (0,0,0)
def det (a b c:V) :=
 a.1*(b.2.1*c.2.2-b.2.2*c.2.1) -
 a.2.1*(b.1*c.2.2-b.2.2*c.1) + a.2.2*(b.1*c.2.1-b.2.1*c.1)
def sg (x:Int) : Int := if x>0 then 1 else if x<0 then -1 else 0
def picked := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,4)]
def realMinor : M := picked.map (fun e=>(List.range 6).map (fun k=>sg (det (v e.1) (v e.2) (v k))))
def adj : M :=
 [[-2,1,2,1,-1,3],[-2,-3,-2,-1,-1,1],[0,-1,-2,-1,-1,1],
 [0,1,0,-1,-1,1],[0,1,2,1,-1,1],[-2,-1,0,1,-1,1]]
def ix (a:M) (i j:Nat) : Int := ((a[i]?.getD [])[j]?).getD 0
def mul6 (a b:M) : M := (List.range 6).map (fun i=>
 (List.range 6).map (fun j=>((List.range 6).map (fun k=>ix a i k*ix b k j)).sum))
def id2 : M := (List.range 6).map (fun i=>(List.range 6).map (fun j=> if i=j then 2 else 0))
def noncoplanar : Bool :=
 (List.range 6).all (fun i=>(List.range 6).all (fun j=>(List.range 6).all (fun k=>
   !(i<j && j<k) || det (v i) (v j) (v k) != 0)))
theorem even_full_rank : noncoplanar=true ∧ mul6 adj realMinor=id2 := by decide +kernel

-- On the genuine six moment-curve rays t(x)=(1,x,x²),
-- the alternating null direction actually occurs.
def moment (i:Nat) : V := (1,Int.ofNat i,(Int.ofNat i)^2)
def rowAlternating (i j:Nat) :=
 ((List.range 6).map (fun k=>sg (det (moment i) (moment j) (moment k)) *
   (if k%2=0 then 1 else -1))).sum
theorem even_rank_defect_realized :
 (List.range 6).all (fun i=>(List.range 6).all (fun j=>
  rowAlternating i j == 0)) = true := by decide +kernel
#print axioms row_equation
#print axioms all_coordinate_parities
#print axioms primitive_kernel_parity
#print axioms even_full_rank
#print axioms even_rank_defect_realized
end LQG.Geometry.QSDGenericValenceParity
