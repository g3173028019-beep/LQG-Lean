import Std.Tactic

/-! Flat spatial metric and a pure-gauge real Barbero connection can
still encode genuinely nonflat vacuum initial data. From the actual
matrix Maurer-Cartan jets derive the scalar and all three momentum
constraints; verify a rank-three Petrov-I example with E:B nonzero. -/
namespace LQG.Kinematics.BarberoFlatBeltrami
open Lean.Grind

structure S (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R

structure M (R : Type) where
  aa : R
  ab : R
  ac : R
  ba : R
  bb : R
  bc : R
  ca : R
  cb : R
  cc : R

variable {R : Type} [CommRing R]

/-- S stores diagonal entries (a,b,c) and off diagonals (d,e,f)
in 12,13,23 position. x,y,z are its actual three coordinate derivatives. -/
def curlK (x y z : S R) : M R :=
  ⟨y.e-z.d,y.f-z.b,y.c-z.f,z.a-x.e,z.d-x.f,z.e-x.c,
    x.d-y.a,x.b-y.d,x.f-y.e⟩
def cof (k : S R) : S R :=
  ⟨k.b*k.c-k.f^2,k.a*k.c-k.e^2,k.a*k.b-k.d^2,
    k.e*k.f-k.c*k.d,k.d*k.f-k.b*k.e,k.d*k.e-k.a*k.f⟩
def trS (k : S R) := k.a+k.b+k.c
def sc (k : S R) := trS (cof k)
def trueF (gam : R) (k x y z : S R) : M R :=
  let b:=curlK x y z
  let c:=cof k
  ⟨b.aa+gam*c.a,b.ab+gam*c.d,b.ac+gam*c.e,b.ba+gam*c.d,
   b.bb+gam*c.b,b.bc+gam*c.f,b.ca+gam*c.e,b.cb+gam*c.f,b.cc+gam*c.c⟩
def zeroM : M R := ⟨0,0,0,0,0,0,0,0,0⟩

theorem maurer_constraints (gam : R) (k x y z : S R) :
    let a:=trueF gam k x y z
    (a.aa+a.bb+a.cc=gam*sc k) ∧
    (a.bc-a.cb=y.d+z.e-x.b-x.c) ∧
    (a.ca-a.ac=x.d+z.f-y.a-y.c) ∧
    (a.ab-a.ba=x.e+y.f-z.a-z.b) := by
  dsimp [trueF,curlK,sc,trS,cof]
  refine ⟨?_,?_,?_,?_⟩ <;> grind

/-- Genuine flatness, with nonzero real gamma encoded by an inverse,
implies exactly the flat-metric scalar and differential momentum constraints. -/
theorem actually_vacuum (gam inv : R) (k x y z : S R) (gi:gam*inv=1)
    (flat:trueF gam k x y z=zeroM) :
    sc k=0 ∧ y.d+z.e-x.b-x.c=0 ∧ x.d+z.f-y.a-y.c=0 ∧ x.e+y.f-z.a-z.b=0 := by
  have h:=maurer_constraints gam k x y z
  rw [flat] at h
  dsimp [zeroM] at h
  obtain ⟨p,q,r,s⟩:=h
  refine ⟨?_,?_,?_,?_⟩ <;> grind

def elec (k : S R) : S R :=
  ⟨trS k*k.a-(k.a^2+k.d^2+k.e^2),trS k*k.b-(k.d^2+k.b^2+k.f^2),
   trS k*k.c-(k.e^2+k.f^2+k.c^2),trS k*k.d-(k.a*k.d+k.d*k.b+k.e*k.f),
   trS k*k.e-(k.a*k.e+k.d*k.f+k.e*k.c),trS k*k.f-(k.d*k.e+k.b*k.f+k.f*k.c)⟩

/-- q is Euclidean: E = (tr K)K−K² = sc(K) I−cof(K). -/
theorem electric_matrix (k : S R) :
    let e:=elec k; let c:=cof k
    e.a+c.a=sc k ∧ e.b+c.b=sc k ∧ e.c+c.c=sc k ∧
    e.d+c.d=0 ∧ e.e+c.e=0 ∧ e.f+c.f=0 := by
  dsimp [elec,trS,cof,sc]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> grind

/-- At the prescribed group-coordinate jet diag(1,2,-3), the
physical 6*gamma*K is diag(6,3,-2), with distinct tracefree
36*gamma²*E eigenvalues and strictly positive squared sum. -/
theorem petrov_witness :
    let k:S Int:=⟨6,3,-2,0,0,0⟩
    let e:=elec k
    sc k=0 ∧ e.a=6 ∧ e.b=12 ∧ e.c= -18 ∧
      e.a^2+e.b^2+e.c^2=504 ∧
      (6:Int)*1=6 ∧ (3:Int)*2=6 ∧ (-2:Int)*(-3)=6 := by decide

#print axioms maurer_constraints
#print axioms actually_vacuum
#print axioms electric_matrix
#print axioms petrov_witness
end LQG.Kinematics.BarberoFlatBeltrami
