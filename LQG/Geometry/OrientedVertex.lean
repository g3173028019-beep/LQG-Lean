import LQG.Geometry.SpinDual
import LQG.Geometry.VertexGaugeFlow

namespace LQG.Geometry.OrientedVertex
noncomputable section
open Matrix Finset
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite
open LQG.Geometry.VertexGaugeFlow LQG.Geometry.SpinDual
open Lightlike.SU2
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def tensor (n : ι→ℕ) (A : ∀ i,Matrix (dim n i) (dim n i) ℂ) : Mat (SpinBasis n) :=
  fun s t=>∏ i,A i (s i) (t i)

theorem tensor_mul (n : ι→ℕ) (A B : ∀ i,Matrix (dim n i) (dim n i) ℂ) :
    tensor n (fun i=>A i*B i)=tensor n A*tensor n B := by
  ext s t
  simp only [tensor,Matrix.mul_apply]
  rw [prod_univ_sum,Fintype.piFinset_univ]
  simp [prod_mul_distrib]

theorem tensor_one (n : ι→ℕ) : tensor n (fun _=>1)=1 := by
  ext s t
  have h := congrFun (congrFun (net_one n) s) t
  simpa only [tensor,net,OneMemClass.coe_one,spinMat_one] using h

theorem tensor_star (n : ι→ℕ) (A : ∀ i,Matrix (dim n i) (dim n i) ℂ) :
    (tensor n A)ᴴ=tensor n (fun i=>(A i)ᴴ) := by
  ext s t
  simp only [tensor,Matrix.conjTranspose_apply,star_prod]

def atEnd (n : ℕ) (incoming : Bool) (g:Lightlike.SU2) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  if incoming then (spinMat n g.val).map (starRingEnd ℂ) else spinMat n g.val

def orientNet (n : ι→ℕ) (incoming : ι→Bool) (g:Lightlike.SU2) :=
  tensor n (fun i=>atEnd (n i) (incoming i) g)

def changeEnd (n : ℕ) (incoming : Bool) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  if incoming then convertDual n else 1

def bridge (n : ι→ℕ) (incoming : ι→Bool) :=
  tensor n (fun i=>changeEnd (n i) (incoming i))

theorem local_intertwiner (n : ℕ) (b:Bool) (g:Lightlike.SU2) :
    spinMat n g.val * changeEnd n b=changeEnd n b * atEnd n b g := by
  cases b <;> simp [changeEnd,atEnd,arbitrary_dual]

theorem local_left (n : ℕ) (b:Bool) : (changeEnd n b)ᴴ*changeEnd n b=1 := by
  cases b <;> simp [changeEnd,dual_unitary_left]

theorem local_right (n : ℕ) (b:Bool) : changeEnd n b*(changeEnd n b)ᴴ=1 := by
  cases b <;> simp [changeEnd,dual_unitary_right]

theorem bridge_left (n : ι→ℕ) (incoming:ι→Bool) :
    (bridge n incoming)ᴴ*bridge n incoming=1 := by
  simp only [bridge,tensor_star,←tensor_mul,local_left,tensor_one]

theorem bridge_right (n : ι→ℕ) (incoming:ι→Bool) :
    bridge n incoming*(bridge n incoming)ᴴ=1 := by
  simp only [bridge,tensor_star,←tensor_mul,local_right,tensor_one]

/-- The incoming conjugate action used by graph holonomies is unitarily
 equivalent to the all-outgoing intertwiner convention in quantum geometry. -/
theorem intertwines (n : ι→ℕ) (incoming:ι→Bool) (g:Lightlike.SU2) :
    net n g * bridge n incoming=bridge n incoming * orientNet n incoming g := by
  change tensor n (fun i=>spinMat (n i) g.val)*tensor n (fun i=>changeEnd (n i) (incoming i))=
    tensor n (fun i=>changeEnd (n i) (incoming i))*tensor n (fun i=>atEnd (n i) (incoming i) g)
  simp only [←tensor_mul,local_intertwiner]

theorem orient_mul (n : ι→ℕ) (incoming:ι→Bool) (g h :Lightlike.SU2) :
    orientNet n incoming (g*h)=orientNet n incoming g*orientNet n incoming h := by
  unfold orientNet
  rw [←tensor_mul]
  congr 1
  funext i
  cases hb:incoming i <;> simp [atEnd,hb,spinMat_mul,Matrix.map_mul]

theorem bridge_inj (n : ι→ℕ) (incoming:ι→Bool) {u v : SpinBasis n→ℂ}
    (h : bridge n incoming*ᵥu=bridge n incoming*ᵥv) : u=v := by
  have hh := congrArg (fun w=>(bridge n incoming)ᴴ*ᵥw) h
  simpa only [mulVec_mulVec,bridge_left,one_mulVec] using hh

theorem fixed_iff (n : ι→ℕ) (incoming : ι→Bool) (v:SpinBasis n→ℂ) :
    (∀ g,orientNet n incoming g*ᵥv=v) ↔
      (∀ g,net n g*ᵥ(bridge n incoming*ᵥv)=bridge n incoming*ᵥv) := by
  constructor
  · intro h g
    rw [mulVec_mulVec,intertwines,←mulVec_mulVec,h g]
  · intro h g
    apply bridge_inj n incoming
    rw [mulVec_mulVec,←intertwines,←mulVec_mulVec,h g]

theorem fixed_gauss (n : ι→ℕ) (incoming : ι→Bool) (v:SpinBasis n→ℂ) :
    (∀ g,orientNet n incoming g*ᵥv=v) ↔
      gauss (geomLegs n) (bridge n incoming*ᵥv) :=
  (fixed_iff n incoming v).trans (group_gauss_iff n _)

def orientOp (n : ι→ℕ) (incoming:ι→Bool) (A:Mat (SpinBasis n)) :=
  (bridge n incoming)ᴴ*A*bridge n incoming

theorem op_into_outgoing (n : ι→ℕ) (incoming:ι→Bool) (A:Mat (SpinBasis n)) (v:SpinBasis n→ℂ) :
    bridge n incoming*ᵥ(orientOp n incoming A*ᵥv)=A*ᵥ(bridge n incoming*ᵥv) := by
  simp only [orientOp,mulVec_mulVec,←Matrix.mul_assoc,bridge_right,Matrix.one_mul]

theorem oriented_eigen (n : ι→ℕ) (incoming:ι→Bool) (A:Mat (SpinBasis n)) (v:SpinBasis n→ℂ) (lam:ℂ) :
    orientOp n incoming A*ᵥv=lam • v ↔
      A*ᵥ(bridge n incoming*ᵥv)=lam • (bridge n incoming*ᵥv) := by
  constructor
  · intro h
    rw [←op_into_outgoing,h,mulVec_smul]
  · intro h
    apply bridge_inj n incoming
    rw [op_into_outgoing,h,mulVec_smul]

#print axioms tensor_mul
#print axioms bridge_left
#print axioms bridge_right
#print axioms intertwines
#print axioms orient_mul
#print axioms fixed_gauss
#print axioms op_into_outgoing
#print axioms oriented_eigen
end
end LQG.Geometry.OrientedVertex
