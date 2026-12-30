import Std
namespace LQG.SpinFoam.FiveOneBoundaryFrobenius
open Lean.Grind Std
variable {I J Z K : Type} [Field K]
def tot (t : List I) (f : I→K) : K := t.foldr (fun i s => f i+s) 0
private theorem tl (t : List I) (f : I→K) (c : K) :
    tot t (fun i=>c*f i)=c*tot t f := by
  induction t with
  | nil => simp [tot] <;> grind only
  | cons i t h => change c*f i+tot t (fun i=>c*f i)=c*(f i+tot t f);rw [h];grind only
private theorem tr (t : List I) (f : I→K) (c : K) :
    tot t (fun i=>f i*c)=tot t f*c := by
  induction t with
  | nil => simp [tot] <;> grind only
  | cons i t h => change f i*c+tot t (fun i=>f i*c)=(f i+tot t f)*c;rw [h];grind only
private theorem ta (t : List I) (f g : I→K) :
    tot t (fun i=>f i+g i)=tot t f+tot t g := by
  induction t with
  | nil => simp [tot] <;> grind only
  | cons i t h => change f i+g i+tot t (fun i=>f i+g i)=(f i+tot t f)+(g i+tot t g);rw [h];grind only
def sqsum2 (xs : List I) (ys : List J) (f : I→J→K) := tot xs (fun i=>tot ys (f i))
private theorem sl (xs : List I) (ys : List J) (f : I→J→K) (c : K) :
    sqsum2 xs ys (fun i j=>c*f i j)=c*sqsum2 xs ys f := by simp only [sqsum2,tl]
private theorem sa (xs : List I) (ys : List J) (f g : I→J→K) :
    sqsum2 xs ys (fun i j=>f i j+g i j)=sqsum2 xs ys f+sqsum2 xs ys g := by simp only [sqsum2,ta]
private theorem sp (xs : List I) (ys : List J) (f : I→K) (g : J→K) :
    sqsum2 xs ys (fun i j=>f i*g j)=tot xs f*tot ys g := by simp only [sqsum2,tl,tr]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
private theorem tm (t : List I) {f g : I→K} (h : ∀i, f i ≤ g i) : tot t f≤tot t g := by
  induction t with
  | nil => change (0:K)≤0;grind
  | cons i t ih => change f i+tot t f≤g i+tot t g;have e:=h i;grind
theorem cauchy (t : List I) (a b : I→K) :
    (tot t (fun i=>a i*b i))^2 ≤ tot t (fun i=>(a i)^2)*tot t (fun i=>(b i)^2) := by
  have pt (i j : I) : 2*((a i*b i)*(a j*b j)) ≤ (a i)^2*(b j)^2+(b i)^2*(a j)^2 := by
    have h : 0≤(a i*b j-b i*a j)^2 := OrderedRing.sq_nonneg
    grind only
  have h:=tm t (fun i=>tm t (fun j=>pt i j))
  change sqsum2 t t _ ≤ sqsum2 t t _ at h
  simp only [sl,sa,sp] at h
  grind only
theorem frobenius_merge (xs : List I) (ys : List J) (zs : List Z) (a : I→Z→K) (b : J→Z→K) :
    sqsum2 xs ys (fun i j=>(tot zs (fun z=>a i z*b j z))^2) ≤
      sqsum2 xs zs (fun i z=>(a i z)^2)*sqsum2 ys zs (fun j z=>(b j z)^2) := by
  have h:=tm xs (fun i=>tm ys (fun j=>cauchy zs (a i) (b j)))
  change sqsum2 xs ys _ ≤ sqsum2 xs ys (fun i j=>tot zs (fun z=>(a i z)^2)*tot zs (fun z=>(b j z)^2)) at h
  rw [sp] at h
  exact h
#print axioms frobenius_merge
end LQG.SpinFoam.FiveOneBoundaryFrobenius
