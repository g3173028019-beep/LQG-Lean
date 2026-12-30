import Std
namespace LQG.SpinFoam.FiveOneCubicHolder
open Lean.Grind Std
variable {I K : Type} [Field K]
def tot : List I → (I→K) → K
  | [], _ => 0
  | i::t, f => f i+tot t f
private theorem tot_add (t : List I) (a b : I→K) :
    tot t (fun i=>a i+b i)=tot t a+tot t b := by
  induction t with
  | nil => simp only [tot];grind only
  | cons i t h => simp only [tot,h];grind only
private theorem tot_l (t : List I) (a : I→K) (c : K) :
    tot t (fun i=>c*a i)=c*tot t a := by
  induction t with
  | nil => simp only [tot];grind only
  | cons i t h => simp only [tot,h];grind only
private theorem tot_r (t : List I) (a : I→K) (c : K) :
    tot t (fun i=>a i*c)=tot t a*c := by
  induction t with
  | nil => simp only [tot];grind only
  | cons i t h => simp only [tot,h];grind only
private def tri (t : List I) (f : I→I→I→K) :=
  tot t (fun i=>tot t (fun j=>tot t (fun k=>f i j k)))
private theorem tri_l (t : List I) (f : I→I→I→K) (c : K) :
    tri t (fun i j k=>c*f i j k)=c*tri t f := by simp only [tri,tot_l]
private theorem tri_add (t : List I) (f g : I→I→I→K) :
    tri t (fun i j k=>f i j k+g i j k)=tri t f+tri t g := by simp only [tri,tot_add]
private theorem tri_prod (t : List I) (a b c : I→K) :
    tri t (fun i j k=>a i*b j*c k)=tot t a*tot t b*tot t c := by
  simp only [tri,tot_l,tot_r]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
private theorem tot_mono (t : List I) {a b : I→K} (h : ∀i,a i≤b i) : tot t a≤tot t b := by
  induction t with
  | nil => simp only [tot];grind
  | cons i t ih => simp only [tot];have e:=h i;grind
private theorem cubYoung (x y z : K) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    3*x*y*z≤x^3+y^3+z^3 := by
  have s : 0≤x+y+z := by grind
  have p : 0≤(x-y)^2 := OrderedRing.sq_nonneg
  have q : 0≤(y-z)^2 := OrderedRing.sq_nonneg
  have r : 0≤(z-x)^2 := OrderedRing.sq_nonneg
  have t : 0≤(x-y)^2+(y-z)^2+(z-x)^2 := by grind
  have H:=OrderedRing.mul_nonneg s t
  have E : (x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2)=2*(x^3+y^3+z^3-3*x*y*z) := by grind only
  rw [E] at H;grind

theorem holder3 (t : List I) (a b c : I→K) (ha : ∀i,0≤a i) (hb : ∀i,0≤b i) (hc : ∀i,0≤c i) :
    (tot t (fun i=>a i*b i*c i))^3 ≤ tot t (fun i=>(a i)^3)*tot t (fun i=>(b i)^3)*tot t (fun i=>(c i)^3) := by
  have pos (i j k : I) : 0≤a i*b j*c k := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (ha i) (hb j)) (hc k)
  have pt (i j k : I) : 3*((a i*b i*c i)*(a j*b j*c j)*(a k*b k*c k)) ≤
      (a i)^3*(b j)^3*(c k)^3+(c i)^3*(a j)^3*(b k)^3+(b i)^3*(c j)^3*(a k)^3 := by
    have H:=cubYoung (a i*b j*c k) (a j*b k*c i) (a k*b i*c j) (pos i j k) (pos j k i) (pos k i j)
    grind only
  have H:=tot_mono t (fun i=>tot_mono t (fun j=>tot_mono t (fun k=>pt i j k)))
  change tri t _ ≤ tri t _ at H
  simp only [tri_l,tri_add,tri_prod] at H
  grind only

def cells (a b : Fin 5) := ([0,1,2,3,4] : List (Fin 5)).filter (fun i=>(i != a)&&(i != b))
theorem faceHasThree : ∀ a b : Fin 5, a≠b → (cells a b).length=3 := by decide +kernel
#print axioms holder3
end LQG.SpinFoam.FiveOneCubicHolder
