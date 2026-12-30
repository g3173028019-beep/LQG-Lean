import LQG.Geometry.EqualSpinVolumeChain
/-! State-dependent quadratic form and universal edge bound of the true
four-spin volume Jacobi chain. Use Q's positive real phase gauge. The
quantities quad and norm yield normalized Q readout quad/(4 norm). -/
namespace LQG.Geometry.VolumeRayleighForm
open Lean.Grind LQG.Geometry.EqualSpinVolumeChain LQG.Geometry.FourFaceFiniteTransform
open LQG.Geometry.FourFaceVolumeTrace LQG.Geometry.EqualSpinVolumeSynthesis
set_option maxHeartbeats 1600000
def quad (n:Nat) (f g:Nat→Rat) := sums (n+1) (fun k=>f k*path n g k)
def norm (n:Nat) (f:Nat→Rat) := sums (n+1) (fun k=>wt k*(f k)^2)
theorem nonnegative_sum (m:Nat) (f:Nat→Rat) (h:∀k,k<m→0≤f k) : 0≤sums m f := by
 induction m with
 | zero=>rfl
 | succ m ih=>have a:=ih (fun k hk=>h k (by omega));have b:=h m (by omega);rw [sums];grind
theorem mono (m:Nat) (f g:Nat→Rat) (h:∀k,k<m→f k≤g k) : sums m f≤sums m g := by
 induction m with
 | zero=>rfl
 | succ m ih=>have a:=ih (fun k hk=>h k (by omega));have b:=h m (by omega);simp only [sums];grind
theorem remove_last (n:Nat) (f:Nat→Rat) (z:f n=0) : sums (n+1) f=sums n f := by rw [sums,z];grind
def fromLow (n:Nat) (f:Nat→Rat) : Nat→Rat | 0=>0 | k+1=>W n (k+1)*f k
def fromHigh (n:Nat) (f:Nat→Rat) (k:Nat) := W n (k+1)*f (k+1)
theorem edges (n:Nat) (f g:Nat→Rat) : quad n f g =
 sums n (fun k=>W n (k+1)*(f k*g (k+1)+f (k+1)*g k)) := by
 let a:=fun k=>f k*fromLow n g k
 let b:=fun k=>f k*fromHigh n g k
 let c:=fun k=>W n (k+1)*(f (k+1)*g k)
 have src:quad n f g=sums (n+1) (fun k=>a k+b k) := by
   unfold quad;apply sum_congr;intro k _;cases k <;> simp only [a,b,path,fromLow,fromHigh] <;> grind
 have eq:sums (n+1) c=sums (n+1) a := by
   apply shift_up
   · dsimp [c];rw [(end_weights n).2];grind
   · dsimp [a,fromLow];grind
   · intro k _;dsimp [a,c,fromLow];grind
 have zb:b n=0:=by dsimp [b,fromHigh];rw [(end_weights n).2];grind
 have zc:c n=0:=by dsimp [c];rw [(end_weights n).2];grind
 rw [src,sum_add,←eq,remove_last _ _ zb,remove_last _ _ zc,←sum_add]
 apply sum_congr;intro k _;dsimp [b,c,fromHigh];grind

theorem diag_weights (n:Nat) (g:Nat→Rat) : sums n (fun k=>W n (k+1)*(g k+g (k+1)))=
  sums (n+1) (fun k=>(W n k+W n (k+1))*g k) := by
 let a:=fun k=>W n (k+1)*g k
 let b:=fun k=>W n k*g k
 have z:a n=0 := by dsimp [a];rw [(end_weights n).2];grind
 have y:b 0=0 := by dsimp [b];rw [(end_weights n).1];grind
 have e:sums n (fun k=>b (k+1))=sums (n+1) b := by have h:=sum_shift n b;rw [y] at h;rw [sums];grind
 have eq:=sum_congr n (fun k=>W n (k+1)*(g k+g (k+1))) (fun k=>a k+b (k+1)) (fun k _=>by dsimp [a,b];grind)
 rw [eq,sum_add,e,←remove_last _ _ z,←sum_add]
 apply sum_congr;intro k _;dsimp [a,b];grind

theorem row_bound (n:Nat) (f:Nat→Rat) (L:Rat) (hl:∀k,k≤n→W n k+W n (k+1)≤L*wt k) :
 -L*norm n f≤quad n f f ∧ quad n f f≤L*norm n f := by
 let t:=fun k=>W n (k+1)*((f k)^2+(f (k+1))^2)
 let e:=fun k=>W n (k+1)*(f k*f (k+1)+f (k+1)*f k)
 have sq (x:Rat) : 0≤x^2 := by
   by_cases h:0≤x
   · have z:=OrderedRing.mul_nonneg h h;grind
   · have hn:0≤ -x:=by grind
     have z:=OrderedRing.mul_nonneg hn hn;grind
 have bd (k:Nat) (h:k<n) : -t k≤e k ∧ e k≤t k := by
   have p:=sq (f k+f (k+1));have q:=sq (f k-f (k+1));have w:=w_nonneg n (k+1) (by omega)
   have p':=OrderedRing.mul_nonneg w p;have q':=OrderedRing.mul_nonneg w q
   unfold e t;grind
 have up:=mono n e t (fun k h=>(bd k h).2)
 have lo:=mono n (fun k=>(-1:Rat)*t k) e (fun k h=>by have hh:=(bd k h).1;grind)
 rw [sum_scale] at lo
 have final:sums n t≤L*norm n f := by
   change sums n (fun k=>W n (k+1)*((f k)^2+(f (k+1))^2))≤_
   rw [diag_weights n (fun k=>(f k)^2)];unfold norm;rw [←sum_scale]
   apply mono;intro k hk
   have r:=OrderedRing.mul_le_mul_of_nonneg_right (hl k (by omega)) (sq (f k));grind
 rw [edges];change -L*norm n f≤sums n e ∧ sums n e≤L*norm n f;grind
#print axioms row_bound
#print axioms edges
end LQG.Geometry.VolumeRayleighForm
