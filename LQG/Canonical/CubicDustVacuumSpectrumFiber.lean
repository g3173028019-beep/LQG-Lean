import Std
namespace LQG.Canonical.CubicDustVacuumSpectrumFiber
def image (a b c d e f : Rat) : Rat × Rat × Rat × Rat := (b-d,-c,-f,a+e)
theorem full_rank (s x y z : Rat) : image z s (-x) 0 0 (-y) = (s,x,y,z) := by simp [image] <;> grind
theorem face_rank (s x z : Rat) : image z s (-x) 0 0 0 = (s,x,0,z) := by simp [image] <;> grind
theorem null_pair (a b c d e f : Rat) (hs : b-d=0) (hx : -c=0) (hy : -f=0) (hz : a+e=0) :
    (a,b,c,d,e,f)=(a,b,0,b,-a,0) := by
  have hc : c=0 := by grind
  have hf : f=0 := by grind
  have he : e = -a := by grind
  have hd : d=b := by grind
  rw [hc,hf,he,hd]
theorem even_rank_counts (a : Nat) :
  4*(a^3+3*a^2+3*a)+3*(3*a^2+6*a)+3*(a+2)^2+6*(a+2)+8=4*(a+2)^3 := by grind
def fac : Nat → Nat | 0 => 1 | n+1 => (n+1)*fac n
theorem shell_factor (n : Nat) : fac (n+1)*fac (n+2)=(n+1)*(n+2)*(fac n*fac (n+1)) := by
  change ((n+1)*fac n)*((n+2)*fac (n+1)) = _
  grind
end LQG.Canonical.CubicDustVacuumSpectrumFiber
