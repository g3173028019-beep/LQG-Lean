import Std
namespace LQG.Canonical.CubicDustVectorDiracRank
def det3 (a b c d e f g h i : Int) : Int := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
theorem fourier_det (a b c : Int) : det3 0 c b c 0 a b a 0 = 2*a*b*c := by
  unfold det3
  grind
theorem face_odd (a sx sy : Int) : a*sx*sy*sy - (-a)*sx*sy*sy = 2*a*sx*(sy*sy) := by grind
theorem odd_rank (n : Int) : 2*(n^3-(7*n-6))+(n-1)*(n-3)*(n-5) = 3*(n-1)^3 := by grind
theorem even_rank (n : Int) : 2*(n^3-(10*n-12))+(n-2)*(n-4)*(n-6) = 3*(n-2)*(n^2-2*n+4) := by grind
end LQG.Canonical.CubicDustVectorDiracRank
