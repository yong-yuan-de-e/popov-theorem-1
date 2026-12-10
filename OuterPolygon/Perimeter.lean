import OuterPolygon.Plane
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Set Metric Real MeasureTheory
open scoped Interval
noncomputable section
namespace OuterPolygon

def direction (θ : ℝ) : ℂ := ⟨cos θ,sin θ⟩
def support (K : Set ℂ) (v : ℂ) : ℝ := sSup ((coord v) '' K)
def width (K : Set ℂ) (v : ℂ) := support K v + support K (-v)
/-- Euclidean convex perimeter in Cauchy's mean-width representation. -/
def perimeter (K : Set ℂ) := ∫ θ in (0 : ℝ)..π, width K (direction θ)

theorem support_attained {K : Set ℂ} (hc : IsCompact K) (hn : K.Nonempty) (u : ℂ) :
    ∃ x ∈ K, support K u = coord u x := by
  obtain ⟨x,hx,hM⟩ := hc.exists_isMaxOn hn (coord u).continuous.continuousOn
  exact ⟨x,hx,IsGreatest.csSup_eq ⟨⟨x,hx,rfl⟩,
    by rintro _ ⟨z,hz,rfl⟩; exact isMaxOn_iff.mp hM z hz⟩⟩

theorem coord_le_support {K : Set ℂ} (hc : IsCompact K) {x} (hx : x ∈ K) (u : ℂ) :
    coord u x ≤ support K u := le_csSup (hc.image (coord u).continuous).bddAbove ⟨x,hx,rfl⟩

theorem support_le_of_subset {B K : Set ℂ} (hc : IsCompact K) (hb : IsCompact B)
    (hn : B.Nonempty) (sub : B ⊆ K) (u : ℂ) : support B u ≤ support K u := by
  obtain ⟨x,hx,he⟩ := support_attained hb hn u
  rw [he]; exact coord_le_support hc (sub hx) _

theorem support_cont {K : Set ℂ} (hc : IsCompact K) : Continuous (support K) := by
  apply hc.continuous_sSup (f := fun u x => coord u x)
  change Continuous fun z : ℂ × ℂ => z.1.re*z.2.re+z.1.im*z.2.im
  fun_prop

theorem direction_cont : Continuous direction := by
    have hdir : direction = fun θ : ℝ => (↑(cos θ) : ℂ) + ↑(sin θ) * Complex.I := by
      funext θ
      apply Complex.ext <;> simp only [direction,Complex.add_re,Complex.add_im,Complex.mul_re,
        Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring
    rw [hdir]
    fun_prop

theorem width_cont {K : Set ℂ} (hc : IsCompact K) :
    Continuous fun θ => width K (direction θ) :=
  ((support_cont hc).comp direction_cont).add ((support_cont hc).comp direction_cont.neg)

theorem integral_projection (z : ℂ) :
    (∫ θ in (0 : ℝ)..π, |coord (direction θ) z|) = 2*‖z‖ := by
  have hformula (θ) : |coord (direction θ) z| = ‖z‖ * |cos (θ-z.arg)| := by
    rw [← abs_of_nonneg (norm_nonneg z), ← abs_mul]
    congr 1
    simp only [coord_apply,direction,cos_sub]
    rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
    ring
  simp_rw [hformula]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right
    (f := fun x => |cos x|)]
  have hper : Function.Periodic (fun x => |cos x|) π := fun x => by simp [cos_add_pi]
  have he := hper.intervalIntegral_add_eq (-z.arg) (-(π/2))
  have ht : -(π/2)+π = π/2 := by ring
  rw [ht] at he
  rw [zero_sub,show π-z.arg = -z.arg+π by ring, he]
  have hnon : (∫ x in -(π/2)..π/2, |cos x|) = ∫ x in -(π/2)..π/2, cos x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [pi_pos])]
    exact fun x hx => abs_of_nonneg (cos_nonneg_of_mem_Icc hx)
  rw [hnon,integral_cos]
  simp; ring

theorem twice_dist_le_perimeter {K : Set ℂ} (hc : IsCompact K) {x y : ℂ}
    (hx : x ∈ K) (hy : y ∈ K) : 2*dist x y ≤ perimeter K := by
  rw [dist_eq_norm,← integral_projection]
  apply intervalIntegral.integral_mono_on pi_pos.le _ ((width_cont hc).intervalIntegrable ..)
  · intro θ _
    let u := direction θ
    change |coord u (x-y)| ≤ support K u + support K (-u)
    have hneg (w : ℂ) : coord (-u) w = -coord u w := by simp; ring
    have h₁ := coord_le_support hc hx u
    have h₂ := coord_le_support hc hy u
    have h₃ := coord_le_support hc hx (-u)
    have h₄ := coord_le_support hc hy (-u)
    rw [hneg] at h₃ h₄
    rw [map_sub, abs_le]
    constructor <;> linarith
  · change IntervalIntegrable (fun θ : ℝ => |cos θ*(x-y).re + sin θ*(x-y).im|) _ _ _
    exact (by fun_prop : Continuous _).intervalIntegrable ..

theorem twice_diam_le_perimeter {K : Set ℂ} (hc : IsCompact K) (hn : K.Nonempty) :
    2*diam K ≤ perimeter K := by
  obtain ⟨x,hx⟩ := hn
  have hL := twice_dist_le_perimeter hc hx hx
  rw [dist_self,mul_zero] at hL
  have hd : diam K ≤ perimeter K/2 := diam_le_of_forall_dist_le (by linarith)
    (fun _ h₁ _ h₂ => by linarith [twice_dist_le_perimeter hc h₁ h₂])
  linarith

end OuterPolygon
