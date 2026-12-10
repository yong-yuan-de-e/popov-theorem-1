import OuterPolygon.Rotating

open Set Metric Real MeasureTheory
open scoped Interval BigOperators
noncomputable section
namespace OuterPolygon

theorem perimeter_support_integral {K : Set ℂ} (hc : IsCompact K) (start : ℝ) :
    perimeter K = ∫ θ in start..start+2*π, support K (direction θ) := by
  let f := fun θ => support K (direction θ)
  have cont : Continuous f := (support_cont hc).comp direction_cont
  have hneg (θ) : -direction θ=direction (θ+π) := by
    apply Complex.ext <;> simp [direction,cos_add_pi,sin_add_pi]
  have hper : Function.Periodic f (2*π) := by
    intro θ
    have he : direction (θ+2*π)=direction θ := by apply Complex.ext <;> simp [direction]
    exact congrArg (support K) he
  have hd (θ) : width K (direction θ)=f θ+f (θ+π) := by rw [width,hneg]
  unfold perimeter
  simp_rw [hd]
  have shift : Continuous (fun x : ℝ => f (x+π)) := cont.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (cont.intervalIntegrable ..)
    (shift.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right (f := f),zero_add,
    intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable ..) (cont.intervalIntegrable ..)]
  simpa only [two_mul,zero_add] using hper.intervalIntegral_add_eq 0 start

private theorem integral_coord (z : ℂ) (a b : ℝ) :
    (∫ θ in a..b, coord (direction θ) z) =
    coord (turn (direction a)) z - coord (turn (direction b)) z := by
  change (∫ θ in a..b, cos θ*z.re+sin θ*z.im)=_
  rw [intervalIntegral.integral_add ((continuous_cos.mul continuous_const).intervalIntegrable ..)
    ((continuous_sin.mul continuous_const).intervalIntegrable ..),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,integral_cos,integral_sin]
  simp [direction,turn]; ring

namespace RotatingCycle
variable {n : ℕ} [NeZero n] (C : RotatingCycle n)

theorem perimeter_eq (hn : 3≤n) (hc : IsCompact C.region) :
    perimeter C.region = ∑ i : Fin n, C.length i := by
  let f := fun θ => support C.region (direction θ)
  have cont : Continuous f := (support_cont hc).comp direction_cont
  let v := fun (i : ℕ) => C.point (↑i)
  let Z (i : ℕ) := coord (turn (direction (C.angle i))) (v i)
  have piece (k : ℕ) (hk : k<n) : (∫ θ in C.angle k..C.angle (k+1), f θ) =
      C.length (↑k) - (Z (k+1)-Z k) := by
    have hEq : (∫ θ in C.angle k..C.angle (k+1), f θ) =
        (∫ θ in C.angle k..C.angle (k+1), coord (direction θ) (v (k+1))) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (C.ordered (Nat.lt_succ_self k)).le]
      intro θ hθ
      obtain ⟨y,hy,he⟩ := support_attained hc ⟨_,C.contains 0⟩ (direction θ)
      exact le_antisymm (he.trans_le (C.arc_support hn hk hθ hy))
        (coord_le_support hc (C.contains _) _)
    rw [hEq, integral_coord]
    have edge := congrArg (coord (turn (direction (C.angle k)))) (C.edge k)
    rw [map_sub,map_smul,dot_self,norm_turn,direction_unit] at edge
    dsimp only [Z,v]
    change _ - _ = C.length (↑k)*(1:ℝ)^2 at edge
    linarith only [edge]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := C.angle)
    (fun k _ => (cont.intervalIntegrable (μ := volume) (C.angle k) (C.angle (k+1))))
  rw [perimeter_support_integral hc (C.angle 0), ← C.period 0,zero_add]
  change (∫ θ in (C.angle 0)..(C.angle n), f θ) = _
  rw [← hsum, Finset.sum_congr rfl (fun k hk => piece k (Finset.mem_range.mp hk)),
    Finset.sum_sub_distrib,Finset.sum_range_sub]
  have he : direction (C.angle n)=direction (C.angle 0) := by
    have H := C.period 0
    simp only [zero_add] at H
    rw [H]; apply Complex.ext <;> simp [direction]
  have hz : Z n=Z 0 := by simp [Z,v,he]
  rw [hz,sub_self,sub_zero,← Fin.sum_univ_eq_sum_range (fun i => C.length (↑i)) n]
  simp

end RotatingCycle
end OuterPolygon
