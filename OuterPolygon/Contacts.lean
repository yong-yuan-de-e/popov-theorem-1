import OuterPolygon.Comparison
import OuterPolygon.Perimeter
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Deriv

open Real Set Metric MeasureTheory
open scoped BigOperators Interval
noncomputable section
namespace OuterPolygon

/-- The two contacted sides through a vertex in the frame of its inward bisector.
The half exterior angle is θ, so the coordinates of the rays are (sin θ, ±cos θ). -/
structure Corner (left right t : ℂ) (θ : ℝ) where
  axis : ℂ
  unit : ‖axis‖ = 1
  r : ℝ
  s : ℝ
  r_pos : 0 < r
  s_pos : 0 < s
  left_eq : left = t + r • (sin θ • axis + cos θ • turn axis)
  right_eq : right = t + s • (sin θ • axis - cos θ • turn axis)

theorem contact_chord {K : Set ℂ} (hv : Convex ℝ K) {x y t : ℂ} {e θ : ℝ}
    (hx : x ∈ K) (hy : y ∈ K) (he : e ≤ infDist t K)
    (hθ : θ ∈ Ioo 0 (π/2)) (C : Corner x y t θ) :
    2*e*cot θ ≤ dist x y := by
  obtain ⟨u,hu,r,s,hr,hs,hx',hy'⟩ := C
  have hsum : 0 < r+s := by positivity
  have sn := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,pi_pos])
  have cs := cos_pos_of_mem_Ioo (show θ ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [hθ.1,pi_pos],hθ.2⟩)
  let h := 2*r*s/(r+s)*sin θ
  have hbis : t + h • u ∈ K := by
    have hz := hv hx hy (div_nonneg hs.le hsum.le) (div_nonneg hr.le hsum.le)
      (show s/(r+s)+r/(r+s)=1 by field_simp; ring)
    convert hz using 1
    rw [hx',hy']
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,h] <;> field_simp <;> ring
  have heh := he.trans (infDist_le_dist_of_mem hbis)
  have hh : 0 ≤ h := by dsimp only [h]; positivity
  rw [dist_comm, dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg hh,hu,mul_one] at heh
  have hmean : h ≤ (r+s)/2*sin θ := by
    apply mul_le_mul_of_nonneg_right _ sn.le
    apply (div_le_iff₀ hsum).2
    nlinarith [sq_nonneg (r-s)]
  have hproj := (le_abs_self _).trans (coord_bound ((norm_turn u).trans hu) (x-y))
  rw [map_sub,hx',hy'] at hproj
  have hort : coord (turn u) u = 0 := (dot_comm ..).trans (dot_turn u)
  simp only [map_add,map_sub,map_smul,smul_eq_mul,hort,dot_self,norm_turn,hu] at hproj
  rw [← hx',← hy'] at hproj
  rw [cot_eq_cos_div_sin,← mul_div_assoc,div_le_iff₀ sn, dist_eq_norm]
  nlinarith only [mul_le_mul_of_nonneg_right (heh.trans hmean) cs.le,
    mul_le_mul_of_nonneg_right hproj sn.le]

theorem convex_cot : ConvexOn ℝ (Ioo 0 (π/2)) cot := by
  have derivAt (x : ℝ) (hx : x ∈ Ioo 0 (π/2)) :
      HasDerivAt cot (-1/(sin x)^2) x := by
    have hs := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])
    have H := (hasDerivAt_cos x).div (hasDerivAt_sin x) hs.ne'
    convert H using 1
    · funext t; exact cot_eq_cos_div_sin t
    · congr 1; nlinarith [sin_sq_add_cos_sq x]
  apply MonotoneOn.convexOn_of_deriv (convex_Ioo ..)
  · exact fun x hx => (derivAt x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (derivAt x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy h
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    rw [(derivAt x hx').deriv,(derivAt y hy').deriv]
    have hs := strictMonoOn_sin.monotoneOn
      (show x ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [hx'.1,pi_pos],hx'.2.le⟩)
      (show y ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [hy'.1,pi_pos],hy'.2.le⟩) h
    have hpos := sin_pos_of_pos_of_lt_pi hx'.1 (by linarith [hx'.2,pi_pos])
    have hpos' := hpos.trans_le hs
    apply (div_le_div_iff₀ (sq_pos_of_pos hpos) (sq_pos_of_pos hpos')).2
    nlinarith [sq_le_sq₀ hpos.le hpos'.le |>.mpr hs]

theorem sum_cot {n : ℕ} (hn : 0<n) (θ : Fin n → ℝ)
    (hθ : ∀ i, θ i ∈ Ioo 0 (π/2)) (ht : ∑ i, θ i = π) :
    n*cot (π/n) ≤ ∑ i, cot (θ i) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := convex_cot.map_sum_le (t := Finset.univ) (w := fun _ : Fin n => (n:ℝ)⁻¹)
    (fun _ _ => (inv_pos.mpr hp).le) (by simp [hp.ne']) (fun i _ => hθ i)
  simp only [smul_eq_mul,← Finset.mul_sum,ht] at h
  rw [← div_eq_inv_mul] at h
  calc
    _ ≤ (n:ℝ) * ((n:ℝ)⁻¹ * ∑ i, cot (θ i)) := mul_le_mul_of_nonneg_left h hp.le
    _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

private theorem tour_line {A B C D m M z : ℝ}
    (ha : m≤A ∧ A≤M) (hb : m≤B ∧ B≤M) (hc : m≤C ∧ C≤M) (hd : m≤D ∧ D≤M)
    (h₁ : (A≤z ∧ z≤C) ∨ (C≤z ∧ z≤A)) (h₂ : (B≤z ∧ z≤D) ∨ (D≤z ∧ z≤B)) :
    |A-B|+|B-C|+|C-D|+|D-A| ≤ 2*(M-m) := by
  obtain ⟨_,_⟩ := ha; obtain ⟨_,_⟩ := hb; obtain ⟨_,_⟩ := hc; obtain ⟨_,_⟩ := hd
  rcases h₁ with ⟨_,_⟩ | ⟨_,_⟩ <;> rcases h₂ with ⟨_,_⟩ | ⟨_,_⟩ <;>
    simp only [abs_eq_max_neg,max_def] <;> split_ifs <;> linarith

private theorem proj_between {x y z : ℂ} (h : z ∈ segment ℝ x y) (u : ℂ) :
    (coord u x ≤ coord u z ∧ coord u z ≤ coord u y) ∨
    (coord u y ≤ coord u z ∧ coord u z ≤ coord u x) := by
  obtain ⟨a,b,ha,hb,hs,rfl⟩ := h
  simp only [map_add,map_smul,smul_eq_mul]
  rcases le_total (coord u x) (coord u y) with h | h
  · left
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_left h hb,
      congrArg (fun w => w*coord u x) hs,congrArg (fun w => w*coord u y) hs]
  · right
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_left h hb,
      congrArg (fun w => w*coord u x) hs,congrArg (fun w => w*coord u y) hs]

/-- A quadrilateral tour with intersecting diagonals has length bounded by the
Cauchy perimeter of any containing convex body. Collinear contacts are allowed. -/
theorem tour_le_perimeter {B : Set ℂ} (hc : IsCompact B) (b : Fin 4 → ℂ) (hb : ∀ i, b i ∈ B)
    (hdiag : ∃ z ∈ segment ℝ (b 0) (b 2), z ∈ segment ℝ (b 1) (b 3)) :
    ∑ i, dist (b i) (b (i+1)) ≤ perimeter B := by
  obtain ⟨z,h₁,h₂⟩ := hdiag
  let g := fun (i : Fin 4) θ => |coord (direction θ) (b i-b (i+1))|
  have hpoint (θ) : ∑ i, g i θ ≤ 2*width B (direction θ) := by
    let u := direction θ
    have h (i) : -support B (-u) ≤ coord u (b i) ∧ coord u (b i) ≤ support B u := by
      have hh := coord_le_support hc (hb i) (-u)
      have he : coord (-u) (b i) = -coord u (b i) := by simp; ring
      rw [he] at hh
      exact ⟨by linarith,coord_le_support hc (hb i) _⟩
    have hh := tour_line (h 0) (h 1) (h 2) (h 3) (proj_between h₁ u) (proj_between h₂ u)
    simp only [Fin.sum_univ_four,g,map_sub]
    change _ ≤ 2*(support B u+support B (-u))
    simpa only [sub_neg_eq_add] using hh
  have hcont (i) : Continuous (g i) := by
    change Continuous fun θ : ℝ => |cos θ*(b i-b (i+1)).re+sin θ*(b i-b (i+1)).im|
    fun_prop
  have H := intervalIntegral.integral_mono_on (μ := volume) pi_pos.le
    ((continuous_finset_sum _ fun i _ => hcont i).intervalIntegrable ..)
    ((continuous_const.mul (width_cont hc)).intervalIntegrable ..) (fun θ _ => hpoint θ)
  rw [intervalIntegral.integral_finset_sum (fun i _ => (hcont i).intervalIntegrable ..),
    intervalIntegral.integral_const_mul] at H
  change ∑ i, (∫ θ in (0:ℝ)..π, |coord (direction θ) (b i-b (i+1))|) ≤ 2 * perimeter B at H
  simp only [integral_projection,← Finset.mul_sum] at H
  simpa only [dist_eq_norm] using (le_of_mul_le_mul_left H (by norm_num : (0:ℝ)<2))

end OuterPolygon
