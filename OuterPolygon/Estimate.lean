import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OuterPolygon

noncomputable def F (t : ℝ) := t / 2 + Real.sqrt (t ^ 2 / 4 + 4 / (t + 2) ^ 2)
noncomputable def coefficient : ℝ := 5 / (20 + Real.sqrt 401)

theorem eliminate_angle {e d ℓ q : ℝ} (he : 0 ≤ e) (hℓ : 0 ≤ ℓ)
    (h₁ : e * q ≤ d) (h₂ : e ≤ ℓ * q + 2 * d) : e ^ 2 ≤ (ℓ + 2 * e) * d := by
  nlinarith [mul_le_mul_of_nonneg_left h₁ hℓ, mul_le_mul_of_nonneg_left h₂ he]

private theorem radicand_mono {a t : ℝ} (ha : 8 ≤ a) (ht : a ≤ t) :
    a ^ 2 / 4 + 4 / (a + 2) ^ 2 ≤ t ^ 2 / 4 + 4 / (t + 2) ^ 2 := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le ha
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le ht
  have ha' : 0 < 8 + x + 2 := by positivity
  have ht' : 0 < 8 + x + y + 2 := by positivity
  apply sub_nonneg.mp
  field_simp [ha'.ne', ht'.ne']
  ring_nf
  positivity

theorem F_mono {a t : ℝ} (ha : 8 ≤ a) (ht : a ≤ t) : F a ≤ F t := by
  unfold F
  exact add_le_add (by linarith) (Real.sqrt_le_sqrt (radicand_mono ha ht))

theorem F_strict {a t : ℝ} (ha : 8 ≤ a) (ht : a < t) : F a < F t := by
  unfold F
  exact add_lt_add_of_lt_of_le (by linarith) (Real.sqrt_le_sqrt (radicand_mono ha ht.le))

theorem F_gt {a : ℝ} (ha : 8 ≤ a) : a < F a := by
  have hapos : 0 < a := by linarith
  have hp : 0 < 4 / (a + 2) ^ 2 := by positivity
  have hs : a / 2 < Real.sqrt (a ^ 2 / 4 + 4 / (a + 2) ^ 2) := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith only [hp]
  unfold F
  linarith

/-- Scale-invariant numerical conclusion from the contact, competitor and deficit bounds. -/
theorem estimate {L e ℓ d a : ℝ} (he : 0 < e) (ha : 8 ≤ a)
    (hchord : a * e ≤ ℓ) (hcomp : e ^ 2 ≤ (ℓ + 2 * e) * d)
    (hdef : ℓ / 2 + Real.sqrt (ℓ ^ 2 / 4 + 4 * d ^ 2) ≤ L) : e * F a ≤ L := by
  let t := ℓ / e
  have ht : a ≤ t := (le_div_iff₀ he).2 hchord
  have htpos : 0 < t + 2 := by linarith
  have hℓ : ℓ = e * t := by dsimp [t]; field_simp
  have hsmall : e / (t + 2) ≤ d := by
    apply (div_le_iff₀ htpos).2
    apply le_of_mul_le_mul_left (a := e) _ he
    rw [hℓ] at hcomp
    nlinarith only [hcomp]
  have hsq := mul_self_le_mul_self (div_nonneg he.le htpos.le) hsmall
  have hr : e ^ 2 * (t ^ 2 / 4 + 4 / (t + 2) ^ 2) ≤ ℓ ^ 2 / 4 + 4 * d ^ 2 := by
    rw [hℓ]
    calc
      _ = (e * t) ^ 2 / 4 + 4 * ((e / (t+2)) * (e / (t+2))) := by
        field_simp [htpos.ne']
        ring
      _ ≤ _ := by linarith
  have hs := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_mul (sq_nonneg e), Real.sqrt_sq he.le] at hs
  calc
    e * F a ≤ e * F t := mul_le_mul_of_nonneg_left (F_mono ha ht) he.le
    _ ≤ L := by unfold F; nlinarith only [hs, hdef, hℓ]

theorem F_eight : F 8 = (20 + Real.sqrt 401) / 5 := by
  unfold F
  have hr : (8:ℝ)^2 / 4 + 4 / (8+2)^2 = 401/25 := by norm_num
  rw [hr, Real.sqrt_div (by norm_num)]
  norm_num
  ring

theorem coefficient_pos : 0 < coefficient := by unfold coefficient; positivity

theorem coefficient_lt_eighth : coefficient < 1/8 := by
  unfold coefficient
  have hs : (20:ℝ) < Real.sqrt 401 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  apply (div_lt_iff₀ (by positivity : 0 < 20 + Real.sqrt 401)).2
  linarith

theorem quadrilateral_estimate {L e ℓ d : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e)
    (hchord : 8 * e ≤ ℓ) (hcomp : e ^ 2 ≤ (ℓ + 2 * e) * d)
    (hdef : ℓ / 2 + Real.sqrt (ℓ ^ 2 / 4 + 4 * d ^ 2) ≤ L) :
    e ≤ coefficient * L := by
  rcases he.eq_or_lt with hz | hpos
  · rw [← hz]; exact mul_nonneg coefficient_pos.le hL
  have h := estimate hpos (le_refl 8) hchord hcomp hdef
  rw [F_eight] at h
  unfold coefficient
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 20 + Real.sqrt 401)]
  linarith

end OuterPolygon
