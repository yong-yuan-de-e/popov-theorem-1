import OuterPolygon.Contacts
import OuterPolygon.Deficit
import OuterPolygon.Estimate

open Set Metric Real
open scoped BigOperators
noncomputable section
namespace OuterPolygon

/-- Geometric data at four balanced outer vertices. No perimeter or error
estimate is a field. The inner polygon B contains the four side contacts. -/
structure FourContacts (K : Set ℂ) (e : ℝ) where
  B : Set ℂ
  polygon : Polygon 4 B
  nested : B ⊆ K
  b : Fin 4 → ℂ
  contact_mem : ∀ i, b i ∈ B
  diagonals : ∃ z ∈ segment ℝ (b 0) (b 2), z ∈ segment ℝ (b 1) (b 3)
  t : Fin 4 → ℂ
  vertex_error : ∀ i, e ≤ infDist (t i) K
  halfTurn : Fin 4 → ℝ
  halfTurn_mem : ∀ i, halfTurn i ∈ Ioo 0 (π/2)
  total_halfTurn : ∑ i, halfTurn i = π
  corner : ∀ i, Corner (b i) (b (i+1)) (t i) (halfTurn i)

theorem polygon_compact_convex {n : ℕ} {P : Set ℂ} (hp : Polygon n P) :
    IsCompact P ∧ Convex ℝ P := by
  obtain ⟨hb,a,c,_,rfl⟩ := hp
  exact ⟨isCompact_of_isClosed_isBounded (cell_closed a c) hb,cell_convex a c⟩

theorem contact_perimeter {K : Set ℂ} {e : ℝ} (hv : Convex ℝ K) (he : 0 ≤ e)
    (C : FourContacts K e) : 8*e ≤ perimeter C.B := by
  have hc := (polygon_compact_convex C.polygon).1
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    contact_chord hv (C.nested (C.contact_mem i)) (C.nested (C.contact_mem (i+1)))
      (C.vertex_error i) (C.halfTurn_mem i) (C.corner i))
  rw [← Finset.mul_sum] at hsum
  have h := sum_cot (by decide : 0 < 4) C.halfTurn C.halfTurn_mem C.total_halfTurn
  norm_num only [Nat.cast_ofNat] at h
  have hcot : cot (π/4) = 1 := by
    rw [cot_eq_cos_div_sin,cos_pi_div_four,sin_pi_div_four,div_self (by positivity)]
  rw [hcot,mul_one] at h
  have ht := tour_le_perimeter hc C.b C.contact_mem C.diagonals
  nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ)≤2) he),hsum,ht]

theorem general_estimate_from_contact_perimeter {K B : Set ℂ} {n : ℕ} (hn : 4≤n)
    (hc : IsCompact K) (hv : Convex ℝ K) (hp : Polygon n B) (hb : B.Nonempty)
    (sub : B ⊆ K) {e a : ℝ} (he : 0<e) (ha : 8≤a) (ho : LowerBound n K e)
    (hcontact : a*e ≤ perimeter B) : e * F a ≤ perimeter K := by
  obtain ⟨hbc,hbv⟩ := polygon_compact_convex hp
  apply estimate he ha hcontact _ (perimeter_deficit hc hbc hbv hb sub)
  exact (comparison hn hc hv hb sub hp he.le ho).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right (twice_diam_le_perimeter hbc hb) _)
      hausdorffDist_nonneg)

def popovDenom (n : ℕ) : ℝ := 2*n*cot (π/n)

theorem popovDenom_ge_eight {n : ℕ} (hn : 4≤n) : 8 ≤ popovDenom n := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hx : 0 < π / n := div_pos pi_pos hp
  have hy : π/n ≤ π/4 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hn'
  have hsin := strictMonoOn_sin.monotoneOn
    (show π/n ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
    (show π/4 ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith [pi_pos]⟩) hy
  have hcos := strictAntiOn_cos.antitoneOn (show π/n ∈ Icc 0 π from ⟨hx.le,by linarith [pi_pos]⟩)
    (show π/4 ∈ Icc 0 π from ⟨by linarith [pi_pos],by linarith [pi_pos]⟩) hy
  have hcot : 1 ≤ cot (π/n) := by
    rw [cot_eq_cos_div_sin,le_div_iff₀ (sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])),one_mul]
    rw [cos_pi_div_four] at hcos
    rw [sin_pi_div_four] at hsin
    exact hsin.trans hcos
  unfold popovDenom
  nlinarith [mul_le_mul_of_nonneg_left hcot hp.le]

/-- The general n estimate, with the order of the contacts expressed by the
length of the boundary tour. At n=4, tour_le_perimeter proves that input from
the intersection of the two diagonals. -/
theorem polygon_estimate_of_contacts {n : ℕ} [NeZero n] (hn : 4≤n) {K B : Set ℂ}
    (hc : IsCompact K) (hv : Convex ℝ K) (hp : Polygon n B) (sub : B ⊆ K)
    (b t : Fin n → ℂ) (hb : ∀ i, b i ∈ B) (θ : Fin n → ℝ)
    (ht : ∀ i, θ i ∈ Ioo 0 (π/2)) (hsum : ∑ i, θ i = π)
    (corners : ∀ i, Corner (b i) (b (i+1)) (t i) (θ i))
    (htour : ∑ i, dist (b i) (b (i+1)) ≤ perimeter B)
    {e : ℝ} (he : 0<e) (ho : LowerBound n K e) (herr : ∀ i, e ≤ infDist (t i) K) :
    e ≤ perimeter K/F (popovDenom n) ∧ popovDenom n < F (popovDenom n) := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    contact_chord hv (sub (hb i)) (sub (hb (i+1))) (herr i) (ht i) (corners i))
  rw [← Finset.mul_sum] at h₁
  have h₂ := sum_cot (by omega : 0 < n) θ ht hsum
  have h₃ : popovDenom n*e ≤ perimeter B := by
    unfold popovDenom
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num : (0:ℝ)≤2) he.le),h₁,htour]
  have h₄ := popovDenom_ge_eight hn
  have h₅ := F_gt h₄
  exact ⟨(le_div_iff₀ (by linarith : 0 < F (popovDenom n))).2
    (general_estimate_from_contact_perimeter hn hc hv hp ⟨_,hb 0⟩ sub he h₄ ho h₃),h₅⟩

theorem four_estimate {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K) {e : ℝ}
    (he : 0<e) (ho : LowerBound 4 K e) (C : FourContacts K e) :
    e ≤ coefficient * perimeter K := by
  have h := general_estimate_from_contact_perimeter (n := 4) (by decide) hc hv C.polygon
    ⟨_,C.contact_mem 0⟩ C.nested he (a := 8) (le_refl 8) ho (contact_perimeter hv he.le C)
  rw [F_eight] at h
  unfold coefficient
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 20 + sqrt 401)]
  linarith

/-- Existence input for a fixed body. It packages attainment and the contact
geometry of the cited balanced polygon. This project does not declare it as an axiom. -/
def BalancedExistence (K : Set ℂ) : Prop :=
  ∃ P : Set ℂ, Polygon 4 P ∧ K ⊆ P ∧ LowerBound 4 K (hausdorffDist K P) ∧
    (0 < hausdorffDist K P → Nonempty (FourContacts K (hausdorffDist K P)))

theorem quadrilateral_of_balanced_existence {K : Set ℂ} (hc : IsCompact K)
    (hv : Convex ℝ K) (hi : (interior K).Nonempty) (hbal : BalancedExistence K) :
    ∃ Q : Set ℂ, Polygon 4 Q ∧ K ⊆ Q ∧ hausdorffDist K Q ≤ coefficient * perimeter K := by
  obtain ⟨P,hP,sub,ho,hcontacts⟩ := hbal
  refine ⟨P,hP,sub,?_⟩
  rcases (hausdorffDist_nonneg (s := K) (t := P)).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg coefficient_pos.le ((mul_nonneg (by norm_num) diam_nonneg).trans
      (twice_diam_le_perimeter hc (hi.mono interior_subset)))
  · obtain ⟨C⟩ := hcontacts h
    exact four_estimate hc hv h ho C

end OuterPolygon
