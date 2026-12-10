import OuterPolygon.Cyclic
import OuterPolygon.MeshHull

open Set Metric Real
noncomputable section
namespace OuterPolygon

theorem perimeter_pos {K : Set ℂ} (hc : IsCompact K) (hi : (interior K).Nonempty) :
    0 < perimeter K := by
  obtain ⟨o,ho⟩ := hi
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
  let y : ℂ := o + (ρ/2:ℝ)
  have hd : dist y o = ρ/2 := by
    rw [dist_eq_norm,show y-o = (↑(ρ/2):ℂ) by dsimp [y]; abel,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have hy : y ∈ K := hball (show dist y o<ρ by linarith)
  have h := twice_dist_le_perimeter hc hy (interior_subset ho)
  linarith

/-- The README theorem, without optimality, balance, contact or perimeter
inequalities among its hypotheses. The four halfplanes may include repetitions. -/
theorem quadrilateral {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) :
    ∃ Q : Set ℂ, Polygon 4 Q ∧ K ⊆ Q ∧ hausdorffDist K Q ≤ coefficient * perimeter K := by
  classical
  let r := coefficient * perimeter K
  have hr : 0<r := mul_pos coefficient_pos (perimeter_pos hc hi)
  have identity : r*F 8=perimeter K := by
    rw [F_eight]; dsimp only [r,coefficient]
    field_simp [show (20:ℝ)+sqrt 401 ≠ 0 by positivity]
  rcases partition_dichotomy hc hv hi hr with ⟨p,hgood⟩ | ⟨p,hbad⟩
  · exact enclosure_of_good hc hv (hi.mono interior_subset) hr.le p hgood
  by_contra hnone
  have lower : LowerBound 4 K r := fun Q hp hs => le_of_lt (lt_of_not_ge
    (fun h => hnone ⟨Q,hp,hs,h⟩))
  have hng : ¬Good K r p := fun h => hnone (enclosure_of_good hc hv (hi.mono interior_subset) hr.le p h)
  obtain ⟨B,hp,hs,hb,hlen⟩ := large_contact_hull hc hv (hi.mono interior_subset) hr p hbad hng
  let a := perimeter B/r
  have ha : 8<a := (lt_div_iff₀ hr).2 hlen
  have hfit : a*r=perimeter B := div_mul_cancel₀ _ hr.ne'
  have hbound := general_estimate_from_contact_perimeter (by decide : 4≤4) hc hv hp hb hs hr ha.le lower hfit.le
  have hstrict := mul_lt_mul_of_pos_left (F_strict (le_refl 8) ha) hr
  linarith

theorem explicit_quadrilateral :
    ∃ c : ℝ, 0<c ∧ c<1/8 ∧ ∀ K : Set ℂ, IsCompact K → Convex ℝ K →
      (interior K).Nonempty → ∃ Q : Set ℂ, Polygon 4 Q ∧ K ⊆ Q ∧
        hausdorffDist K Q ≤ c*perimeter K :=
  ⟨coefficient,coefficient_pos,coefficient_lt_eighth,fun _ => quadrilateral⟩

/-- Uniform improvement for every side count in the manuscript. -/
theorem circumscribed_polygon {n : ℕ} (hn : 4 ≤ n) {K : Set ℂ}
    (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty) :
    ∃ Q : Set ℂ, Polygon n Q ∧ K ⊆ Q ∧
      hausdorffDist K Q ≤ perimeter K / F (popovDenom n) := by
  classical
  let r := perimeter K / F (popovDenom n)
  have h₈ := popovDenom_ge_eight hn
  have hf : 0 < F (popovDenom n) := by linarith [F_gt h₈]
  have hr : 0 < r := div_pos (perimeter_pos hc hi) hf
  have identity : r * F (popovDenom n) = perimeter K := div_mul_cancel₀ _ hf.ne'
  rcases mesh_dichotomy hn hc hv hi hr with ⟨p,hgood⟩ | ⟨p,hbad⟩
  · exact mesh_enclosure (by omega) hc hv (hi.mono interior_subset) hr.le p hgood
  by_contra hnone
  have lower : LowerBound n K r := fun Q hp hs => le_of_lt (lt_of_not_ge
    (fun h => hnone ⟨Q,hp,hs,h⟩))
  have ng : ¬p.good K r := fun h => hnone
    (mesh_enclosure (by omega) hc hv (hi.mono interior_subset) hr.le p h)
  obtain ⟨B,hp,hs,hb,hlen⟩ := mesh_contact_hull hn hc hv (hi.mono interior_subset) hr p hbad ng
  let t := perimeter B/r
  have ht : popovDenom n < t := (lt_div_iff₀ hr).2 hlen
  have hfit : t*r=perimeter B := div_mul_cancel₀ _ hr.ne'
  have hbound := general_estimate_from_contact_perimeter hn hc hv hp hb hs hr
    (h₈.trans ht.le) lower hfit.le
  linarith only [hbound,identity,mul_lt_mul_of_pos_left (F_strict h₈ ht) hr]

theorem strict_coefficient {n : ℕ} (hn : 4 ≤ n) :
    1 / F (popovDenom n) < tan (π/n) / (2*n) := by
  have h₈ := popovDenom_ge_eight hn
  have ha : 0 < popovDenom n := by linarith
  have h := one_div_lt_one_div_of_lt ha (F_gt h₈)
  convert h using 1
  unfold popovDenom
  rw [cot_eq_cos_div_sin,tan_eq_sin_div_cos]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul]

end OuterPolygon
