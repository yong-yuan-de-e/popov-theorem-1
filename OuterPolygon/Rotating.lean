import OuterPolygon.Mesh

open Set Metric Real MeasureTheory
open scoped BigOperators Interval
noncomputable section
namespace OuterPolygon

/-- A closed positive-length edge cycle whose outward edge normals make one
strictly increasing turn. The lift avoids a cut at angle zero. -/
structure RotatingCycle (n : ℕ) [NeZero n] where
  point : Fin n → ℂ
  angle : ℕ → ℝ
  length : Fin n → ℝ
  positive : ∀ i, 0<length i
  ordered : StrictMono angle
  period : ∀ i, angle (i+n)=angle i+2*π
  edge : ∀ k : ℕ, point (↑(k+1))-point (↑k)=length (↑k) • turn (direction (angle k))

private theorem chain_le (f : ℕ → ℝ) {a b : ℕ} (hab : a≤b)
    (step : ∀ k, a≤k → k<b → f k≤f (k+1)) : f a≤f b := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b h ih => exact (ih (fun k hk hk' => step k hk (by omega))).trans (step b h (by omega))

namespace RotatingCycle
variable {n : ℕ} [NeZero n] (C : RotatingCycle n)

def h (i j : ℕ) := coord (direction (C.angle i)) (C.point (↑j))

theorem diff (i k : ℕ) : C.h i (k+1)-C.h i k =
    C.length (↑k)*sin (C.angle i-C.angle k) := by
  dsimp only [h]; rw [← map_sub,C.edge,map_smul,dot_dir_turn]; rfl

theorem projection_period (i j : ℕ) : C.h i (j+n)=C.h i j := by simp [h]

private theorem descending {i j : ℕ} (hi : i≤j) (hj : C.angle j≤C.angle i+π) :
    C.h i j ≤ C.h i i := by
  have H : -C.h i i ≤ -C.h i j := by
    apply chain_le (fun k => -C.h i k) hi
    intro k hk hk'
    have s := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (C.ordered.monotone hk))
      (by linarith [C.ordered hk'] : C.angle k-C.angle i≤π)
    have hD := C.diff i k
    rw [show C.angle i-C.angle k = -(C.angle k-C.angle i) by ring,sin_neg] at hD
    nlinarith only [hD,mul_nonneg (C.positive (↑k)).le s]
  linarith

private theorem ascending_step {i k : ℕ} (h₁ : C.angle i+π≤C.angle k)
    (h₂ : k ≤ i+n) : C.h i k ≤ C.h i (k+1) := by
  have hu := C.ordered.monotone h₂
  rw [C.period] at hu
  have hs := sin_nonneg_of_nonneg_of_le_pi
    (by linarith : 0≤C.angle i+2*π-C.angle k) (by linarith : C.angle i+2*π-C.angle k≤π)
  rw [show C.angle i+2*π-C.angle k=(C.angle i-C.angle k)+2*π by ring,sin_add_two_pi] at hs
  linarith only [C.diff i k,mul_nonneg (C.positive (↑k)).le hs]

theorem support_nodes (i : ℕ) (j : Fin n) :
    coord (direction (C.angle i)) (C.point j) ≤ C.h i i := by
  let k := i+(j-(↑i:Fin n)).val
  have hk : i≤k := Nat.le_add_right ..
  have hk' : k ≤ i+n := by dsimp only [k]; have hh := (j-(↑i:Fin n)).isLt; omega
  have hcast : (↑k:Fin n)=j := by simp [k]
  suffices H : C.h i k ≤ C.h i i by simpa only [h,hcast] using H
  rcases le_total (C.angle k) (C.angle i+π) with hh | hh
  · exact C.descending hk hh
  · rw [← C.projection_period i i]
    exact chain_le _ hk' (fun t ht ht' => C.ascending_step (hh.trans (C.ordered.monotone ht)) ht'.le)

theorem gap_lt (hn : 3≤n) (i : ℕ) : C.angle (i+1)-C.angle i<π := by
  by_contra! h
  have hlow : C.angle i+π<C.angle (i+2) := by linarith [C.ordered (by omega : i+1 < i+2)]
  have hhigh := C.ordered (show i+2 < i+n by omega)
  rw [C.period] at hhigh
  have hs := sin_pos_of_pos_of_lt_pi
    (by linarith : 0<C.angle i+2*π-C.angle (i+2)) (by linarith : C.angle i+2*π-C.angle (i+2)<π)
  rw [show C.angle i+2*π-C.angle (i+2)=(C.angle i-C.angle (i+2))+2*π by ring,sin_add_two_pi] at hs
  have D := C.diff i (i+2)
  have gt : C.h i (i+2)<C.h i ((i+2)+1) := by linarith only [D,mul_pos (C.positive (↑(i+2))) hs]
  have D₀ := C.diff i i
  simp only [sub_self,sin_zero,mul_zero,sub_eq_zero] at D₀
  have D₁ := C.ascending_step (show C.angle i+π≤C.angle (i+1) by linarith) (by omega)
  have H := C.support_nodes i (↑(i+2+1))
  change C.h i (i+2+1) ≤ C.h i i at H
  linarith

def region := cell (fun i : Fin n => direction (C.angle i)) (fun i : Fin n => C.h i i)

theorem contains (j : Fin n) : C.point j ∈ C.region := fun i => C.support_nodes i j

private theorem line_bound (y : ℂ) (hy : y∈C.region) {k : ℕ} (hk : k≤n) :
    coord (direction (C.angle k)) y ≤ C.h k k := by
  rcases hk.lt_or_eq with lt | eq
  · exact hy ⟨_,lt⟩
  · subst k
    have per := C.period 0
    simp only [zero_add] at per
    have e : direction (C.angle n)=direction (C.angle 0) := by
      rw [per]; apply Complex.ext <;> simp [direction]
    simpa only [h,e,Fin.natCast_self] using (show coord (direction (C.angle 0)) y ≤
      coord (direction (C.angle 0)) (C.point 0) from hy 0)

theorem arc_support (hn : 3≤n) {k : ℕ} (hk : k<n) {θ : ℝ}
    (ht : θ ∈ Icc (C.angle k) (C.angle (k+1))) {y : ℂ} (hy : y∈C.region) :
    coord (direction θ) y ≤ coord (direction θ) (C.point (↑(k+1))) := by
  have hgap := C.gap_lt hn k
  have hpos := C.ordered (Nat.lt_succ_self k)
  have s₁ := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2)
    (by linarith [ht.1] : C.angle (k+1)-θ ≤ π)
  have s₂ := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.1)
    (by linarith [ht.2] : θ-C.angle k ≤ π)
  have h₁ := C.line_bound y hy hk.le
  have h₂ := C.line_bound y hy (Nat.succ_le_of_lt hk)
  have hflat := C.diff k k
  simp only [sub_self,sin_zero,mul_zero,sub_eq_zero] at hflat
  apply le_of_mul_le_mul_left (a := sin (C.angle (k+1)-C.angle k)) _
    (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hpos) hgap)
  rw [sine_interpolation _ _ θ y,sine_interpolation (C.angle k) (C.angle (k+1)) θ (C.point _)]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁.trans_eq hflat.symm) s₁) (mul_le_mul_of_nonneg_left h₂ s₂)

theorem region_subset (hn : 3≤n) {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K)
    (hb : ∀ j, C.point j ∈ K) : C.region ⊆ K := by
  intro y hy
  by_contra hnot
  obtain ⟨x,hx,hnear⟩ := hc.exists_infDist_eq_dist ⟨_,hb 0⟩ y
  have hpos : 0<‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun H => hnot (H ▸ hx)))
  let u := ‖y-x‖⁻¹ • (y-x)
  have hu : ‖u‖=1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos hpos,hpos.ne']
  have hd : y-x=‖y-x‖ • u := by simp [u,smul_smul,hpos.ne']
  obtain ⟨θ,hθ,he⟩ := direction_in_period hu (C.angle 0)
  obtain ⟨k,hk,hl,hr⟩ := interval_index (by omega : 0<n) C.angle hθ.1
    (by rw [show C.angle n = C.angle 0 + 2*π by simpa using C.period 0]; exact hθ.2)
  have hsup := C.arc_support hn hk ⟨hl,hr⟩ hy
  rw [he] at hsup
  have H := projection_normal hv hx hnear _ (hb (↑(k+1)))
  rw [dot_comm,hd,map_smul,dot_comm (C.point _-x) u,map_sub] at H
  have H' : coord u (C.point (↑(k+1))) - coord u x ≤ 0 := nonpos_of_mul_nonpos_right H hpos
  have hgap : coord u y-coord u x=‖y-x‖ := by
    calc
      _ = coord u (‖y-x‖ • u) := by rw [← map_sub,← hd]
      _ = _ := by rw [map_smul,dot_self,hu]; simp
  linarith only [hpos,hsup,H',hgap]

theorem region_polygon (hn : 3≤n) {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K)
    (hb : ∀ j, C.point j ∈ K) : Polygon n C.region :=
  ⟨hc.isBounded.subset (C.region_subset hn hc hv hb),_,_,fun _ => direction_unit _,rfl⟩

end RotatingCycle
end OuterPolygon
