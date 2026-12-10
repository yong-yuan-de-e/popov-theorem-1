import OuterPolygon.Plane

open Set Metric
noncomputable section
namespace OuterPolygon

def orient (a b c : ℂ) := coord (turn (b-a)) (c-a)

def mix (a b : ℂ) (s : ℝ) := (1-s) • a + s • b

/-- Taking a point strictly inside each of three successive sides preserves
the orientation of the quadruple. The determinant expands into four
positively weighted triangle areas. -/
theorem orient_three_contacts {a b c d : ℂ} {s t r : ℝ}
    (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1)
    (h₀ : 0 < orient a b c) (h₁ : 0 < orient b c d)
    (h₂ : 0 < orient c d a) (h₃ : 0 < orient d a b) :
    0 < orient (mix a b s) (mix b c t) (mix c d r) := by
  have ident : orient (mix a b s) (mix b c t) (mix c d r) =
      (1-s)*(1-t)*(1-r)*orient a b c+(1-s)*(1-t)*r*orient d a b+
      (1-s)*t*r*orient c d a+s*t*r*orient b c d := by
    simp [orient,mix,turn,Complex.real_smul]; ring
  rw [ident]
  have hs' := sub_pos.mpr hs.2
  have ht' := sub_pos.mpr ht.2
  have hr' := sub_pos.mpr hr.2
  obtain ⟨_,_⟩ := hs; obtain ⟨_,_⟩ := ht; obtain ⟨_,_⟩ := hr
  positivity

private theorem orient_cyclic (a b c : ℂ) : orient a b c = orient b c a := by
  simp [orient,turn]; ring
private theorem orient_swap (a b c : ℂ) : orient a b c = -orient b a c := by
  simp [orient,turn]; ring
private theorem triangle_mem {K : Set ℂ} (hv : Convex ℝ K) {a b c x : ℂ}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (h : 0 < orient a b c)
    (h₁ : 0 ≤ orient b c x) (h₂ : 0 ≤ orient c a x) (h₃ : 0 ≤ orient a b x) : x ∈ K := by
  let w : Fin 3 → ℝ := ![orient b c x/orient a b c,orient c a x/orient a b c,
    orient a b x/orient a b c]
  let p : Fin 3 → ℂ := ![a,b,c]
  have sum : ∑ i, w i = 1 := by
    simp [w,Fin.sum_univ_three]
    field_simp [h.ne']
    simp [orient,turn]; ring
  have hx := hv.sum_mem (t := Finset.univ) (w := w) (z := p)
    (by intro i _; fin_cases i <;> simp [w,div_nonneg,h.le,h₁,h₂,h₃]) sum
    (by intro i _; fin_cases i <;> simp [p,ha,hb,hc])
  convert hx using 1
  simp only [Fin.sum_univ_three]
  change x = (orient b c x / orient a b c) • a + (orient c a x / orient a b c) • b +
    (orient a b x / orient a b c) • c
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.real_smul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] <;>
    field_simp [h.ne'] <;> simp [orient,turn] <;> ring

/-- Four points given in strict convex counterclockwise order define a
bounded four-halfplane intersection contained in any convex set containing the points. -/
theorem hull_four {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K) (v : Fin 4 → ℂ)
    (hmem : ∀ i, v i ∈ K) (hccw : ∀ i, 0 < orient (v i) (v (i+1)) (v (i+2))) :
    ∃ B, Polygon 4 B ∧ B ⊆ K ∧ (∀ i, v i ∈ B) ∧
      ∃ z ∈ segment ℝ (v 0) (v 2), z ∈ segment ℝ (v 1) (v 3) := by
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  have h₀ : 0<orient a b c := hccw 0
  have h₁ : 0<orient b c d := hccw 1
  have h₂ : 0<orient c d a := hccw 2
  have h₃ : 0<orient d a b := hccw 3
  let B := {x : ℂ | ∀ i : Fin 4, 0 ≤ orient (v i) (v (i+1)) x}
  have hsub : B ⊆ K := by
    intro x hx
    have H₀ : 0≤orient a b x := hx 0
    have H₁ : 0≤orient b c x := hx 1
    have H₂ : 0≤orient c d x := hx 2
    have H₃ : 0≤orient d a x := hx 3
    by_cases hside : 0≤orient c a x
    · exact triangle_mem hv (hmem 0) (hmem 1) (hmem 2) h₀ H₁ hside H₀
    · exact triangle_mem hv (hmem 2) (hmem 3) (hmem 0) h₂ H₃
        (by rw [orient_swap a c]; linarith) H₂
  let raw (i : Fin 4) := -turn (v (i+1)-v i)
  have hn (i : Fin 4) : 0 < ‖raw i‖ := by
    rw [show ‖raw i‖ = ‖v (i+1)-v i‖ by simp [raw,norm_turn], norm_pos_iff,sub_ne_zero]
    intro hh
    have h := hccw i
    rw [hh] at h
    simp [orient,turn] at h
  let u (i) := ‖raw i‖⁻¹ • raw i
  have hu (i) : ‖u i‖=1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos (hn i),(hn i).ne']
  have poly : Polygon 4 B := by
    refine ⟨hc.isBounded.subset hsub,u,(fun i => coord (u i) (v i)),hu,?_⟩
    ext x
    change (∀ i,0 ≤ orient (v i) (v (i+1)) x) ↔ (∀ i,coord (u i) x ≤ coord (u i) (v i))
    apply forall_congr'
    intro i
    have H : coord (u i) x - coord (u i) (v i) = -‖raw i‖⁻¹ * orient (v i) (v (i+1)) x := by
      simp [u,orient,Complex.real_smul,raw,turn]; ring
    have hr := inv_pos.mpr (hn i)
    constructor
    · intro hh; linarith only [H,mul_nonneg hr.le hh]
    · intro hh; by_contra! neg; nlinarith only [H,hh,mul_neg_of_pos_of_neg hr neg]
  have hABd := (orient_cyclic d a b) ▸ h₃
  have hBCa := (orient_cyclic a b c) ▸ h₀
  have hCDb := (orient_cyclic b c d) ▸ h₁
  have hDAc := (orient_cyclic c d a) ▸ h₂
  have z₁ (x y : ℂ) : orient x y x = 0 := by simp [orient]
  have z₂ (x y : ℂ) : orient x y y = 0 := by simp [orient,turn]; ring
  have hvB (j : Fin 4) : v j ∈ B := by
    intro i
    fin_cases i <;> fin_cases j <;>
      first | exact h₀.le | exact h₁.le | exact h₂.le | exact h₃.le |
        exact hABd.le | exact hBCa.le | exact hCDb.le | exact hDAc.le |
        exact le_of_eq (z₁ _ _).symm | exact le_of_eq (z₂ _ _).symm
  refine ⟨B,poly,hsub,hvB,?_⟩
  have H : orient a b c + orient c d a = orient b c d + orient d a b := by simp [orient,turn]; ring
  let den := orient a b c + orient c d a
  have hden : 0 < den := add_pos h₀ h₂
  let z := (orient b c d/den) • a + (orient d a b/den) • c
  refine ⟨z,⟨_,_,div_nonneg h₁.le hden.le,div_nonneg h₃.le hden.le,?_,rfl⟩,
    ⟨_,_,div_nonneg h₂.le hden.le,div_nonneg h₀.le hden.le,?_,?_⟩⟩
  · rw [← add_div,← H]; exact div_self hden.ne'
  · rw [← add_div,add_comm]; exact div_self hden.ne'
  · dsimp only [z]
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.real_smul,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] <;>
      field_simp [hden.ne'] <;> simp [orient,turn] <;> ring

end OuterPolygon
