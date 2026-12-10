import OuterPolygon.Plane

open Set Metric Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace OuterPolygon

theorem dot_comm (a b : ℂ) : coord a b = coord b a := by simp; ring
theorem dot_self (a : ℂ) : coord a a = ‖a‖^2 := by simp [norm_sq]; ring
theorem dot_turn (a : ℂ) : coord a (turn a) = 0 := by simp [turn]; ring
theorem dot_frame {u : ℂ} (hu : ‖u‖ = 1) (a z : ℂ) :
    coord u a * coord u z + coord (turn u) a * coord (turn u) z = coord a z := by
  have h := norm_sq u
  rw [hu] at h
  simp only [coord_apply,turn]
  linear_combination -(a.re*z.re+a.im*z.im)*h

/-- At a support point b of a finite halfplane intersection, a parabolic
perturbation b + t*v + t²*u detects an active side facing the chosen tangent v. -/
private theorem active_side {n} {a : Fin n → ℂ} {c : Fin n → ℝ} {b u v : ℂ}
    (hb : b ∈ cell a c) (hu : coord u u = 1) (hv : coord u v = 0)
    (hsep : ∀ x ∈ cell a c, coord u (x-b) ≤ 0) :
    ∃ i, coord (a i) b = c i ∧
      (0 < coord (a i) v ∨ (coord (a i) v = 0 ∧ 0 < coord (a i) u)) := by
  by_contra h
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hf : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
      coord (a i) b + t * (coord (a i) v + t * coord (a i) u) ≤ c i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : coord (a i) b = c i
    · have hn := fun H => h ⟨i,hi,H⟩
      have hv' : coord (a i) v ≤ 0 := le_of_not_gt fun hh => hn (Or.inl hh)
      rcases hv'.lt_or_eq with hneg | hzero
      · have hc : Continuous (fun t : ℝ => coord (a i) v + t * coord (a i) u) := by fun_prop
        have he := hc.continuousAt.eventually_lt continuousAt_const
          (show coord (a i) v + (0:ℝ) * coord (a i) u < 0 by simpa using hneg)
        filter_upwards [hp, he.filter_mono nhdsWithin_le_nhds] with t ht ht'
        linarith only [hi, mul_nonpos_of_nonneg_of_nonpos ht.le ht'.le]
      · have hu' : coord (a i) u ≤ 0 := le_of_not_gt fun hh => hn (Or.inr ⟨hzero,hh⟩)
        filter_upwards [hp] with t ht
        rw [hi,hzero,zero_add]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le
          (mul_nonpos_of_nonneg_of_nonpos ht.le hu'))
    · have hc : Continuous (fun t : ℝ => coord (a i) b + t *
          (coord (a i) v + t * coord (a i) u)) := by fun_prop
      have he := hc.continuousAt.eventually_lt continuousAt_const
        (show coord (a i) b + 0 * (coord (a i) v + 0 * coord (a i) u) < c i
          by simpa using (hb i).lt_of_ne hi)
      exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le
  obtain ⟨t,ht,ht'⟩ := (hp.and hf).exists
  let x := b + t • v + (t*t) • u
  have hx : x ∈ cell a c := by
    intro i
    change coord (a i) (b + t • v + (t*t) • u) ≤ c i
    simp only [map_add,map_smul,smul_eq_mul]
    linarith only [ht' i]
  have hh := hsep x hx
  simp only [x,map_sub,map_add,map_smul,smul_eq_mul,hv,hu] at hh
  nlinarith [mul_self_pos.mpr ht.ne']

private theorem strip_component {α β X Y s D d : ℝ}
    (hn : α^2+β^2=1) (hface : 0 < β ∨ β=0 ∧ 0<α)
    (hx : X ≤ 0) (hy : 0 < Y) (hhalf : α*X+β*Y ≤ 0)
    (hsize : X^2+Y^2 ≤ D^2) (hD : 0 ≤ D) (hs : 0 < s) (hoff : s*α ≤ d) :
    s*Y ≤ D*d := by
  have hb : 0 ≤ β := hface.elim le_of_lt fun h => h.1.ge
  have ha : 0 ≤ α := by
    rcases hface with h | h
    · by_contra! h'
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h'.le hx, mul_pos h hy]
    · exact h.2.le
  have hm := mul_self_le_mul_self (mul_nonneg hb hy.le)
    (show β*Y ≤ α*(-X) by linarith)
  have hyD : Y ≤ α*D := by
    apply (sq_le_sq₀ hy.le (mul_nonneg ha hD)).mp
    nlinarith only [hm, mul_le_mul_of_nonneg_left hsize (sq_nonneg α),
      congrArg (fun z => z*Y^2) hn]
  nlinarith only [mul_le_mul_of_nonneg_left hyD hs.le, mul_le_mul_of_nonneg_left hoff hD]

/-- If y survives an outward displacement d of all unit supporting lines,
and b is its projection, the old polygon is thin perpendicular to y-b. -/
private theorem strip_at_projection {n} {a : Fin n → ℂ} {c : Fin n → ℝ}
    {b u : ℂ} {s d D : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (ha : ∀ i, ‖a i‖ = 1) (hu : ‖u‖=1) (hb : b ∈ cell a c)
    (hsep : ∀ x ∈ cell a c, coord u (x-b) ≤ 0)
    (hoff : ∀ i, coord (a i) b = c i → s * coord u (a i) ≤ d)
    (hrad : ∀ x ∈ cell a c, ‖x-b‖ ≤ D) :
    ∀ x ∈ cell a c, |coord (turn u) (x-b)| ≤ D*d/s := by
  intro x hx
  have bound (v : ℂ) (horth : coord u v = 0)
      (hn : ∀ z, (coord u z)^2+(coord v z)^2=‖z‖^2)
      (hf : ∀ z, coord u z * coord u (x-b) + coord v z * coord v (x-b) = coord z (x-b)) :
      coord v (x-b) ≤ D*d/s := by
    by_cases hY : 0 < coord v (x-b)
    · obtain ⟨i,hi,hside⟩ := active_side hb (by rw [dot_self,hu]; norm_num) horth hsep
      have hi' := hn (a i)
      rw [ha i,one_pow] at hi'
      rw [dot_comm (a i) v,dot_comm (a i) u] at hside
      have hhalf : coord (a i) (x-b) ≤ 0 := by rw [map_sub,hi]; linarith [hx i]
      have hh := strip_component hi' hside (hsep x hx) hY ((hf _).trans_le hhalf)
        ((hn _).trans_le ((sq_le_sq₀ (norm_nonneg _) hD).2 (hrad x hx))) hD hs (hoff i hi)
      exact (le_div_iff₀ hs).mpr (by linarith)
    · exact (le_of_not_gt hY).trans (div_nonneg (mul_nonneg hD hd) hs.le)
  have hp := bound (turn u) (dot_turn u) (coords_sq hu) (fun z => dot_frame hu z _)
  have neg (z : ℂ) : coord (-turn u) z = -coord (turn u) z := by simp; ring
  have hm := bound (-turn u) (by rw [map_neg,dot_turn,neg_zero])
    (fun z => by rw [neg,neg_sq]; exact coords_sq hu _)
    (fun z => by rw [neg,neg,neg_mul_neg]; exact dot_frame hu _ _)
  rw [neg] at hm
  exact abs_le.mpr ⟨by linarith,hp⟩

theorem projection_normal {B : Set ℂ} (hv : Convex ℝ B) {y b : ℂ}
    (hb : b ∈ B) (heq : infDist y B = dist y b) :
    ∀ x ∈ B, coord (y-b) (x-b) ≤ 0 := by
  rw [infDist_eq_iInf,dist_eq_norm] at heq
  have hh := (norm_eq_iInf_iff_real_inner_le_zero hv hb).mp heq.symm
  intro x hx
  have h := hh x hx
  rw [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.inner_apply] at h
  change ((x-b) * (starRingEnd ℂ) (y-b)).re ≤ 0 at h
  simp only [Complex.mul_re, Complex.conj_re,Complex.conj_im] at h
  simp only [coord_apply]
  linarith only [h]

/-- The manuscript's comparison estimate, with the sharper 2 diam(B) in
place of the perimeter. The two enclosing polygons are constructed here. -/
theorem comparison {n : ℕ} (hn : 4 ≤ n) {K B : Set ℂ}
    (hc : IsCompact K) (hv : Convex ℝ K) (hbne : B.Nonempty)
    (hBK : B ⊆ K) (hpoly : Polygon n B) {e : ℝ} (he : 0 ≤ e)
    (hopt : LowerBound n K e) :
    e^2 ≤ (2 * diam B + 2*e) * hausdorffDist K B := by
  classical
  let d := hausdorffDist K B
  have hd : 0 ≤ d := hausdorffDist_nonneg
  have hD : 0 ≤ diam B := diam_nonneg
  by_cases hsmall : e ≤ 2*d
  · nlinarith [mul_le_mul_of_nonneg_left hsmall he, mul_nonneg hD hd]
  have hgap : 0 < e-2*d := by linarith
  obtain ⟨hbound,a,c,hunit,hB⟩ := hpoly
  have hBc : IsCompact B := isCompact_of_isClosed_isBounded (hB ▸ cell_closed a c) hbound
  let Q := cell a (fun i => c i+d)
  have hsub : K ⊆ Q := by
    intro x hx i
    obtain ⟨b,hb,hxb⟩ := near_of_hausdorff hc hBc hbne hx
    have h := (le_abs_self _).trans (coord_bound (hunit i) (x-b))
    rw [map_sub] at h
    rw [dist_eq_norm] at hxb
    have hh : b ∈ cell a c := hB ▸ hb
    change coord (a i) x ≤ c i + d
    linarith only [h, hh i, show ‖x-b‖ ≤ d from hxb]
  let R := (2 * diam B * d) / (e-2*d)
  have hR : 0 ≤ R := div_nonneg (by positivity) hgap.le
  have near (y : ℂ) (hy : y ∈ Q) : ∃ b ∈ B, dist y b ≤ R := by
    obtain ⟨b,hb,heq⟩ := hBc.exists_infDist_eq_dist hbne y
    refine ⟨b,hb,?_⟩
    let s := ‖y-b‖
    change s ≤ R
    by_cases hs : 0 < s
    · let u := s⁻¹ • (y-b)
      have hu : ‖u‖=1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),
        ← show s = ‖y-b‖ from rfl,abs_of_pos hs,hs.ne']
      have hdisp : y-b = s • u := by simp [u,smul_smul,hs.ne']
      have hscale (z : ℂ) : coord (y-b) z = s * coord u z := by
        rw [dot_comm (y-b),hdisp, map_smul, dot_comm z]; rfl
      have hp := projection_normal (hB ▸ cell_convex a c) hb heq
      have hsep : ∀ x ∈ cell a c, coord u (x-b) ≤ 0 := by
        intro x hx
        have h := hp x (hB.symm ▸ hx)
        rw [hscale] at h
        exact nonpos_of_mul_nonpos_right h hs
      have hoff (i) (hei : coord (a i) b = c i) : s * coord u (a i) ≤ d := by
        have h := hy i
        change coord (a i) y ≤ c i + d at h
        rw [← hscale, dot_comm, map_sub, hei]
        linarith
      have hrad (x : ℂ) (hx : x ∈ cell a c) : ‖x-b‖ ≤ diam B :=
        dist_le_diam_of_mem hbound (hB.symm ▸ hx) hb
      have strip := strip_at_projection hs hd hD hunit hu (hB ▸ hb) hsep hoff hrad
      let w := diam B*d/s
      have hstrip (x : ℂ) (hx : x ∈ K) : coord (turn u) b-w-d ≤ coord (turn u) x ∧
          coord (turn u) x ≤ coord (turn u) b+w+d := by
        obtain ⟨z,hz,hxz⟩ := near_of_hausdorff hc hBc hbne hx
        have h₁ := abs_le.mp (strip z (hB ▸ hz))
        have h₂ := abs_le.mp ((coord_bound ((norm_turn u).trans hu) (x-z)).trans
          (show ‖x-z‖ ≤ d from hxz))
        rw [map_sub] at h₁ h₂
        dsimp only [w]
        constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
      obtain ⟨T,hT,hKT,herr⟩ := rectangle hc hv (hbne.mono hBK) hu hstrip
      have ht := (hopt T (polygon_mono (by decide) hn hT) hKT).trans herr
      have hw : w*s = diam B*d := div_mul_cancel₀ _ hs.ne'
      have hle : e-2*d ≤ 2*w := by linarith
      apply (le_div_iff₀ hgap).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hle hs.le,hw]
    · exact (le_of_not_gt hs).trans hR
  have hQ : Polygon n Q := by
    refine ⟨(hBc.isBounded.cthickening (δ := R)).subset ?_,a,_,hunit,rfl⟩
    intro y hy
    obtain ⟨b,hb,hr⟩ := near y hy
    exact mem_cthickening_of_dist_le y b R B hb hr
  have hh : hausdorffDist K Q ≤ R := hausdorffDist_le_of_mem_dist hR
    (fun x hx => ⟨x,hsub hx,by simpa using hR⟩)
    (fun y hy => by obtain ⟨b,hb,h⟩ := near y hy; exact ⟨b,hBK hb,h⟩)
  have hle := (le_div_iff₀ hgap).mp ((hopt Q hQ hsub).trans hh)
  change e^2 ≤ (2*diam B+2*e)*d
  linarith only [hle]

end OuterPolygon
