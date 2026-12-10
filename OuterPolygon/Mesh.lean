import OuterPolygon.Enclosure

open Set Metric Real
noncomputable section
namespace OuterPolygon

/-- A lifted cyclic list of normals; indices above n are immaterial. -/
structure Mesh (n : ℕ) where
  atAngle : ℕ → ℝ
  start : atAngle 0 = 0
  finish : atAngle n = 2*π
  ordered : ∀ i<n, atAngle i ≤ atAngle (i+1)
  gap : ∀ i<n, atAngle (i+1)-atAngle i < π

def Mesh.good {n} (p : Mesh n) (K : Set ℂ) (r : ℝ) :=
  ∀ i<n, p.atAngle i < p.atAngle (i+1) → cornerError K (p.atAngle i) (p.atAngle (i+1)) ≤ r
def Mesh.bad {n} (p : Mesh n) (K : Set ℂ) (r : ℝ) :=
  ∀ i<n, p.atAngle i < p.atAngle (i+1) ∧ r ≤ cornerError K (p.atAngle i) (p.atAngle (i+1))

theorem mesh_dichotomy {n : ℕ} (hn : 4≤n) {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) {r : ℝ} (hr : 0<r) :
    (∃ p : Mesh n, p.good K r) ∨ (∃ p : Mesh n, p.bad K r) := by
  classical
  obtain ⟨U,hU,wide⟩ := wide_step hc hi r
  choose step hstep using threshold hc hv (hi.mono interior_subset) hr hU wide
  let g (i : ℕ) := step^[i] 0
  have localStep (i : ℕ) : g i < g (i+1) ∧ g (i+1) < g i+U ∧ cornerError K (g i) (g (i+1))=r := by
    simpa only [g,Function.iterate_succ_apply'] using hstep (g i)
  let T := 2*π
  by_cases hit : T ≤ g n
  · let a := fun i => min (g i) T
    have mono i : a i ≤ a (i+1) := min_le_min_right _ (localStep i).1.le
    have left i (h : a i < a (i+1)) : a i=g i := by
      have h' := h.trans_le (min_le_right ..)
      exact min_eq_left (lt_of_not_ge (fun hh => by rw [show a i=T from min_eq_right hh] at h'; exact h'.false)).le
    have small i : a (i+1)-a i<π := by
      rcases (mono i).eq_or_lt with hh|hh
      · rw [hh,sub_self]; exact pi_pos
      · rw [left i hh]
        linarith [show a (i+1)≤g (i+1) from min_le_left ..,(localStep i).2.1,hU.2]
    let p : Mesh n := ⟨a,min_eq_left (by change 0≤2*π; positivity),
      min_eq_right hit,fun i _ => mono i,fun i _ => small i⟩
    left; refine ⟨p,?_⟩
    intro i _ hh
    change cornerError K (a i) (a (i+1)) ≤ r
    rw [left i hh]
    exact (error_mono hc hv (hi.mono interior_subset) (left i hh ▸ hh) (min_le_left ..)
      (by linarith [(localStep i).2.1,hU.2])).trans_eq (localStep i).2.2
  · let floorNode (i : ℕ) := T - ((n:ℝ)-i)*U
    let a := fun i => max (g i) (floorNode i)
    have rise (i : ℕ) : floorNode (i+1)=floorNode i+U := by dsimp [floorNode]; push_cast; ring
    have span i : a (i+1) ≤ a i+U := by
      apply max_le
      · linarith [(localStep i).2.1,show g i ≤ a i from le_max_left ..]
      · linarith [rise i,show floorNode i ≤ a i from le_max_right ..]
    have mono i : a i < a (i+1) := by
      apply max_lt
      · exact (localStep i).1.trans_le (le_max_left ..)
      · linarith [rise i,show floorNode (i+1) ≤ a (i+1) from le_max_right ..,hU.1,pi_pos]
    have p0 : a 0=0 := by
      apply max_eq_left
      simp only [floorNode,g,T,Nat.cast_zero,sub_zero,Function.iterate_zero, id_eq]
      have hnr : (4:ℝ)≤n := by exact_mod_cast hn
      nlinarith [mul_le_mul_of_nonneg_right hnr (by linarith [hU.1,pi_pos] : 0≤U),hU.1]
    have pN : a n=2*π := by
      simpa only [a,floorNode,sub_self,zero_mul,sub_zero] using max_eq_right (le_of_not_ge hit)
    let p : Mesh n := ⟨a,p0,pN,fun i _ => (mono i).le,fun i _ => by linarith [span i,hU.2]⟩
    right; refine ⟨p,?_⟩
    intro i _
    refine ⟨mono i,?_⟩
    change r ≤ cornerError K (a i) (a (i+1))
    by_cases hh : floorNode i ≤ g i
    · have he : a i=g i := max_eq_left hh
      rw [he,← (localStep i).2.2]
      apply error_mono hc hv (hi.mono interior_subset) (localStep i).1 (le_max_left ..)
      linarith [span i,he,hU.2]
    · have hL : a i=floorNode i := max_eq_right (le_of_not_ge hh)
      have hR : a (i+1)=floorNode (i+1) := max_eq_right (by linarith [(localStep i).2.1,rise i])
      rw [hL,hR,rise]; exact (wide _).le

/-- A continuous unit direction has a lift into any closed interval of length 2π. -/
theorem direction_in_period {u : ℂ} (hu : ‖u‖=1) (start : ℝ) :
    ∃ φ ∈ Icc start (start+2*π), direction φ=u := by
  obtain ⟨k,hk,_⟩ := existsUnique_add_zsmul_mem_Ioc two_pi_pos u.arg start
  refine ⟨_,⟨hk.1.le,hk.2⟩,?_⟩
  apply Complex.ext
  · change cos (u.arg + k • (2*π))=u.re
    rw [(cos_periodic.zsmul k)]; simpa [hu] using Complex.norm_mul_cos_arg u
  · change sin (u.arg + k • (2*π))=u.im
    rw [(sin_periodic.zsmul k)]; simpa [hu] using Complex.norm_mul_sin_arg u

theorem interval_index {n : ℕ} (hn : 0<n) (f : ℕ → ℝ) {x : ℝ}
    (hl : f 0 ≤ x) (hr : x ≤ f n) : ∃ i<n, f i≤x ∧ x≤f (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : f n ≤ x
    · exact ⟨n,by omega,h,hr⟩
    · have hn' : 0<n := by
        by_contra! h'
        have he : n=0 := by omega
        exact h (he ▸ hl)
      obtain ⟨i,hi,H⟩ := ih hn' (le_of_not_ge h)
      exact ⟨i,by omega,H⟩

theorem mesh_enclosure {n : ℕ} (hn : 0<n) {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K)
    (hne : K.Nonempty) {r : ℝ} (hr : 0≤r) (p : Mesh n) (hg : p.good K r) :
    ∃ Q, Polygon n Q ∧ K ⊆ Q ∧ hausdorffDist K Q ≤ r := by
  let a := p.atAngle
  let normal (i : Fin n) := direction (a i)
  let Q := cell normal (fun i => support K (normal i))
  have hsub : K ⊆ Q := fun x hx i => coord_le_support hc hx (normal i)
  have near (y : ℂ) (hy : y∈Q) : ∃ x ∈ K, dist y x ≤ r := by
    obtain ⟨x,hx,he⟩ := hc.exists_infDist_eq_dist hne y
    refine ⟨x,hx,?_⟩
    let s := ‖y-x‖
    change s≤r
    by_cases hs : 0<s
    · let u := s⁻¹ • (y-x)
      have hu : ‖u‖=1 := by simp [u,norm_smul,Real.norm_eq_abs,← (show s=‖y-x‖ from rfl),abs_of_pos hs,hs.ne']
      have hd : y-x=s • u := by simp [u,smul_smul,hs.ne']
      obtain ⟨φ,hφ,hdir⟩ := direction_in_period hu 0
      have hxy : coord u y-coord u x=s := by rw [← map_sub,hd,map_smul,dot_self,hu]; simp
      obtain ⟨z,hz,hz'⟩ := support_attained hc hne u
      have H := projection_normal hv hx he z hz
      rw [dot_comm,hd,map_smul,dot_comm (z-x) u,map_sub] at H
      have hzx : coord u z ≤ coord u x := by
        have H' : coord u z - coord u x ≤ 0 := nonpos_of_mul_nonpos_right H hs
        linarith
      obtain ⟨i,hi,hi₁,hi₂⟩ := interval_index hn a (show a 0≤φ by rw [show a 0=0 from p.start]; exact hφ.1)
        (show φ ≤ a n by rw [show a n=_ from p.finish]; linarith [hφ.2])
      have ha : coord (direction (a i)) y ≤ support K (direction (a i)) := hy ⟨i,hi⟩
      have hb : coord (direction (a (i+1))) y ≤ support K (direction (a (i+1))) := by
        by_cases h : i+1<n
        · exact hy ⟨_,h⟩
        · have he' : direction (a (i+1))=direction (a 0) := by
            rw [show i+1=n by omega,show a n=_ from p.finish,show a 0=_ from p.start]
            apply Complex.ext <;> simp [direction]
          rw [he']; exact hy ⟨0,hn⟩
      rcases (p.ordered i hi).eq_or_lt with eq | lt
      · have Hφ : φ=a i := le_antisymm (hi₂.trans_eq eq.symm) hi₁
        rw [← Hφ,hdir,hz'] at ha; linarith
      have hγ : a (i+1)-a i ∈ Ioo 0 π := ⟨sub_pos.mpr lt,p.gap i hi⟩
      let t := tangentVertex K (a i) (a (i+1))
      have ht := tangent_lines K hγ
      have sin₁ := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hi₂)
        (by linarith [hγ.2] : a (i+1)-φ ≤ π)
      have sin₂ := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hi₁)
        (by linarith [hγ.2] : φ-a i ≤ π)
      have hquad : coord u y ≤ coord u t := by
        rw [← hdir]
        apply le_of_mul_le_mul_left (a := sin (a (i+1)-a i)) _ (sin_pos_of_pos_of_lt_pi hγ.1 hγ.2)
        rw [sine_interpolation _ _ φ y,sine_interpolation (a i) (a (i+1)) φ t]
        exact add_le_add (mul_le_mul_of_nonneg_left (ha.trans_eq ht.1.symm) sin₁)
          (mul_le_mul_of_nonneg_left (hb.trans_eq ht.2.symm) sin₂)
      obtain ⟨w,hw,hdist⟩ := hc.exists_infDist_eq_dist hne t
      have htw : ‖t-w‖ ≤ r := hdist.ge.trans (hg i hi lt)
      have hgap := ((le_abs_self _).trans (coord_bound hu (t-w))).trans htw
      rw [map_sub] at hgap
      linarith only [hgap,coord_le_support hc hw u,hz',hzx,hquad,hxy]
    · exact (le_of_not_gt hs).trans hr
  have hQ : Polygon n Q := by
    refine ⟨(hc.isBounded.cthickening (δ := r)).subset ?_,normal,_,fun _ => direction_unit _,rfl⟩
    intro y hy; obtain ⟨x,hx,hd⟩ := near y hy
    exact mem_cthickening_of_dist_le y x r K hx hd
  exact ⟨Q,hQ,hsub,hausdorffDist_le_of_mem_dist hr (fun x hx => ⟨x,hsub hx,by simpa using hr⟩) near⟩

end OuterPolygon
