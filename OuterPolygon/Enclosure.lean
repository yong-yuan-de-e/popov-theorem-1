import OuterPolygon.Partition

open Set Metric Real
noncomputable section
namespace OuterPolygon

def NormalPartition.normal (p : NormalPartition) (i : Fin 4) := direction (p.node i.castSucc)

theorem NormalPartition.next_normal (p : NormalPartition) (i : Fin 4) :
    direction (p.node i.succ)=p.normal (i+1) := by
  fin_cases i <;> first | rfl | change direction (p.node 4) = direction (p.node 0)
  rw [p.last,p.zero]
  apply Complex.ext <;> simp [direction]

private theorem direction_covers {u : ℂ} (hu : ‖u‖=1) :
    ∃ φ ∈ Icc 0 (2*π), direction φ = u := by
  have h₁ := Complex.norm_mul_cos_arg u
  have h₂ := Complex.norm_mul_sin_arg u
  rw [hu,one_mul] at h₁ h₂
  by_cases h : 0≤u.arg
  · exact ⟨u.arg,⟨h,by linarith [u.arg_le_pi,pi_pos]⟩,Complex.ext h₁ h₂⟩
  · refine ⟨u.arg+2*π,⟨by linarith [u.neg_pi_lt_arg,pi_pos],by linarith⟩,?_⟩
    apply Complex.ext <;> simp only [direction,cos_add_two_pi,sin_add_two_pi,h₁,h₂]

private theorem enclosing_arc (p : NormalPartition) {φ : ℝ} (h : φ ∈ Icc 0 (2*π)) :
    ∃ i : Fin 4, p.node i.castSucc ≤ φ ∧ φ ≤ p.node i.succ := by
  by_cases h₁ : φ ≤ p.node 1
  · exact ⟨0,by change p.node 0≤φ; rw [p.zero]; exact h.1,h₁⟩
  by_cases h₂ : φ ≤ p.node 2
  · exact ⟨1,le_of_not_ge h₁,h₂⟩
  by_cases h₃ : φ ≤ p.node 3
  · exact ⟨2,le_of_not_ge h₂,h₃⟩
  exact ⟨3,le_of_not_ge h₃,by change φ≤p.node 4; rw [p.last]; exact h.2⟩

theorem sine_interpolation (a b φ : ℝ) (x : ℂ) :
    sin (b-a)*coord (direction φ) x =
      sin (b-φ)*coord (direction a) x + sin (φ-a)*coord (direction b) x := by
  simp only [coord_apply,direction,sin_sub]; ring

/-- For a good normal partition the four supporting halfplanes themselves
give an outer polygon. Repeated normals cover the triangle case. -/
theorem enclosure_of_good {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K)
    (hn : K.Nonempty) {r : ℝ} (hr : 0≤r) (p : NormalPartition) (hg : Good K r p) :
    ∃ Q, Polygon 4 Q ∧ K ⊆ Q ∧ hausdorffDist K Q ≤ r := by
  let Q := cell p.normal (fun i => support K (p.normal i))
  have hsub : K ⊆ Q := fun x hx i => coord_le_support hc hx (p.normal i)
  have near (y : ℂ) (hy : y∈Q) : ∃ x ∈ K, dist y x ≤ r := by
    obtain ⟨x,hx,he⟩ := hc.exists_infDist_eq_dist hn y
    refine ⟨x,hx,?_⟩
    let s := ‖y-x‖
    change s≤r
    by_cases hs : 0<s
    · let u := s⁻¹ • (y-x)
      have hu : ‖u‖=1 := by simp [u,norm_smul,Real.norm_eq_abs,← (show s=‖y-x‖ from rfl),
        abs_of_pos hs,hs.ne']
      have hd : y-x=s • u := by simp [u,smul_smul,hs.ne']
      obtain ⟨φ,hφ,hdir⟩ := direction_covers hu
      have hxy : coord u y-coord u x=s := by rw [← map_sub,hd,map_smul,dot_self,hu]; simp
      obtain ⟨z,hz,hz'⟩ := support_attained hc hn u
      have H := projection_normal hv hx he z hz
      rw [dot_comm,hd,map_smul,dot_comm (z-x) u,map_sub] at H
      have hzx : coord u z ≤ coord u x := by
        have H' : coord u z - coord u x ≤ 0 := nonpos_of_mul_nonpos_right H hs
        linarith
      obtain ⟨i,hi₁,hi₂⟩ := enclosing_arc p hφ
      let a := p.node i.castSucc
      let b := p.node i.succ
      have ha : coord (direction a) y ≤ support K (direction a) := hy i
      have hb : coord (direction b) y ≤ support K (direction b) := p.next_normal i ▸ hy (i+1)
      have hab : a≤b := p.step_nonneg i
      rcases hab.eq_or_lt with eq | lt
      · have Hφ : φ=a := le_antisymm (hi₂.trans_eq eq.symm) hi₁
        rw [← Hφ,hdir,hz'] at ha
        linarith
      have hγ : b-a ∈ Ioo 0 π := ⟨sub_pos.mpr lt,p.step_lt i⟩
      let t := tangentVertex K a b
      have ht := tangent_lines K hγ
      have sin₁ : 0≤sin (b-φ) := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hi₂)
        (by linarith [hγ.2,show a≤φ from hi₁])
      have sin₂ : 0≤sin (φ-a) := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hi₁)
        (by linarith [hγ.2,show φ≤b from hi₂])
      have hquad : coord u y ≤ coord u t := by
        rw [← hdir]
        apply le_of_mul_le_mul_left (a := sin (b-a)) _ (sin_pos_of_pos_of_lt_pi hγ.1 hγ.2)
        rw [sine_interpolation a b φ y,sine_interpolation a b φ t]
        exact add_le_add (mul_le_mul_of_nonneg_left (ha.trans_eq ht.1.symm) sin₁)
          (mul_le_mul_of_nonneg_left (hb.trans_eq ht.2.symm) sin₂)
      obtain ⟨w,hw,hdist⟩ := hc.exists_infDist_eq_dist hn t
      have htw : ‖t-w‖ ≤ r := hdist.ge.trans (hg i lt)
      have hgap := ((le_abs_self _).trans (coord_bound hu (t-w))).trans htw
      rw [map_sub] at hgap
      linarith only [hgap,coord_le_support hc hw u,hz',hzx,hquad,hxy]
    · exact (le_of_not_gt hs).trans hr
  have hQ : Polygon 4 Q := by
    refine ⟨(hc.isBounded.cthickening (δ := r)).subset ?_,p.normal,_,fun _ => direction_unit _,rfl⟩
    intro y hy; obtain ⟨x,hx,hd⟩ := near y hy
    exact mem_cthickening_of_dist_le y x r K hx hd
  exact ⟨Q,hQ,hsub,hausdorffDist_le_of_mem_dist hr (fun x hx => ⟨x,hsub hx,by simpa using hr⟩) near⟩

end OuterPolygon
