import OuterPolygon.Contacts

open Real Set Metric
noncomputable section
namespace OuterPolygon

theorem direction_unit (a : ℝ) : ‖direction a‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq]
  change cos a^2+sin a^2=1^2
  nlinarith [sin_sq_add_cos_sq a]

theorem dot_dir (a b : ℝ) : coord (direction a) (direction b) = cos (a-b) := by
  simp [direction,cos_sub]

theorem dot_dir_turn (a b : ℝ) : coord (direction a) (turn (direction b)) = sin (a-b) := by
  simp [direction,turn,sin_sub]; ring

theorem expand_frame {u : ℂ} (hu : ‖u‖=1) (x : ℂ) :
    x = coord u x • u + coord (turn u) x • turn u := by
  have H := norm_sq u
  rw [hu] at H
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,coord_apply,turn] <;>
    first | linear_combination x.re*H | linear_combination x.im*H

def tangentVertex (K : Set ℂ) (a b : ℝ) : ℂ :=
  support K (direction a) • direction a +
  ((support K (direction b)-support K (direction a)*cos (b-a))/sin (b-a)) • turn (direction a)

theorem tangent_lines (K : Set ℂ) {a b : ℝ} (h : b-a ∈ Ioo 0 π) :
    coord (direction a) (tangentVertex K a b) = support K (direction a) ∧
    coord (direction b) (tangentVertex K a b) = support K (direction b) := by
  have sn := sin_pos_of_pos_of_lt_pi h.1 h.2
  simp only [tangentVertex,map_add,map_smul,smul_eq_mul,dot_dir,dot_dir_turn,sub_self,
    cos_zero,sin_zero,mul_one,mul_zero,add_zero,true_and]
  field_simp

theorem tangent_cont {K : Set ℂ} (hc : IsCompact K) (a : ℝ) :
    ContinuousOn (tangentVertex K a) (Ioo a (a+π)) := by
  have sn (x) (hx : x ∈ Ioo a (a+π)) : sin (x-a) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
  apply continuousOn_const.add
  exact (ContinuousOn.div (((support_cont hc).comp direction_cont).continuousOn.sub
    (continuousOn_const.mul (continuous_cos.comp (continuous_id.sub continuous_const)).continuousOn))
    (continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn sn).smul continuousOn_const

def cornerError (K : Set ℂ) (a b : ℝ) := infDist (tangentVertex K a b) K

theorem contact_rays {K : Set ℂ} (hc : IsCompact K) {a b : ℝ} (h : b-a ∈ Ioo 0 π)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (h₁ : support K (direction a) = coord (direction a) x)
    (h₂ : support K (direction b) = coord (direction b) y) :
    ∃ r s : ℝ, 0≤r ∧ 0≤s ∧ tangentVertex K a b-x = r • turn (direction a) ∧
      y-tangentVertex K a b = s • turn (direction b) := by
  let t := tangentVertex K a b
  have H := tangent_lines K h
  have frame (w z : ℂ) (hw : ‖w‖=1) (hz : coord w z = 0) :
      z = coord (turn w) z • turn w := by simpa only [hz,zero_smul,zero_add] using expand_frame hw z
  have hL := frame (direction a) (t-x) (direction_unit _) (by rw [map_sub,H.1,h₁,sub_self])
  have hR := frame (direction b) (y-t) (direction_unit _) (by rw [map_sub,H.2,h₂,sub_self])
  have sn := sin_pos_of_pos_of_lt_pi h.1 h.2
  refine ⟨_,_,?_,?_,hL,hR⟩
  · have H' := congrArg (coord (direction b)) hL
    rw [map_sub,map_smul,H.2,dot_dir_turn] at H'
    have hm := coord_le_support hc hx (direction b)
    change _ = _ * _ at H'
    exact nonneg_of_mul_nonneg_left (by linarith only [H',hm]) sn
  · have H' := congrArg (coord (direction a)) hR
    rw [map_sub,map_smul,H.1,dot_dir_turn,show a-b = -(b-a) by ring,sin_neg] at H'
    have hm := coord_le_support hc hy (direction a)
    change _ = _ * _ at H'
    exact nonneg_of_mul_nonneg_left (by linarith only [H',hm]) sn

theorem corner_frame {K : Set ℂ} (hc : IsCompact K) {a b : ℝ} (h : b-a ∈ Ioo 0 π)
    {x y : ℂ} (hx : x∈K) (hy : y∈K) (h₁ : support K (direction a)=coord (direction a) x)
    (h₂ : support K (direction b)=coord (direction b) y) (he : 0<cornerError K a b) :
    Nonempty (Corner x y (tangentVertex K a b) ((b-a)/2)) := by
  obtain ⟨r,s,hr,hs,hL,hR⟩ := contact_rays hc h hx hy h₁ h₂
  have hnot : tangentVertex K a b ∉ K := by
    intro hh
    exact (not_le_of_gt he) ((infDist_le_dist_of_mem hh).trans (le_of_eq (dist_self _)))
  have hr' : 0<r := hr.lt_of_ne (by
    intro hh; rw [← hh,zero_smul,sub_eq_zero] at hL; exact hnot (hL ▸ hx))
  have hs' : 0<s := hs.lt_of_ne (by
    intro hh; rw [← hh,zero_smul,sub_eq_zero] at hR; exact hnot (hR ▸ hy))
  let θ := (b-a)/2
  let m := (a+b)/2
  let u := -direction m
  have hminus : m-θ=a := by dsimp [m,θ]; ring
  have hplus : m+θ=b := by dsimp [m,θ]; ring
  have hl : sin θ • u + cos θ • turn u = -turn (direction a) := by
    rw [← hminus]
    apply Complex.ext <;> simp [u,direction,turn,Complex.real_smul,sin_sub,cos_sub,-Complex.ofReal_sin,-Complex.ofReal_cos] <;> ring
  have hray : sin θ • u - cos θ • turn u = turn (direction b) := by
    rw [← hplus]
    apply Complex.ext <;> simp [u,direction,turn,Complex.real_smul,sin_add,cos_add,-Complex.ofReal_sin,-Complex.ofReal_cos] <;> ring
  refine ⟨⟨u,by simp [u,direction_unit],r,s,hr',hs',?_,?_⟩⟩
  · change x = _ + r • (sin θ • u + cos θ • turn u)
    rw [hl,smul_neg,← hL]; abel
  · change y = _ + s • (sin θ • u - cos θ • turn u)
    rw [hray,← hR]; abel

/-- On a fixed supporting line the tangent intersection moves forwards as the
second normal turns. Convexity of parallel bodies then orders the errors. -/
theorem error_mono {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    {a b c : ℝ} (hab : a<b) (hbc : b≤c) (hcπ : c<a+π) :
    cornerError K a b ≤ cornerError K a c := by
  obtain ⟨x,hx,h₁⟩ := support_attained hc hn (direction a)
  obtain ⟨y,hy,h₂⟩ := support_attained hc hn (direction b)
  obtain ⟨z,hz,h₃⟩ := support_attained hc hn (direction c)
  have hb' : b-a ∈ Ioo 0 π := ⟨by linarith,by linarith⟩
  have hc' : c-a ∈ Ioo 0 π := ⟨by linarith,by linarith⟩
  obtain ⟨r,s,hr,hs,hL,hR⟩ := contact_rays hc hb' hx hy h₁ h₂
  obtain ⟨R,_,hR₀,_,hL',_⟩ := contact_rays hc hc' hx hz h₁ h₃
  have hproj := congrArg (coord (direction c)) hR
  simp only [map_sub,map_smul,smul_eq_mul,dot_dir_turn] at hproj
  have hforward : coord (direction c) (tangentVertex K a b) ≤ support K (direction c) := by
    have hsin : 0≤sin (c-b) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith only [hproj,mul_nonneg hs hsin,coord_le_support hc hy (direction c)]
  have hsmall := congrArg (coord (direction c)) hL
  have hlarge := congrArg (coord (direction c)) hL'
  simp only [map_sub,map_smul,smul_eq_mul,dot_dir_turn] at hsmall hlarge
  rw [(tangent_lines K hc').2] at hlarge
  have horder : r≤R := le_of_mul_le_mul_right (a := sin (c-a)) (by linarith only [hsmall,hlarge,hforward])
    (sin_pos_of_pos_of_lt_pi hc'.1 hc'.2)
  by_cases hzero : R=0
  · have hz' : r=0 := le_antisymm (horder.trans_eq hzero) hr
    rw [hz',zero_smul,sub_eq_zero] at hL
    unfold cornerError; rw [hL,infDist_zero_of_mem hx]; exact infDist_nonneg
  have hrpos := lt_of_le_of_ne hR₀ (Ne.symm hzero)
  obtain ⟨k,hk,hnear⟩ := hc.exists_infDist_eq_dist hn (tangentVertex K a c)
  let f := r/R
  have hf : 0≤f := div_nonneg hr hR₀
  have hf' : f≤1 := (div_le_one hrpos).2 horder
  have hsum : (1-f)+f=1 := by ring
  have hconv := hv hx hk (sub_nonneg.mpr hf') hf hsum
  have hline : tangentVertex K a b = (1-f) • x+f • tangentVertex K a c := by
    have hh : f*R=r := div_mul_cancel₀ r hzero
    calc
      _ = x + r • turn (direction a) := by rw [← hL]; abel
      _ = x + f • (tangentVertex K a c-x) := by rw [hL',smul_smul,hh]
      _ = _ := by rw [sub_smul,one_smul,smul_sub]; abel
  have hed := infDist_le_dist_of_mem (x := tangentVertex K a b) hconv
  rw [hline,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hf] at hed
  unfold cornerError
  rw [hline,hnear,dist_eq_norm]
  exact hed.trans (by nlinarith only [mul_le_mul_of_nonneg_right hf' (norm_nonneg (tangentVertex K a c-k))])

end OuterPolygon
