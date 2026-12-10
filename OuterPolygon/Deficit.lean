import OuterPolygon.Perimeter
import OuterPolygon.Comparison

open Real Set Metric MeasureTheory
open scoped Interval
noncomputable section
namespace OuterPolygon

private theorem farthest {K B : Set ℂ} (hc : IsCompact K) (hb : IsCompact B)
    (hn : B.Nonempty) (sub : B ⊆ K) :
    ∃ p ∈ K, ∃ b ∈ B, hausdorffDist K B = dist p b ∧ infDist p B = dist p b := by
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn (hn.mono sub) (continuous_infDist_pt B).continuousOn
  obtain ⟨b,hb',he⟩ := hb.exists_infDist_eq_dist hn p
  refine ⟨p,hp,b,hb',le_antisymm ?_ ?_,he⟩
  · apply hausdorffDist_le_of_infDist dist_nonneg
    · exact fun x hx => (isMaxOn_iff.mp hm x hx).trans he.le
    · intro x hx
      exact (infDist_le_dist_of_mem (sub hx)).trans (by simpa using (dist_nonneg (x:=p) (y:=b)))
  · rw [← he]
    exact infDist_le_hausdorffDist_of_mem hp
      (hausdorffEdist_ne_top_of_nonempty_of_bounded (hn.mono sub) hn hc.isBounded hb.isBounded)

/-- A supporting line through b, perpendicular to p-b, cuts off a triangle.
Its projected base endpoints A,C need not belong to B. Compare their support
gain pointwise and then integrate the two opposite directions. -/
private theorem cap_gain {K B : Set ℂ} (hc : IsCompact K) (hb : IsCompact B)
    (hn : B.Nonempty) (sub : B ⊆ K) {p b u : ℂ} (hp : p ∈ K)
    {s lo hi : ℝ} (hs : 0 ≤ s) (hu : ‖u‖=1) (hu' : p-b = s • u)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (hsep : ∀ x ∈ B, coord u (x-b) ≤ 0)
    (hstrip : ∀ x ∈ B, lo ≤ coord (turn u) (x-b) ∧ coord (turn u) (x-b) ≤ hi)
    (v : ℂ) :
    let A := b+lo • turn u
    let C := b+hi • turn u
    max 0 (coord v p-max (coord v A) (coord v C)) ≤ support K v-support B v := by
  dsimp only
  have hmono := support_le_of_subset hc hb hn sub v
  have hproj (x : ℂ) : coord v x - coord v b =
      coord u v * coord u (x-b) + coord (turn u) v * coord (turn u) (x-b) := by
    rw [dot_frame hu,map_sub]
  have hA : coord v (b+lo • turn u) = coord v b+lo*coord (turn u) v := by
    rw [map_add,map_smul,dot_comm v (turn u)]; rfl
  have hC : coord v (b+hi • turn u) = coord v b+hi*coord (turn u) v := by
    rw [map_add,map_smul,dot_comm v (turn u)]; rfl
  rw [hA,hC,max_le_iff]
  refine ⟨by linarith,?_⟩
  by_cases hsign : 0 ≤ coord u v
  · obtain ⟨x,hx,he⟩ := support_attained hb hn v
    have hmax : coord v x ≤ max (coord v b + lo * coord (turn u) v)
        (coord v b + hi * coord (turn u) v) := by
      have hN := mul_nonpos_of_nonneg_of_nonpos hsign (hsep x hx)
      rcases le_total 0 (coord (turn u) v) with h | h
      · apply le_trans _ (le_max_right ..)
        nlinarith only [hN,hproj x,mul_le_mul_of_nonneg_left (hstrip x hx).2 h]
      · apply le_trans _ (le_max_left ..)
        nlinarith only [hN,hproj x,mul_le_mul_of_nonpos_left (hstrip x hx).1 h]
    linarith only [hmax,he,coord_le_support hc hp v]
  · have hpb : coord v p-coord v b = s*coord u v := by
      rw [← map_sub,hu',map_smul,dot_comm v u]; rfl
    have hneg := mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_ge hsign)
    have hbase : coord v b ≤ max (coord v b+lo*coord (turn u) v)
        (coord v b+hi*coord (turn u) v) := by
      rcases le_total 0 (coord (turn u) v) with h | h
      · exact le_trans (le_add_of_nonneg_right (mul_nonneg hhi h)) (le_max_right ..)
      · exact le_trans (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hlo h)) (le_max_left ..)
    linarith

private theorem abs_identity (p a c : ℝ) :
    |p-a| + |p-c| - |c-a| =
      2*(max 0 (p-max a c)+max 0 (-p-max (-a) (-c))) := by
  wlog h : a ≤ c generalizing a c
  · have H := this c a (le_of_not_ge h)
    rw [abs_sub_comm a c,max_comm c a,max_comm (-c) (-a)] at H
    linarith only [H]
  rw [max_eq_right h,max_eq_left (neg_le_neg h),abs_of_nonneg (sub_nonneg.mpr h)]
  rcases le_total p a with h₁ | h₁
  · rw [abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonpos (sub_nonpos.mpr (h₁.trans h)),
      max_eq_left (by linarith : p-c ≤ 0),max_eq_right (by linarith : 0 ≤ -p - -a)]
    ring
  · rcases le_total p c with h₂ | h₂
    · rw [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonpos (sub_nonpos.mpr h₂),
        max_eq_left (by linarith : p-c ≤ 0),max_eq_left (by linarith : -p - -a ≤ 0)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg (sub_nonneg.mpr h₂),
        max_eq_right (by linarith : 0 ≤ p-c),max_eq_left (by linarith : -p - -a ≤ 0)]
      ring

theorem perimeter_deficit {K B : Set ℂ} (hc : IsCompact K) (hb : IsCompact B)
    (hv : Convex ℝ B) (hn : B.Nonempty) (sub : B ⊆ K) :
    perimeter B/2 + sqrt ((perimeter B)^2/4+4*(hausdorffDist K B)^2) ≤ perimeter K := by
  let d := hausdorffDist K B
  have hd : 0 ≤ d := hausdorffDist_nonneg
  have hmono : perimeter B ≤ perimeter K := by
    exact intervalIntegral.integral_mono_on pi_pos.le ((width_cont hb).intervalIntegrable ..)
      ((width_cont hc).intervalIntegrable ..) fun θ _ => add_le_add
        (support_le_of_subset hc hb hn sub _) (support_le_of_subset hc hb hn sub _)
  have hL : 0 ≤ perimeter B := (mul_nonneg (by norm_num) diam_nonneg).trans
    (twice_diam_le_perimeter hb hn)
  by_cases hd0 : d = 0
  · change perimeter B/2 + sqrt ((perimeter B)^2/4+4*d^2) ≤ _
    rw [hd0]; simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    rw [show (perimeter B)^2/4 = (perimeter B/2)^2 by ring,Real.sqrt_sq (by positivity)]
    linarith
  have hpos := lt_of_le_of_ne hd (Ne.symm hd0)
  obtain ⟨p,hp,b,hb',he,he'⟩ := farthest hc hb hn sub
  have hnorm : ‖p-b‖=d := he.symm
  let u := d⁻¹ • (p-b)
  have hu : ‖u‖=1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos hpos,hnorm,hd0]
  have hdisp : p-b = d • u := by simp [u,smul_smul,hd0]
  have hsep (x) (hx : x ∈ B) : coord u (x-b) ≤ 0 := by
    have h := projection_normal hv hb' he' x hx
    rw [dot_comm, hdisp, map_smul] at h
    rw [dot_comm]; exact nonpos_of_mul_nonpos_right h hpos
  let v := turn u
  let f := fun x => coord v (x-b)
  have hf : Continuous f := (coord v).continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨l,hl,hmin⟩ := hb.exists_isMinOn hn hf.continuousOn
  obtain ⟨r,hr,hmax⟩ := hb.exists_isMaxOn hn hf.continuousOn
  have hbounds (x) (hx : x ∈ B) : f l ≤ f x ∧ f x ≤ f r :=
    ⟨isMinOn_iff.mp hmin x hx,isMaxOn_iff.mp hmax x hx⟩
  have hz : f b = 0 := by simp only [f,sub_self,map_zero]
  have h0 := hbounds b hb'
  rw [hz] at h0
  let A := b+f l • v
  let C := b+f r • v
  have hg (t : ℂ) := cap_gain hc hb hn sub hp hd hu hdisp h0.1 h0.2 hsep hbounds t
  have hneg (t x : ℂ) : coord (-t) x = -coord t x := by simp; ring
  let g := fun z θ => |coord (direction θ) z|
  have hpoint (θ) :
      g (p-A) θ + g (p-C) θ - g (C-A) θ ≤
        2*(width K (direction θ)-width B (direction θ)) := by
    let t := direction θ
    have hg' (w) : max 0 (coord w p-max (coord w A) (coord w C)) ≤
        support K w-support B w := hg w
    have h₁ := hg' t
    have h₂ := hg' (-t)
    simp only [hneg] at h₂
    change |coord t (p-A)| + |coord t (p-C)| - |coord t (C-A)| ≤
      2*((support K t+support K (-t))-(support B t+support B (-t)))
    rw [map_sub,map_sub,map_sub,abs_identity]
    linarith only [h₁,h₂]
  have hgint (z) : IntervalIntegrable (g z) volume 0 π := by
    change IntervalIntegrable (fun θ : ℝ => |cos θ*z.re+sin θ*z.im|) _ _ _
    exact (by fun_prop : Continuous _).intervalIntegrable ..
  have hint := intervalIntegral.integral_mono_on pi_pos.le
    (((hgint (p-A)).add (hgint (p-C))).sub (hgint (C-A)))
    ((continuous_const.mul ((width_cont hc).sub (width_cont hb))).intervalIntegrable ..) (fun θ _ => hpoint θ)
  rw [intervalIntegral.integral_sub ((hgint _).add (hgint _)) (hgint _),
    intervalIntegral.integral_add (hgint _) (hgint _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((width_cont hc).intervalIntegrable ..)
      ((width_cont hb).intervalIntegrable ..)] at hint
  change (∫ θ in (0 : ℝ)..π, |coord (direction θ) (p-A)|) +
    (∫ θ in (0 : ℝ)..π, |coord (direction θ) (p-C)|) -
    (∫ θ in (0 : ℝ)..π, |coord (direction θ) (C-A)|) ≤ 2*(perimeter K-perimeter B) at hint
  simp only [integral_projection] at hint
  let w := f r-f l
  have hw : 0 ≤ w := sub_nonneg.mpr (hbounds l hl).2
  have hCA : C-A = w • v := by dsimp only [C,A,w]; rw [sub_smul]; abel
  have hvn : ‖v‖=1 := (norm_turn u).trans hu
  have hbLen : ‖C-A‖=w := by rw [hCA,norm_smul,Real.norm_eq_abs,abs_of_nonneg hw,hvn,mul_one]
  have hproj : w = coord v (r-l) := by dsimp only [w,f]; simp only [map_sub]; ring
  have hwL : 2*w ≤ perimeter B := by
    rw [hproj]
    have h := (le_abs_self _).trans (coord_bound hvn (r-l))
    linarith only [h,twice_dist_le_perimeter hb hr hl,
      show dist r l = ‖r-l‖ from rfl]
  have hperp := dot_turn u
  have hOrtho (i j : ℝ) : ‖i • u+j • v‖^2 = i^2+j^2 := by
    rw [← coords_sq hu]
    simp only [map_add,map_smul,smul_eq_mul, show turn u = v from rfl,
      dot_self,hu,hvn, show coord u v=0 from hperp,show coord v u=0 by rw [dot_comm]; exact hperp]
    ring
  have hpa : p-A = d • u + (-(f l)) • v := by dsimp only [A]; rw [← hdisp,neg_smul]; abel
  have hpc : p-C = d • u + (-(f r)) • v := by dsimp only [C]; rw [← hdisp,neg_smul]; abel
  have hreflect : ‖d • u+f r • v‖ = ‖p-C‖ := by
    rw [hpc]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hOrtho,hOrtho,neg_sq]
  have hsum : ‖(2*d) • u+w • v‖ ≤ ‖p-A‖+‖p-C‖ := by
    rw [← hreflect,hpa]
    convert norm_add_le (d • u+(-(f l)) • v) (d • u+f r • v) using 2
    dsimp only [w]; rw [two_mul,add_smul,sub_smul,neg_smul]; abel
  have hupper : ‖(2*d) • u+w • v‖ ≤ perimeter K-perimeter B+w := by linarith only [hint,hbLen,hsum]
  have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hupper)).mpr hupper
  rw [hOrtho] at hsq
  have hmult := mul_le_mul_of_nonneg_right hwL (sub_nonneg.mpr hmono)
  change perimeter B/2+sqrt ((perimeter B)^2/4+4*d^2) ≤ _
  have hroot : sqrt ((perimeter B)^2/4+4*d^2) ≤ perimeter K-perimeter B/2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith only [hsq,hmult]⟩
  linarith

end OuterPolygon
