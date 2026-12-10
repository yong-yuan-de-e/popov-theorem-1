import OuterPolygon.Tangents

open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace OuterPolygon

theorem wide_step {K : Set ℂ} (hc : IsCompact K) (hi : (interior K).Nonempty)
    (r : ℝ) : ∃ U ∈ Ioo (π/2) π, ∀ a, r < cornerError K a (a+U) := by
  obtain ⟨o,ho⟩ := hi
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall o).mp hc.isBounded
  have hRc : 0≤R := by have h := hR (interior_subset ho); simpa using h
  have hfn : Continuous (fun U : ℝ => (r+R)*cos (U/2)) := by fun_prop
  have he := hfn.continuousAt.eventually_lt continuousAt_const
    (show (r+R)*cos (π/2)<ρ/2 by rw [cos_pi_div_two,mul_zero]; linarith)
  have hleft : ∀ᶠ x : ℝ in 𝓝[<] π, x<π := self_mem_nhdsWithin
  have habove : ∀ᶠ x : ℝ in 𝓝[<] π, π/2<x := (eventually_gt_nhds (by linarith [pi_pos] : π/2<π)).filter_mono nhdsWithin_le_nhds
  obtain ⟨U,hU,hU',hUc⟩ := (habove.and (hleft.and (he.filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨U,⟨hU,hU'⟩,?_⟩
  intro a
  let T := tangentVertex K a (a+U)
  have hangle : a+U-a ∈ Ioo 0 π := ⟨by linarith [pi_pos],by linarith⟩
  have tangent := tangent_lines K hangle
  have lower (w : ℝ) : ρ/2 ≤ support K (direction w)-coord (direction w) o := by
    have hk : o+(ρ/2) • direction w ∈ K := by
      apply hball
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by linarith : 0<ρ/2),direction_unit,mul_one]
      linarith
    have hh := coord_le_support hc hk (direction w)
    rw [map_add,map_smul,dot_self,direction_unit] at hh
    change _ + (ρ/2)*(1:ℝ)^2 ≤ _ at hh
    linarith
  have hcoord (w : ℝ) (x : ℂ) : coord (direction a) x+coord (direction (a+w)) x =
      2*cos (w/2)*coord (direction (a+w/2)) x := by
    have H₁ : a = (a+w/2)-w/2 := by ring
    have H₂ : a+w = (a+w/2)+w/2 := by ring
    conv_lhs => lhs; rw [H₁]
    conv_lhs => rhs; rw [H₂]
    simp only [coord_apply,direction,cos_add,cos_sub,sin_add,sin_sub]; ring
  have hsum := hcoord U (T-o)
  simp only [map_sub] at hsum
  change coord (direction a) T-coord (direction a) o +
    (coord (direction (a+U)) T-coord (direction (a+U)) o) = _ at hsum
  rw [show coord (direction a) T = _ from tangent.1,show coord (direction (a+U)) T = _ from tangent.2] at hsum
  by_contra! hbad
  obtain ⟨k,hk,heq⟩ := hc.exists_infDist_eq_dist ⟨o,interior_subset ho⟩ T
  have hd : dist T k ≤ r := heq ▸ hbad
  have htk : ‖T-o‖ ≤ r+R := (dist_triangle T k o).trans (add_le_add hd (hR hk))
  have hmid := (le_abs_self _).trans (coord_bound (direction_unit (a+U/2)) (T-o))
  rw [map_sub] at hmid
  have hcos := cos_pos_of_mem_Ioo (show U/2 ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith⟩)
  nlinarith only [lower a,lower (a+U),hsum,hUc,
    mul_le_mul_of_nonneg_left (hmid.trans htk) hcos.le]

theorem threshold {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    {r U : ℝ} (hr : 0<r) (hU : U ∈ Ioo (π/2) π) (wide : ∀ a, r < cornerError K a (a+U))
    (a : ℝ) : ∃ b, a<b ∧ b<a+U ∧ cornerError K a b=r := by
  have h₀ : Continuous (fun t : ℝ => diam K*sin (t/2)) := by fun_prop
  have h₁ : Continuous (fun t : ℝ => 2*r*cos (t/2)) := by fun_prop
  have he := h₀.continuousAt.eventually_lt h₁.continuousAt
    (show diam K*sin (0/2)<2*r*cos (0/2) by simp; linarith)
  have hrgt : ∀ᶠ x : ℝ in 𝓝[>] 0, 0<x := self_mem_nhdsWithin
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] 0, x<U := (eventually_lt_nhds (by linarith [hU.1,pi_pos] : 0<U)).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz₀,hzU,hz⟩ := (hrgt.and (hlt.and (he.filter_mono nhdsWithin_le_nhds))).exists
  have small : cornerError K a (a+z)<r := by
    by_contra! hbad
    obtain ⟨x,hx,hx'⟩ := support_attained hc hn (direction a)
    obtain ⟨y,hy,hy'⟩ := support_attained hc hn (direction (a+z))
    have hangle : a+z-a ∈ Ioo 0 π := ⟨by linarith,by linarith [hU.2]⟩
    obtain ⟨C⟩ := corner_frame hc hangle hx hy hx' hy' (hr.trans_le hbad)
    have H := contact_chord hv hx hy hbad
      (show (a+z-a)/2 ∈ Ioo 0 (π/2) from ⟨by linarith,by linarith [hU.2]⟩) C
    rw [show a+z-a=z by ring,cot_eq_cos_div_sin,← mul_div_assoc] at H
    have sn := sin_pos_of_pos_of_lt_pi (by linarith : 0<z/2) (by linarith [hU.2,pi_pos])
    have H' := (div_le_iff₀ sn).1 (H.trans (dist_le_diam_of_mem hc.isBounded hx hy))
    linarith
  have cont := (continuous_infDist_pt K).comp_continuousOn (tangent_cont hc a)
  have H := intermediate_value_Icc (show a+z≤a+U by linarith)
    (cont.mono (show Icc (a+z) (a+U) ⊆ Ioo a (a+π) from fun x hx =>
      ⟨by linarith [hx.1],by linarith [hx.2,hU.2]⟩))
  obtain ⟨b,hb,heq⟩ := H ⟨small.le,(wide a).le⟩
  refine ⟨b,by linarith [hb.1],lt_of_le_of_ne hb.2 ?_,heq⟩
  rintro rfl; exact (wide a).ne' heq

/-- A partition of the normal circle into four arcs. Zero arcs in a good
partition simply repeat a halfplane. A bad partition has four genuine corners. -/
structure NormalPartition where
  node : Fin 5 → ℝ
  zero : node 0=0
  last : node 4=2*π
  step_nonneg : ∀ i : Fin 4, node i.castSucc ≤ node i.succ
  step_lt : ∀ i : Fin 4, node i.succ-node i.castSucc<π

def Good (K : Set ℂ) (r : ℝ) (p : NormalPartition) :=
  ∀ i : Fin 4, p.node i.castSucc < p.node i.succ → cornerError K (p.node i.castSucc) (p.node i.succ) ≤ r
def Bad (K : Set ℂ) (r : ℝ) (p : NormalPartition) :=
  ∀ i : Fin 4, p.node i.castSucc < p.node i.succ ∧ r ≤ cornerError K (p.node i.castSucc) (p.node i.succ)

theorem partition_dichotomy {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) {r : ℝ} (hr : 0<r) :
    (∃ p, Good K r p) ∨ (∃ p, Bad K r p) := by
  classical
  obtain ⟨U,hU,wide⟩ := wide_step hc hi r
  have hn := hi.mono interior_subset
  choose step hstep using threshold hc hv hn hr hU wide
  let g : Fin 5 → ℝ := ![0,step 0,step (step 0),step (step (step 0)),step (step (step (step 0)))]
  have hg (i : Fin 4) : g i.succ=step (g i.castSucc) := by fin_cases i <;> rfl
  have hlocal (i : Fin 4) : g i.castSucc < g i.succ ∧ g i.succ < g i.castSucc+U ∧
      cornerError K (g i.castSucc) (g i.succ)=r := hg i ▸ hstep _
  let T := 2*π
  by_cases hit : T ≤ g 4
  · let a := fun i => min (g i) T
    have mono (i : Fin 4) : a i.castSucc ≤ a i.succ := min_le_min_right _ (hlocal i).1.le
    have left (i : Fin 4) (h : a i.castSucc < a i.succ) : a i.castSucc=g i.castSucc := by
      have h' := h.trans_le (min_le_right ..)
      exact min_eq_left (lt_of_not_ge (fun hh => by rw [show a i.castSucc=T from min_eq_right hh] at h'; exact h'.false)).le
    have small (i : Fin 4) : a i.succ-a i.castSucc<π := by
      rcases (mono i).eq_or_lt with hh|hh
      · rw [hh,sub_self]; exact pi_pos
      · rw [left i hh]
        linarith [show a i.succ≤g i.succ from min_le_left ..,(hlocal i).2.1,hU.2]
    let p : NormalPartition := ⟨a,min_eq_left (by change 0≤2*π; positivity),
      min_eq_right hit,mono,small⟩
    left; refine ⟨p,?_⟩
    intro i hh
    change cornerError K (a i.castSucc) (a i.succ) ≤ r
    rw [left i hh]
    exact (error_mono hc hv hn (left i hh ▸ hh) (min_le_left ..)
      (by linarith [(hlocal i).2.1,hU.2])).trans_eq (hlocal i).2.2
  · let floorNode (i : Fin 5) := T - (4-(i.val:ℝ))*U
    let a := fun i => max (g i) (floorNode i)
    have rise (i : Fin 4) : floorNode i.succ=floorNode i.castSucc+U := by
      change T - (4-((i.val+1:ℕ):ℝ))*U = T-(4-(i.val:ℝ))*U+U
      push_cast; ring
    have span (i : Fin 4) : a i.succ ≤ a i.castSucc+U := by
      apply max_le
      · linarith [(hlocal i).2.1,show g i.castSucc ≤ a i.castSucc from le_max_left ..]
      · linarith [rise i,show floorNode i.castSucc ≤ a i.castSucc from le_max_right ..]
    have mono (i : Fin 4) : a i.castSucc < a i.succ := by
      apply max_lt
      · exact (hlocal i).1.trans_le (le_max_left ..)
      · have hf := rise i
        linarith [show floorNode i.succ ≤ a i.succ from le_max_right ..,hU.1,pi_pos]
    have p0 : a 0=0 := by
      apply max_eq_left
      norm_num [floorNode,g,T]
      linarith [hU.1]
    have p4 : a 4=2*π := by
      change max (g 4) (2*π-(4-4)*U) = _
      simp only [sub_self,zero_mul,sub_zero]; exact max_eq_right (le_of_not_ge hit)
    let p : NormalPartition := ⟨a,p0,p4,fun i => (mono i).le,
      fun i => by linarith [span i,hU.2]⟩
    right; refine ⟨p,?_⟩
    intro i
    refine ⟨mono i,?_⟩
    change r ≤ cornerError K (a i.castSucc) (a i.succ)
    by_cases hh : floorNode i.castSucc ≤ g i.castSucc
    · have he : a i.castSucc=g i.castSucc := max_eq_left hh
      rw [he,← (hlocal i).2.2]
      apply error_mono hc hv hn (hlocal i).1 (le_max_left ..)
      linarith [span i,he,hU.2]
    · have hL : a i.castSucc=floorNode i.castSucc := max_eq_right (le_of_not_ge hh)
      have hR : a i.succ=floorNode i.succ := max_eq_right (by linarith [(hlocal i).2.1,rise i])
      rw [hL,hR,rise]
      exact (wide _).le

end OuterPolygon
