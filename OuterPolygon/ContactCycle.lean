import OuterPolygon.Rotating

open Set Metric Real
noncomputable section
namespace OuterPolygon

/-- The normal of a contact chord lies strictly between the two support normals. -/
theorem chord_normal {K : Set ℂ} (hc : IsCompact K) {a b : ℝ} (h : b-a ∈ Ioo 0 π)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (ha : support K (direction a) = coord (direction a) x)
    (hb : support K (direction b) = coord (direction b) y) (he : 0 < cornerError K a b) :
    ∃ β ∈ Ioo a b, y-x = dist x y • turn (direction β) ∧ 0 < dist x y := by
  obtain ⟨R,S,hR,hS,hL,hJ⟩ := contact_rays hc h hx hy ha hb
  have outside : tangentVertex K a b ∉ K := fun ht => (not_le_of_gt he)
    ((infDist_le_dist_of_mem ht).trans (le_of_eq (dist_self _)))
  have rp : 0 < R := hR.lt_of_ne (fun eq => by
    rw [← eq,zero_smul,sub_eq_zero] at hL; exact outside (hL ▸ hx))
  have sp : 0 < S := hS.lt_of_ne (fun eq => by
    rw [← eq,zero_smul,sub_eq_zero] at hJ; exact outside (hJ ▸ hy))
  let f (t : ℝ) := coord (direction t) (y-x)
  have splitChord : y-x = R • turn (direction a) + S • turn (direction b) := by
    rw [← hL,← hJ]; abel
  have value (t) : f t = R*sin (t-a) + S*sin (t-b) := by
    dsimp only [f]; rw [splitChord,map_add,map_smul,map_smul,dot_dir_turn,dot_dir_turn]; rfl
  have sn := sin_pos_of_pos_of_lt_pi h.1 h.2
  have low : f a < 0 := by
    rw [value,sub_self,sin_zero,mul_zero,zero_add,show a-b = -(b-a) by ring,sin_neg]
    exact mul_neg_of_pos_of_neg sp (neg_neg_of_pos sn)
  have high : 0 < f b := by
    rw [value,sub_self,sin_zero,mul_zero,add_zero]; exact mul_pos rp sn
  have cont : Continuous f := by
    change Continuous (fun t : ℝ => cos t*(y-x).re + sin t*(y-x).im)
    fun_prop
  obtain ⟨β,hβ,hroot⟩ := intermediate_value_Ioo (sub_pos.mp h.1).le cont.continuousOn
    (show (0:ℝ) ∈ Ioo (f a) (f b) from ⟨low,high⟩)
  change coord (direction β) (y-x) = 0 at hroot
  let l := coord (turn (direction β)) (y-x)
  have hedge : y-x = l • turn (direction β) := by
    simpa only [hroot,zero_smul,zero_add] using expand_frame (direction_unit β) (y-x)
  have v : f b = l*sin (b-β) := by dsimp only [f]; rw [hedge,map_smul,dot_dir_turn]; rfl
  have lp := pos_of_mul_pos_left (v ▸ high)
    (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hβ.2.le) (by linarith [h.2,hβ.1]))
  have len : dist x y = l := by
    rw [dist_comm,dist_eq_norm,hedge,norm_smul,Real.norm_eq_abs,abs_of_pos lp,
      norm_turn,direction_unit,mul_one]
  exact ⟨β,hβ,len ▸ hedge,len ▸ lp⟩

/-- Lift the finite list of chord normals to a strictly increasing periodic turn. -/
theorem mesh_contact_cycle {n : ℕ} [NeZero n] (p : Mesh n) (b : Fin n → ℂ)
    (β : Fin n → ℝ) (hβ : ∀ i : Fin n, β i ∈ Ioo (p.atAngle i) (p.atAngle (i.val+1)))
    (edge : ∀ i, b (i+1)-b i = dist (b i) (b (i+1)) • turn (direction (β i)))
    (pos : ∀ i, 0 < dist (b i) (b (i+1))) :
    ∃ C : RotatingCycle n, C.point = b ∧ C.length = fun i => dist (b i) (b (i+1)) := by
  have hn := NeZero.pos n
  let A (k : ℕ) := β (↑k) + (k/n : ℕ) • (2*π)
  have periodic (k : ℕ) : A (k+n) = A k + 2*π := by
    simp [A,Nat.add_div_right _ hn,add_nsmul,add_assoc,add_mul]
  have first (k : ℕ) (hk : k<n) : A k = β ⟨k,hk⟩ := by
    simp [A,Nat.div_eq_of_lt hk]
    exact congrArg β (Fin.ext (Nat.mod_eq_of_lt hk))
  have rising (k : ℕ) : A k < A (k+1) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k<n
      · rw [first k hk]
        by_cases hs : k+1<n
        · rw [first _ hs]; exact (hβ ⟨k,hk⟩).2.trans (hβ ⟨k+1,hs⟩).1
        · have endEq : k+1=n := by omega
          have wrap := periodic 0
          simp only [zero_add] at wrap
          rw [endEq,wrap,first 0 hn]
          have left := (hβ ⟨k,hk⟩).2
          change β _ < p.atAngle (k+1) at left
          rw [endEq,p.finish] at left
          have right := (hβ ⟨0,hn⟩).1
          change p.atAngle 0 < β _ at right
          rw [p.start] at right; linarith
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hk)
        rw [Nat.add_comm n j, periodic,show j+n+1=j+1+n by omega,periodic]
        exact add_lt_add_right (ih j (by omega)) _
  refine ⟨⟨b,A,_,pos,strictMono_nat_of_lt_succ rising,periodic,?_⟩,rfl,rfl⟩
  intro k
  have same : direction (A k) = direction (β (↑k)) := by
    apply Complex.ext
    · exact (cos_periodic.nsmul (k/n)) _
    · exact (sin_periodic.nsmul (k/n)) _
  rw [same,Nat.cast_add,Nat.cast_one]
  exact edge _

end OuterPolygon
