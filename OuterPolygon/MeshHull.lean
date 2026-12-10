import OuterPolygon.ContactCycle
import OuterPolygon.CyclePerimeter
import OuterPolygon.Bound

open Set Metric Real
open scoped BigOperators
noncomputable section
namespace OuterPolygon

/-- A mesh with all corner errors at least r and one strictly greater
contains the side contacts of an inscribed polygon with perimeter above aₙr. -/
theorem mesh_contact_hull {n : ℕ} (hn : 4 ≤ n) {K : Set ℂ} (hc : IsCompact K)
    (hv : Convex ℝ K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r)
    (p : Mesh n) (bad : p.bad K r) (ng : ¬p.good K r) :
    ∃ B, Polygon n B ∧ B ⊆ K ∧ B.Nonempty ∧ popovDenom n*r < perimeter B := by
  classical
  letI : NeZero n := ⟨by omega⟩
  let a (i : Fin n) := p.atAngle i
  let z (i : Fin n) := p.atAngle (i.val+1)
  let θ (i : Fin n) := (z i-a i)/2
  let E (i : Fin n) := cornerError K (a i) (z i)
  have gap (i : Fin n) : z i-a i ∈ Ioo 0 π := ⟨sub_pos.mpr (bad i i.isLt).1,p.gap i i.isLt⟩
  have half (i) : θ i ∈ Ioo 0 (π/2) := by
    dsimp only [θ]; constructor <;> linarith [(gap i).1,(gap i).2]
  have next (i : Fin n) : direction (z i) = direction (a (i+1)) := by
    by_cases h : i.val+1<n
    · have v : (i+1 : Fin n).val = i.val+1 := by
        rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]
        exact Nat.mod_eq_of_lt h
      simp only [a,z,v]
    · have v : (i+1 : Fin n).val = 0 := by
        rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]
        rw [show i.val+1=n by have := i.isLt; omega,Nat.mod_self]
      have t : i.val+1=n := by have := i.isLt; omega
      simp only [a,z,v,t,p.start,p.finish]
      apply Complex.ext <;> simp [direction]
  choose b hb hs using fun i : Fin n => support_attained hc hne (direction (a i))
  have hs' (i) : support K (direction (z i)) = coord (direction (z i)) (b (i+1)) := by
    rw [next]; exact hs _
  have err (i : Fin n) : r ≤ E i := (bad i i.isLt).2
  choose β hβ edge pos using fun i : Fin n =>
    chord_normal hc (gap i) (hb i) (hb (i+1)) (hs i) (hs' i) (hr.trans_le (err i))
  obtain ⟨C,points,lengths⟩ := mesh_contact_cycle p b β hβ edge pos
  have mem (i) : C.point i ∈ K := points ▸ hb i
  have poly := C.region_polygon (by omega) hc hv mem
  refine ⟨C.region,poly,C.region_subset (by omega) hc hv mem,⟨_,C.contains 0⟩,?_⟩
  rw [C.perimeter_eq (by omega) (polygon_compact_convex poly).1,lengths]
  have sumθ : ∑ i, θ i=π := by
    change (∑ i : Fin n, (p.atAngle (i.val+1)-p.atAngle i.val)/2)=π
    rw [← Finset.sum_div,Fin.sum_univ_eq_sum_range (fun k => p.atAngle (k+1)-p.atAngle k),
      Finset.sum_range_sub,p.finish,p.start]; ring
  have jensen := sum_cot (by omega : 0<n) θ half sumθ
  have positive (i) : 0 < cot (θ i) := by
    rw [cot_eq_cos_div_sin]
    exact div_pos (cos_pos_of_mem_Ioo ⟨by linarith [(half i).1,pi_pos],(half i).2⟩)
      (sin_pos_of_pos_of_lt_pi (half i).1 (by linarith [(half i).2,pi_pos]))
  have chord (i) : 2*E i*cot (θ i) ≤ dist (b i) (b (i+1)) :=
    contact_chord hv (hb i) (hb _) (le_refl _) (half i)
      (corner_frame hc (gap i) (hb i) (hb _) (hs i) (hs' i) (hr.trans_le (err i))).some
  have strict : ∃ j, r < E j := by
    unfold Mesh.good at ng
    push_neg at ng
    obtain ⟨i,hi,_,herr⟩ := ng
    exact ⟨⟨i,hi⟩,herr⟩
  obtain ⟨j,hj⟩ := strict
  have tour := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun i => 2*r*cot (θ i)) (g := fun i => dist (b i) (b (i+1)))
    (fun i _ => (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (err i)
      (by norm_num : (0:ℝ) ≤ 2)) (positive i).le).trans (chord i))
    ⟨j,Finset.mem_univ _,(mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hj
      (by norm_num : (0:ℝ) < 2)) (positive j)).trans_le (chord j)⟩
  rw [← Finset.mul_sum] at tour
  unfold popovDenom
  nlinarith only [tour,mul_le_mul_of_nonneg_left jensen hr.le]

end OuterPolygon
