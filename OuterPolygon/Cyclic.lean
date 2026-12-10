import OuterPolygon.Enclosure
import OuterPolygon.ContactHull
import OuterPolygon.Bound

open Set Metric Real
open scoped BigOperators
noncomputable section
namespace OuterPolygon

private theorem turn_orientation {a b c : ℂ} {x y α β : ℝ}
    (h₁ : b-a=x • turn (direction α)) (h₂ : c-b=y • turn (direction β))
    (hx : 0<x) (hy : 0<y) (h : β-α ∈ Ioo 0 π) : 0 < orient a b c := by
  have H : orient a b c = coord (turn (b-a)) (c-b) := by simp [orient,turn]; ring
  rw [H,h₁,h₂]
  have ident : coord (turn (x • turn (direction α))) (y • turn (direction β)) = x*y*sin (β-α) := by
    simp [direction,turn,Complex.real_smul,sin_sub]; ring
  rw [ident]; exact mul_pos (mul_pos hx hy) (sin_pos_of_pos_of_lt_pi h.1 h.2)

/-- A bad partition with one strictly bad corner forces a contact
quadrilateral of perimeter strictly larger than 8r. -/
theorem large_contact_hull {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    {r : ℝ} (hr : 0<r) (p : NormalPartition) (hbad : Bad K r p) (hgood : ¬Good K r p) :
    ∃ B, Polygon 4 B ∧ B ⊆ K ∧ B.Nonempty ∧ 8*r < perimeter B := by
  classical
  let a (i : Fin 4) := p.node i.castSucc
  let endA (i : Fin 4) := p.node i.succ
  let θ (i : Fin 4) := (endA i-a i)/2
  let T (i : Fin 4) := tangentVertex K (a i) (endA i)
  let E (i : Fin 4) := cornerError K (a i) (endA i)
  have hγ (i) : endA i-a i ∈ Ioo 0 π := ⟨sub_pos.mpr (hbad i).1,p.step_lt i⟩
  have hθ (i) : θ i ∈ Ioo 0 (π/2) := by
    dsimp only [θ]; constructor <;> linarith [(hγ i).1,(hγ i).2]
  choose b hb hb' using fun i : Fin 4 => support_attained hc hn (p.normal i)
  have next (i) : support K (direction (endA i))=coord (direction (endA i)) (b (i+1)) := by
    rw [show direction (endA i)=p.normal (i+1) from p.next_normal i]; exact hb' _
  have Epos (i) : 0<E i := hr.trans_le (hbad i).2
  have corners (i) := corner_frame hc (hγ i) (hb i) (hb (i+1)) (hb' i) (next i) (Epos i)
  choose R S hR hS hL hJ using fun i : Fin 4 =>
    contact_rays hc (hγ i) (hb i) (hb (i+1)) (hb' i) (next i)
  have L (i) : T i-b i=R i • turn (p.normal i) := hL i
  have J (i) : b (i+1)-T i=S i • turn (p.normal (i+1)) := p.next_normal i ▸ hJ i
  have outside (i) : T i ∉ K := fun hh => (not_le_of_gt (Epos i))
    ((infDist_le_dist_of_mem hh).trans (le_of_eq (dist_self _)))
  have rp (i) : 0<R i := (hR i).lt_of_ne (fun hh => by
    have H := L i; rw [← hh,zero_smul,sub_eq_zero] at H; exact outside i (H ▸ hb i))
  have sp (i) : 0<S i := (hS i).lt_of_ne (fun hh => by
    have H := J i; rw [← hh,zero_smul,sub_eq_zero] at H; exact outside i (H ▸ hb _))
  let len (i : Fin 4) := S i+R (i+1)
  have lenpos (i) : 0<len i := add_pos (sp _) (rp _)
  have edge (i) : T (i+1)-T i = len i • turn (p.normal (i+1)) := by
    dsimp only [len]; rw [add_smul,← L,← J]; abel
  have turns (i : Fin 4) : 0<orient (T i) (T (i+1)) (T ((i+1)+1)) := by
    apply turn_orientation (α := a (i+1)) (β := endA (i+1)) (edge i) _ (lenpos _) (lenpos (i+1)) (hγ _)
    rw [show direction (endA (i+1)) = p.normal ((i+1)+1) from p.next_normal _]; exact edge _
  let f (i : Fin 4) := S i/len i
  have hf (i) : f i ∈ Ioo 0 1 := ⟨div_pos (sp i) (lenpos i),
    (div_lt_one (lenpos i)).2 (lt_add_of_pos_right _ (rp _))⟩
  have bmix (i) : b (i+1)=mix (T i) (T (i+1)) (f i) := by
    have H : f i*len i = S i := div_mul_cancel₀ _ (lenpos i).ne'
    calc
      _ = T i+S i • turn (p.normal (i+1)) := by rw [← J]; abel
      _ = T i+f i • (T (i+1)-T i) := by rw [edge,smul_smul,H]
      _ = _ := by simp only [mix,sub_smul,one_smul,smul_sub]; abel
  have triple (i : Fin 4) : 0 < orient (b (i+1)) (b ((i+1)+1)) (b (((i+1)+1)+1)) := by
    have cycle (j : Fin 4) : (((j+1)+1)+1)+1=j := by fin_cases j <;> rfl
    rw [bmix i,bmix (i+1),bmix ((i+1)+1)]
    apply orient_three_contacts (hf _) (hf _) (hf _) (turns i) (turns (i+1))
    · simpa only [cycle] using turns ((i+1)+1)
    · simpa only [cycle] using turns (((i+1)+1)+1)
  have ccw (i : Fin 4) : 0 < orient (b i) (b (i+1)) (b (i+2)) := by
    fin_cases i
    · exact triple 3
    · exact triple 0
    · exact triple 1
    · exact triple 2
  obtain ⟨B,hp,hsub,hbB,hdiag⟩ := hull_four hc hv b hb ccw
  have Hlen := tour_le_perimeter (polygon_compact_convex hp).1 b hbB hdiag
  have sumθ : ∑ i, θ i=π := by
    rw [Fin.sum_univ_four]
    change (p.node 1-p.node 0)/2+(p.node 2-p.node 1)/2+(p.node 3-p.node 2)/2+(p.node 4-p.node 3)/2=π
    rw [p.zero,p.last]; ring
  have hsum := sum_cot (by decide : 0<4) θ hθ sumθ
  have hcot : cot (π/4)=1 := by rw [cot_eq_cos_div_sin,cos_pi_div_four,sin_pi_div_four,div_self (by positivity)]
  norm_num only [Nat.cast_ofNat,hcot,mul_one] at hsum
  have hco (i) : 0<cot (θ i) := by
    rw [cot_eq_cos_div_sin]
    exact div_pos (cos_pos_of_mem_Ioo ⟨by linarith [(hθ i).1,pi_pos],(hθ i).2⟩)
      (sin_pos_of_pos_of_lt_pi (hθ i).1 (by linarith [(hθ i).2,pi_pos]))
  have hch (i) : 2*E i*cot (θ i) ≤ dist (b i) (b (i+1)) :=
    contact_chord hv (hb i) (hb _) (le_refl _) (hθ i) (corners i).some
  have hstrict : ∃ i, r<E i := by
    by_contra! hh; exact hgood (fun i _ => hh i)
  obtain ⟨j,hj⟩ := hstrict
  have hlt := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun i => 2*r*cot (θ i)) (g := fun i => dist (b i) (b (i+1)))
    (fun i _ => (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbad i).2 (by norm_num : (0:ℝ)≤2))
      (hco i).le).trans (hch i))
    ⟨j,Finset.mem_univ _,(mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hj (by norm_num : (0:ℝ)<2))
      (hco j)).trans_le (hch j)⟩
  rw [← Finset.mul_sum] at hlt
  refine ⟨B,hp,hsub,⟨_,hbB 0⟩,?_⟩
  nlinarith only [hlt,Hlen,mul_le_mul_of_nonneg_left hsum hr.le]

end OuterPolygon
