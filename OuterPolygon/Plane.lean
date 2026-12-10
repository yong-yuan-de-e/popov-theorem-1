import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

open Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace OuterPolygon

/-- The complex plane has its usual Euclidean metric. -/
def coord (u : ℂ) : ℂ →L[ℝ] ℝ := u.re • Complex.reCLM + u.im • Complex.imCLM
def turn (u : ℂ) : ℂ := ⟨-u.im, u.re⟩

@[simp] theorem coord_apply (u z : ℂ) : coord u z = u.re*z.re + u.im*z.im := rfl
theorem norm_sq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring
theorem coords_sq {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    (coord u z)^2 + (coord (turn u) z)^2 = ‖z‖^2 := by
  have h := norm_sq u
  rw [hu] at h
  simp only [coord_apply, turn, norm_sq]
  linear_combination -(z.re^2+z.im^2) * h

theorem coord_bound {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) : |coord u z| ≤ ‖z‖ := by
  have h := coords_sq hu z
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (coord (turn u) z), norm_nonneg z,
    sq_nonneg (‖z‖ + coord u z), sq_nonneg (‖z‖ - coord u z)]

theorem norm_turn (u : ℂ) : ‖turn u‖ = ‖u‖ := by
  have h : ‖turn u‖^2 = ‖u‖^2 := by simp only [norm_sq, turn]; ring
  nlinarith [norm_nonneg (turn u), norm_nonneg u]

def cell {n : ℕ} (a : Fin n → ℂ) (c : Fin n → ℝ) : Set ℂ :=
  {x | ∀ i, coord (a i) x ≤ c i}

/-- Bounded intersection of at most n closed halfplanes. Repeated inequalities are allowed. -/
def Polygon (n : ℕ) (Q : Set ℂ) : Prop :=
  Bornology.IsBounded Q ∧ ∃ (a : Fin n → ℂ) (c : Fin n → ℝ),
    (∀ i, ‖a i‖ = 1) ∧ Q = cell a c

theorem cell_closed {n} (a : Fin n → ℂ) (c : Fin n → ℝ) : IsClosed (cell a c) := by
  unfold cell
  simp only [setOf_forall]
  exact isClosed_iInter fun i => isClosed_le (coord (a i)).continuous continuous_const

theorem cell_convex {n} (a : Fin n → ℂ) (c : Fin n → ℝ) : Convex ℝ (cell a c) := by
  intro x hx y hy t s ht hs hsum i
  change coord (a i) (t • x + s • y) ≤ c i
  simp only [map_add, map_smul, smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_left (hx i) ht,
    mul_le_mul_of_nonneg_left (hy i) hs, congrArg (fun w => w * c i) hsum]

def LowerBound (n : ℕ) (K : Set ℂ) (e : ℝ) : Prop :=
  ∀ Q, Polygon n Q → K ⊆ Q → e ≤ hausdorffDist K Q

theorem polygon_mono {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) {Q} (h : Polygon n Q) :
    Polygon m Q := by
  obtain ⟨hb,a,c,ha,rfl⟩ := h
  let f (i : Fin m) : Fin n := if h : i.val < n then ⟨i,h⟩ else ⟨0,hn⟩
  refine ⟨hb,a ∘ f,c ∘ f,fun i => ha _,?_⟩
  ext x
  constructor
  · exact fun h i => h (f i)
  · intro h i
    simpa [f, Function.comp_def, i.isLt] using h (i.castLE hnm)

theorem near_of_hausdorff {K B : Set ℂ} (hK : IsCompact K) (hB : IsCompact B)
    (hne : B.Nonempty) {x : ℂ} (hx : x ∈ K) :
    ∃ b ∈ B, dist x b ≤ hausdorffDist K B := by
  obtain ⟨b,hb,heq⟩ := hB.exists_infDist_eq_dist hne x
  exact ⟨b,hb,heq ▸ infDist_le_hausdorffDist_of_mem hx
    (hausdorffEdist_ne_top_of_nonempty_of_bounded ⟨x,hx⟩ hne hK.isBounded hB.isBounded)⟩

/-- A box whose horizontal projection agrees with that of K has error at most
the vertical width. The four inequalities below are actual Euclidean halfplanes. -/
theorem rectangle {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    {u : ℂ} (hu : ‖u‖ = 1) {lo hi : ℝ}
    (hs : ∀ x ∈ K, lo ≤ coord (turn u) x ∧ coord (turn u) x ≤ hi) :
    ∃ Q, Polygon 4 Q ∧ K ⊆ Q ∧ hausdorffDist K Q ≤ hi-lo := by
  classical
  obtain ⟨l,hl,hmin⟩ := hc.exists_isMinOn hn (coord u).continuous.continuousOn
  obtain ⟨r,hr,hmax⟩ := hc.exists_isMaxOn hn (coord u).continuous.continuousOn
  let a : Fin 4 → ℂ := ![u,-u,turn u,-turn u]
  let c : Fin 4 → ℝ := ![coord u r,-coord u l,hi,-lo]
  have negcoord (v x : ℂ) : coord (-v) x = -coord v x := by simp; ring
  have hbox (x : ℂ) : x ∈ cell a c ↔
      coord u l ≤ coord u x ∧ coord u x ≤ coord u r ∧
      lo ≤ coord (turn u) x ∧ coord (turn u) x ≤ hi := by
    change (∀ i, coord (a i) x ≤ c i) ↔ _
    simp [a,c,Fin.forall_fin_succ,negcoord]
    constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hsub : K ⊆ cell a c := fun x hx =>
    (hbox x).2 ⟨isMinOn_iff.mp hmin x hx,isMaxOn_iff.mp hmax x hx,hs x hx⟩
  have hw : 0 ≤ hi-lo := by have h := hs l hl; linarith [h.1,h.2]
  have near (x : ℂ) (hx : x ∈ cell a c) : ∃ y ∈ K, dist x y ≤ hi-lo := by
    obtain ⟨hx₁,hx₂,hx₃,hx₄⟩ := (hbox x).1 hx
    have hconn := (hv.linear_image (coord u).toLinearMap).isPreconnected
    obtain ⟨y,hy,heq⟩ := hconn.Icc_subset ⟨l,hl,rfl⟩ ⟨r,hr,rfl⟩ ⟨hx₁,hx₂⟩
    change coord u y = coord u x at heq
    have hdiff : coord u (x-y) = 0 := by rw [map_sub,heq,sub_self]
    have hd := coords_sq hu (x-y)
    rw [hdiff,zero_pow (by decide : 2 ≠ 0),zero_add,map_sub] at hd
    have he : ‖x-y‖ = |coord (turn u) x - coord (turn u) y| := by
      rw [← Real.sqrt_sq (norm_nonneg (x-y)), ← hd,Real.sqrt_sq_eq_abs]
    refine ⟨y,hy,?_⟩
    rw [dist_eq_norm,he,abs_le]
    have h := hs y hy
    constructor <;> linarith [h.1,h.2]
  have hb : Bornology.IsBounded (cell a c) := by
    apply (hc.isBounded.cthickening (δ := hi-lo)).subset
    intro x hx
    obtain ⟨y,hy,hd⟩ := near x hx
    exact mem_cthickening_of_dist_le x y _ _ hy hd
  refine ⟨cell a c,⟨hb,a,c,?_,rfl⟩,hsub,hausdorffDist_le_of_mem_dist hw ?_ near⟩
  · intro i
    fin_cases i <;> simp [a, hu, norm_turn]
  · exact fun x hx => ⟨x,hsub hx, by simpa using hw⟩

end OuterPolygon
