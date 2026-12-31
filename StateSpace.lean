import MinPlus
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Basic

namespace A1
open Set

/-- A bounded rational grid has finitely many points. -/
theorem finite_grid_interval (q : ℤ) (hq : 0 < q) (B : ℚ) :
    Set.Finite {x : ℚ | OnGrid q x ∧ 0 ≤ x ∧ x ≤ B} := by
  let N : ℤ := ⌈(q : ℚ) * B⌉
  let S : Finset ℚ := (Finset.Icc (0 : ℤ) N).image (fun z : ℤ => (z : ℚ) / (q : ℚ))
  refine S.finite_toSet.subset ?_
  intro x hx
  rcases hx with ⟨⟨z,hz⟩,hx0,hxB⟩
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have h0 : (0 : ℚ) ≤ (z : ℚ) := by rw [← hz]; positivity
  have hN : z ≤ N := by
    have h : (z : ℚ) ≤ (N : ℚ) := calc
      (z : ℚ) = (q : ℚ) * x := hz.symm
      _ ≤ (q : ℚ) * B := mul_le_mul_of_nonneg_left hxB hqQ.le
      _ ≤ (N : ℚ) := Int.le_ceil _
    exact_mod_cast h
  have hz0 : 0 ≤ z := by exact_mod_cast h0
  change x ∈ S
  refine Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ⟨hz0,hN⟩, ?_⟩
  apply (div_eq_iff (ne_of_gt hqQ)).2
  linarith [hz]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For fixed q, R, T, the possible normalized matrices lie in a finite product grid. -/
theorem finite_matrix_grid (q : ℤ) (hq : 0 < q) (B : ℚ) :
    Set.Finite {X : Mat ι | ∀ i j, OnGrid q (X i j) ∧ 0 ≤ X i j ∧ X i j ≤ B} := by
  let S : Set ℚ := {x | OnGrid q x ∧ 0 ≤ x ∧ x ≤ B}
  have hS : S.Finite := finite_grid_interval q hq B
  letI : Fintype S := hS.fintype
  let F : (ι → ι → S) → Mat ι := fun f i j => (f i j : ℚ)
  refine (Set.finite_range F).subset ?_
  intro X hX
  refine ⟨fun i j => ⟨X i j, hX i j⟩, ?_⟩
  rfl

theorem wordMat_grid {A : Type*} (M : A → Mat ι) (q : ℤ)
    (hM : ∀ a i j, OnGrid q (M a i j)) : ∀ w X,
    wordMat M w = some X → ∀ i j, OnGrid q (X i j) := by
  intro w
  induction w with
  | nil => intro X h; simp [wordMat] at h
  | cons a as ih =>
    intro X h
    cases hw : wordMat M as with
    | none =>
      simp [wordMat, hw, optMul] at h
      subst X
      exact hM a
    | some Y =>
      simp [wordMat, hw, optMul] at h
      subst X
      exact grid_mul q (M a) Y (hM a) (ih Y hw)

/-- Nonempty word products, normalized by subtracting their minimum entry. -/
def normalizedClasses {A : Type*} (M : A → Mat ι) : Set (Mat ι) :=
  {X | ∃ w Y, wordMat M w = some Y ∧ normalize Y = X}

/-- The manuscript's finite projective class argument (without cardinality estimate). -/
theorem finite_normalizedClasses {A : Type*} (M : A → Mat ι) (q : ℤ) (hq : 0 < q)
    (R T : ℚ) (hR : ∀ a, ColBound (M a) R) (hT : ∀ a, RowBound (M a) T)
    (hM : ∀ a i j, OnGrid q (M a i j)) :
    (normalizedClasses M).Finite := by
  refine (finite_matrix_grid (ι:=ι) q hq (R+T)).subset ?_
  intro X hX
  rcases hX with ⟨w,Y,hY,rfl⟩
  have hB := wordMat_bounds M R T hR hT w Y hY
  intro i j
  exact ⟨grid_normalize q Y (wordMat_grid M q hM w Y hY) i j,
    normalized_nonneg Y i j, normalized_bound Y R T hB.1 hB.2 i j⟩

#print axioms finite_grid_interval
#print axioms finite_matrix_grid
#print axioms finite_normalizedClasses
end A1
