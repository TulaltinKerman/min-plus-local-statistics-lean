import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

namespace A1
variable {ι : Type*} [Fintype ι] [Nonempty ι]

abbrev Mat (ι : Type*) := ι → ι → ℚ

noncomputable def minOver {J : Type*} [Fintype J] [Nonempty J] (f : J → ℚ) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty f

theorem minOver_le {J : Type*} [Fintype J] [Nonempty J] (f : J → ℚ) (j : J) :
    minOver f ≤ f j := by
  unfold minOver
  exact Finset.inf'_le f (Finset.mem_univ j)

theorem le_minOver {J : Type*} [Fintype J] [Nonempty J] (f : J → ℚ) (v : ℚ)
    (h : ∀ j, v ≤ f j) : v ≤ minOver f := by
  unfold minOver
  apply Finset.le_inf'
  intro j _
  exact h j

theorem minOver_attained {J : Type*} [Fintype J] [Nonempty J] (f : J → ℚ) :
    ∃ j, minOver f = f j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact ⟨j, hj⟩

noncomputable def mpMul (X Y : Mat ι) : Mat ι :=
  fun i j => minOver (fun k : ι => X i k + Y k j)

noncomputable def freeMin (X : Mat ι) : ℚ :=
  minOver (fun p : ι × ι => X p.1 p.2)

theorem freeMin_le (X : Mat ι) (i j : ι) : freeMin X ≤ X i j :=
  minOver_le _ (i, j)

theorem le_freeMin (X : Mat ι) (v : ℚ) (h : ∀ i j, v ≤ X i j) :
    v ≤ freeMin X :=
  le_minOver _ v (fun p => h p.1 p.2)

theorem freeMin_attained (X : Mat ι) : ∃ i j, freeMin X = X i j := by
  obtain ⟨p,hp⟩ := minOver_attained (fun p : ι × ι => X p.1 p.2)
  exact ⟨p.1,p.2,hp⟩

theorem mpMul_le (X Y : Mat ι) (i j k : ι) :
    mpMul X Y i j ≤ X i k + Y k j :=
  minOver_le _ k

theorem le_mpMul (X Y : Mat ι) (i j : ι) (v : ℚ)
    (h : ∀ k, v ≤ X i k + Y k j) : v ≤ mpMul X Y i j :=
  le_minOver _ v h

theorem mpMul_attained (X Y : Mat ι) (i j : ι) :
    ∃ k, mpMul X Y i j = X i k + Y k j :=
  minOver_attained _

theorem mpMul_assoc (X Y Z : Mat ι) :
    mpMul (mpMul X Y) Z = mpMul X (mpMul Y Z) := by
  funext i j
  apply le_antisymm
  · obtain ⟨k,hk⟩ := mpMul_attained X (mpMul Y Z) i j
    obtain ⟨l,hl⟩ := mpMul_attained Y Z k j
    have h1 := mpMul_le (mpMul X Y) Z i j l
    have h2 := mpMul_le X Y i l k
    linarith
  · obtain ⟨l,hl⟩ := mpMul_attained (mpMul X Y) Z i j
    obtain ⟨k,hk⟩ := mpMul_attained X Y i l
    have h1 := mpMul_le X (mpMul Y Z) i j k
    have h2 := mpMul_le Y Z k j l
    linarith

/-- One-sided row/column oscillation bounds (all ordered index pairs). -/
def RowBound (X : Mat ι) (T : ℚ) : Prop :=
  ∀ i j k, X i j ≤ X i k + T

def ColBound (X : Mat ι) (R : ℚ) : Prop :=
  ∀ i j k, X i j ≤ X k j + R

theorem rowBound_mul (X Y : Mat ι) (T : ℚ) (h : RowBound Y T) :
    RowBound (mpMul X Y) T := by
  intro i j k
  obtain ⟨l,hl⟩ := mpMul_attained X Y i k
  have h1 := mpMul_le X Y i j l
  have h2 := h l j k
  linarith

theorem colBound_mul (X Y : Mat ι) (R : ℚ) (h : ColBound X R) :
    ColBound (mpMul X Y) R := by
  intro i j k
  obtain ⟨l,hl⟩ := mpMul_attained X Y k j
  have h1 := mpMul_le X Y i j l
  have h2 := h i l k
  linarith

theorem min_mul_lower (X Y : Mat ι) : freeMin X + freeMin Y ≤ freeMin (mpMul X Y) := by
  apply le_freeMin
  intro i j
  apply le_mpMul
  intro k
  linarith [freeMin_le X i k, freeMin_le Y k j]

theorem min_mul_upper_row (X Y : Mat ι) (T : ℚ) (h : RowBound X T) :
    freeMin (mpMul X Y) ≤ freeMin X + freeMin Y + T := by
  obtain ⟨i,k,hX⟩ := freeMin_attained X
  obtain ⟨l,j,hY⟩ := freeMin_attained Y
  have h1 := freeMin_le (mpMul X Y) i j
  have h2 := mpMul_le X Y i j l
  have h3 := h i l k
  linarith

theorem min_mul_upper_col (X Y : Mat ι) (R : ℚ) (h : ColBound Y R) :
    freeMin (mpMul X Y) ≤ freeMin X + freeMin Y + R := by
  obtain ⟨i,k,hX⟩ := freeMin_attained X
  obtain ⟨l,j,hY⟩ := freeMin_attained Y
  have h1 := freeMin_le (mpMul X Y) i j
  have h2 := mpMul_le X Y i j k
  have h3 := h k j l
  linarith

theorem min_mul_cut (X Y : Mat ι) (R T : ℚ) (hX : RowBound X T) (hY : ColBound Y R) :
    freeMin X + freeMin Y ≤ freeMin (mpMul X Y) ∧
    freeMin (mpMul X Y) ≤ freeMin X + freeMin Y + min R T := by
  constructor
  · exact min_mul_lower X Y
  · rcases le_total R T with h | h
    · rw [min_eq_left h]; exact min_mul_upper_col X Y R hY
    · rw [min_eq_right h]; exact min_mul_upper_row X Y T hX

/-- Optional matrix represents the empty word without adding infinite entries. -/
noncomputable def optMul : Option (Mat ι) → Option (Mat ι) → Option (Mat ι)
  | none, Y => Y
  | X, none => X
  | some X, some Y => some (mpMul X Y)

theorem optMul_assoc (X Y Z : Option (Mat ι)) :
    optMul (optMul X Y) Z = optMul X (optMul Y Z) := by
  cases X <;> cases Y <;> cases Z <;> simp [optMul, mpMul_assoc]

variable {A : Type*}
noncomputable def wordMat (M : A → Mat ι) : List A → Option (Mat ι)
  | [] => none
  | a :: as => optMul (some (M a)) (wordMat M as)

theorem wordMat_append (M : A → Mat ι) (u v : List A) :
    wordMat M (u ++ v) = optMul (wordMat M u) (wordMat M v) := by
  induction u with
  | nil => simp [wordMat, optMul]
  | cons a u ih =>
    simp only [List.cons_append, wordMat, ih]
    rw [optMul_assoc]

noncomputable def wordCost (M : A → Mat ι) (w : List A) : ℚ :=
  match wordMat M w with
  | none => 0
  | some X => freeMin X

theorem wordMat_bounds (M : A → Mat ι) (R T : ℚ)
    (hR : ∀ a, ColBound (M a) R) (hT : ∀ a, RowBound (M a) T) :
    ∀ w X, wordMat M w = some X → ColBound X R ∧ RowBound X T := by
  intro w
  induction w with
  | nil => intro X h; simp [wordMat] at h
  | cons a as ih =>
    intro X h
    cases hw : wordMat M as with
    | none =>
      simp [wordMat, hw, optMul] at h
      subst X
      exact ⟨hR a, hT a⟩
    | some Y =>
      simp [wordMat, hw, optMul] at h
      subst X
      exact ⟨colBound_mul (M a) Y R (hR a),
        rowBound_mul (M a) Y T (ih Y hw).2⟩

theorem wordCost_cut (M : A → Mat ι) (R T : ℚ)
    (hR0 : 0 ≤ R) (hT0 : 0 ≤ T)
    (hR : ∀ a, ColBound (M a) R) (hT : ∀ a, RowBound (M a) T) (u v : List A) :
    wordCost M u + wordCost M v ≤ wordCost M (u ++ v) ∧
    wordCost M (u ++ v) ≤ wordCost M u + wordCost M v + min R T := by
  have h0 : 0 ≤ min R T := le_min hR0 hT0
  cases hu : wordMat M u with
  | none =>
    cases hv : wordMat M v <;> simp [wordCost, wordMat_append, hu, hv, optMul, h0]
  | some X =>
    cases hv : wordMat M v with
    | none => simp [wordCost, wordMat_append, hu, hv, optMul, h0]
    | some Y =>
      simpa [wordCost, wordMat_append, hu, hv, optMul] using
        min_mul_cut X Y R T (wordMat_bounds M R T hR hT u X hu).2
          (wordMat_bounds M R T hR hT v Y hv).1

#print axioms mpMul_assoc
#print axioms min_mul_cut
#print axioms wordCost_cut

/-- Endpoint-weighted word cost, matching the manuscript, including the empty word. -/
noncomputable def endpointCost (M : A → Mat ι) (alpha beta : ι → ℚ) (w : List A) : ℚ :=
  match wordMat M w with
  | none => minOver (fun i : ι => alpha i + beta i)
  | some X => minOver (fun p : ι × ι => alpha p.1 + X p.1 p.2 + beta p.2)

/-- Equation (1): finite endpoints perturb free-end cost by a bounded interval. -/
theorem endpoint_cost_bounds (M : A → Mat ι) (alpha beta : ι → ℚ) (w : List A)
    (alo ahi blo bhi : ℚ)
    (ha : ∀ i, alo ≤ alpha i ∧ alpha i ≤ ahi)
    (hb : ∀ i, blo ≤ beta i ∧ beta i ≤ bhi) :
    alo + blo ≤ endpointCost M alpha beta w - wordCost M w ∧
    endpointCost M alpha beta w - wordCost M w ≤ ahi + bhi := by
  cases hw : wordMat M w with
  | none =>
    simp only [endpointCost, wordCost, hw, sub_zero]
    constructor
    · apply le_minOver
      intro i
      linarith [(ha i).1, (hb i).1]
    · obtain ⟨i, _⟩ := minOver_attained (fun i : ι => alpha i + beta i)
      linarith [minOver_le (fun i : ι => alpha i + beta i) i, (ha i).2, (hb i).2]
  | some X =>
    simp only [endpointCost, wordCost, hw]
    constructor
    · have hh : freeMin X + (alo+blo) ≤
        minOver (fun p : ι × ι => alpha p.1 + X p.1 p.2 + beta p.2) := by
        apply le_minOver; intro p
        linarith [freeMin_le X p.1 p.2, (ha p.1).1, (hb p.2).1]
      linarith
    · obtain ⟨i,j,hij⟩ := freeMin_attained X
      have hh := minOver_le (fun p : ι × ι => alpha p.1 + X p.1 p.2 + beta p.2) (i,j)
      linarith [(ha i).2, (hb j).2]

theorem minOver_add_const {J : Type*} [Fintype J] [Nonempty J] (f : J → ℚ) (a : ℚ) :
    minOver (fun j => f j + a) = minOver f + a := by
  apply le_antisymm
  · obtain ⟨j,hj⟩ := minOver_attained f
    have h := minOver_le (fun j => f j + a) j
    linarith
  · apply le_minOver; intro j
    linarith [minOver_le f j]

def shiftMat (X : Mat ι) (a : ℚ) : Mat ι := fun i j => X i j + a

theorem freeMin_shift (X : Mat ι) (a : ℚ) :
    freeMin (shiftMat X a) = freeMin X + a := by
  exact minOver_add_const _ _

theorem mpMul_shift (X Y : Mat ι) (a b : ℚ) :
    mpMul (shiftMat X a) (shiftMat Y b) = shiftMat (mpMul X Y) (a+b) := by
  funext i j
  unfold mpMul shiftMat
  have he : (fun k => X i k + a + (Y k j + b)) =
      (fun k => X i k + Y k j + (a+b)) := by
    funext k; ring
  rw [he, minOver_add_const]

noncomputable def normalize (X : Mat ι) : Mat ι := shiftMat X (-freeMin X)

theorem normalize_shift (X : Mat ι) (a : ℚ) :
    normalize (shiftMat X a) = normalize X := by
  funext i j
  unfold normalize
  rw [freeMin_shift]
  simp [shiftMat] <;> ring

theorem normalize_mul (X Y : Mat ι) :
    normalize (mpMul (normalize X) (normalize Y)) = normalize (mpMul X Y) := by
  unfold normalize
  -- Unfolding the outer normalization too is undesirable; restore it by change.
  change normalize (mpMul (shiftMat X (-freeMin X)) (shiftMat Y (-freeMin Y))) =
    normalize (mpMul X Y)
  rw [mpMul_shift, normalize_shift]

theorem normalized_nonneg (X : Mat ι) (i j : ι) : 0 ≤ normalize X i j := by
  unfold normalize shiftMat
  linarith [freeMin_le X i j]

theorem normalized_bound (X : Mat ι) (R T : ℚ)
    (hR : ColBound X R) (hT : RowBound X T) (i j : ι) :
    normalize X i j ≤ R + T := by
  obtain ⟨k,l,h⟩ := freeMin_attained X
  have h1 := hR i j k
  have h2 := hT k j l
  unfold normalize shiftMat
  linarith

/-- Rational grid preservation through min-plus products and normalization. -/
def OnGrid (q : ℤ) (x : ℚ) : Prop := ∃ z : ℤ, (q : ℚ) * x = (z : ℚ)

theorem onGrid_add (q : ℤ) {x y : ℚ} (hx : OnGrid q x) (hy : OnGrid q y) :
    OnGrid q (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a+b, ?_⟩
  push_cast
  rw [mul_add,ha,hb]

theorem onGrid_neg (q : ℤ) {x : ℚ} (hx : OnGrid q x) : OnGrid q (-x) := by
  obtain ⟨a,ha⟩ := hx
  refine ⟨-a, ?_⟩
  push_cast
  rw [mul_neg,ha]

theorem grid_mul (q : ℤ) (X Y : Mat ι)
    (hX : ∀ i j, OnGrid q (X i j)) (hY : ∀ i j, OnGrid q (Y i j)) :
    ∀ i j, OnGrid q (mpMul X Y i j) := by
  intro i j
  obtain ⟨k,hk⟩ := mpMul_attained X Y i j
  rw [hk]
  exact onGrid_add q (hX i k) (hY k j)

theorem grid_normalize (q : ℤ) (X : Mat ι) (hX : ∀ i j, OnGrid q (X i j)) :
    ∀ i j, OnGrid q (normalize X i j) := by
  intro i j
  obtain ⟨k,l,hkl⟩ := freeMin_attained X
  have hg : OnGrid q (freeMin X) := hkl ▸ hX k l
  exact onGrid_add q (hX i j) (onGrid_neg q hg)

#print axioms endpoint_cost_bounds
#print axioms normalize_mul
#print axioms normalized_bound
#print axioms grid_normalize

end A1
