import StateSpace
import Residual

namespace A1
variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {A : Type*}

noncomputable def machineCutCost (M : A → Mat ι) (R T : ℚ)
    (hR0 : 0 ≤ R) (hT0 : 0 ≤ T)
    (hR : ∀ a, ColBound (M a) R) (hT : ∀ a, RowBound (M a) T) : CutCost A where
  g := wordCost M
  C := min R T
  C_nonneg := le_min hR0 hT0
  empty := rfl
  lo := fun u v => (wordCost_cut M R T hR0 hT0 hR hT u v).1
  hi := fun u v => (wordCost_cut M R T hR0 hT0 hR hT u v).2

noncomputable def normWord (M : A → Mat ι) (w : Word A) : Option (Mat ι) :=
  (wordMat M w).map normalize

theorem finite_normWord_range (M : A → Mat ι) (q : ℤ) (hq : 0 < q)
    (R T : ℚ) (hR : ∀ a, ColBound (M a) R) (hT : ∀ a, RowBound (M a) T)
    (hM : ∀ a i j, OnGrid q (M a i j)) :
    (Set.range (normWord M)).Finite := by
  have hs := finite_normalizedClasses M q hq R T hR hT hM
  have hfinite : ({none} ∪ Option.some '' normalizedClasses M : Set (Option (Mat ι))).Finite :=
    (Set.finite_singleton _).union (hs.image Option.some)
  refine hfinite.subset ?_
  rintro o ⟨w,rfl⟩
  cases hw : wordMat M w with
  | none => simp [normWord, hw]
  | some X =>
    apply Or.inr
    refine ⟨normalize X, ⟨w,X,hw,rfl⟩, ?_⟩
    simp [normWord, hw]

theorem shiftMat_zero (X : Mat ι) : shiftMat X 0 = X := by
  funext i j; simp [shiftMat]

theorem norm_increment (X Z : Mat ι) :
    freeMin (mpMul (normalize X) Z) = freeMin (mpMul X Z) - freeMin X := by
  have h := congrArg freeMin (mpMul_shift X Z (-freeMin X) 0)
  rw [shiftMat_zero] at h
  simp only [add_zero, freeMin_shift] at h
  simpa only [normalize, sub_eq_add_neg] using h

theorem equal_normWord_increment (M : A → Mat ι) (u v : Word A)
    (h : normWord M u = normWord M v) (t : Word A) :
    wordCost M (u++t) - wordCost M u =
      wordCost M (v++t) - wordCost M v := by
  cases hu : wordMat M u with
  | none =>
    cases hv : wordMat M v with
    | none => simp [wordCost, wordMat_append, hu, hv, optMul]
    | some Y => simp [normWord, hu, hv] at h
  | some X =>
    cases hv : wordMat M v with
    | none => simp [normWord, hu, hv] at h
    | some Y =>
      have hXY : normalize X = normalize Y := by simpa [normWord, hu, hv] using h
      cases ht : wordMat M t with
      | none => simp [wordCost, wordMat_append, hu, hv, ht, optMul]
      | some Z =>
        simp only [wordCost, wordMat_append, hu, hv, ht, optMul]
        rw [← norm_increment X Z, ← norm_increment Y Z, hXY]

noncomputable def machineResidual (M : A → Mat ι) (q : ℤ) (hq : 0 < q)
    (R T : ℚ) (hR0 : 0 ≤ R) (hT0 : 0 ≤ T)
    (hR : ∀ a, ColBound (M a) R) (hT : ∀ a, RowBound (M a) T)
    (hM : ∀ a i j, OnGrid q (M a i j)) :
    FiniteResidual (machineCutCost M R T hR0 hT0 hR hT) where
  S := Set.range (normWord M)
  finiteS := finite_normWord_range M q hq R T hR hT hM
  cls := fun w => ⟨normWord M w, ⟨w,rfl⟩⟩
  inc := by
    intro u v h t
    exact equal_normWord_increment M u v (congrArg Subtype.val h) t

/-- Existence of the periodic cost approximation for the actual finite rational machine. -/
noncomputable def machinePeriod (M : A → Mat ι) (q : ℤ) (hq : 0 < q)
    (R T : ℚ) (hR0 : 0 ≤ R) (hT0 : 0 ≤ T)
    (hR : ∀ a, ColBound (M a) R) (hT : ∀ a, RowBound (M a) T)
    (hM : ∀ a i j, OnGrid q (M a i j)) :
    PeriodApprox (machineCutCost M R T hR0 hT0 hR hT) :=
  periodApproxOfFinite (machineResidual M q hq R T hR0 hT0 hR hT hM)

#print axioms finite_normWord_range
#print axioms equal_normWord_increment
#print axioms machinePeriod
end A1
