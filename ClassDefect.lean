import MachinePeriod
import Defect

namespace A1
variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {A : Type*}

noncomputable def normOpt (x : Option (Mat ι)) : Option (Mat ι) := x.map normalize

theorem normalize_idem (X : Mat ι) : normalize (normalize X) = normalize X :=
  normalize_shift X (-freeMin X)

theorem normOpt_mul (X Y : Option (Mat ι)) :
    normOpt (optMul (normOpt X) (normOpt Y)) = normOpt (optMul X Y) := by
  cases X <;> cases Y <;> simp [optMul, normOpt,normalize_idem,normalize_mul]

theorem normWord_append (M : A → Mat ι) (u v : Word A) :
    normWord M (u++v) = normOpt (optMul (normWord M u) (normWord M v)) := by
  unfold normWord
  rw [wordMat_append]
  exact (normOpt_mul (wordMat M u) (wordMat M v)).symm

theorem normWord_append_congr (M : A → Mat ι) (u v u' v' : Word A)
    (hu : normWord M u = normWord M u') (hv : normWord M v = normWord M v') :
    normWord M (u++v)=normWord M (u'++v') := by rw [normWord_append,normWord_append,hu,hv]

theorem norm_left_increment (X Z : Mat ι) :
    freeMin (mpMul Z (normalize X)) = freeMin (mpMul Z X)-freeMin X := by
  have h := congrArg freeMin (mpMul_shift Z X 0 (-freeMin X))
  rw [shiftMat_zero] at h
  simp only [zero_add, freeMin_shift] at h
  simpa only [normalize,sub_eq_add_neg] using h

theorem equal_normWord_left_increment (M : A → Mat ι) (u v : Word A)
    (h : normWord M u = normWord M v) (t : Word A) :
    wordCost M (t++u)-wordCost M u =
      wordCost M (t++v)-wordCost M v := by
  cases hu : wordMat M u with
  | none =>
    cases hv : wordMat M v with
    | none => simp [wordCost, wordMat_append,hu,hv,optMul]
    | some Y => simp [normWord,hu,hv] at h
  | some X =>
    cases hv : wordMat M v with
    | none => simp [normWord,hu,hv] at h
    | some Y =>
      have hXY : normalize X=normalize Y := by simpa [normWord,hu,hv] using h
      cases ht : wordMat M t with
      | none => simp [wordCost,wordMat_append,hu,hv,ht,optMul]
      | some Z =>
        simp only [wordCost,wordMat_append,hu,hv,ht,optMul]
        rw [← norm_left_increment X Z,← norm_left_increment Y Z,hXY]

theorem sameClass_cost_add (M : A → Mat ι) (u v u' v' : Word A)
    (hu : normWord M u=normWord M u') (hv : normWord M v=normWord M v') :
    wordCost M (u++v)-wordCost M (u'++v') =
      (wordCost M u-wordCost M u')+(wordCost M v-wordCost M v') := by
  have h1 := equal_normWord_increment M u u' hu v
  have h2 := equal_normWord_left_increment M v v' hv u'
  linarith

theorem normWord_pow_congr (M : A → Mat ι) (u v : Word A)
    (h : normWord M u=normWord M v) (n : ℕ) :
    normWord M (powWord u n)=normWord M (powWord v n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [powWord_succ]
    exact normWord_append_congr M _ _ _ _ ih h

theorem sameClass_cost_pow (M : A → Mat ι) (u v : Word A)
    (h : normWord M u=normWord M v) (n : ℕ) :
    wordCost M (powWord u n)-wordCost M (powWord v n) =
      (n:ℚ)*(wordCost M u-wordCost M v) := by
  induction n with
  | zero => simp [wordCost,wordMat]
  | succ n ih =>
    simp only [powWord_succ]
    rw [sameClass_cost_add M _ _ _ _ (normWord_pow_congr M u v h n) h,ih]
    push_cast
    ring

/-- This definition carries the actual machine cut and the certified periodic function. -/
structure RationalMachine (A ι : Type) [Fintype ι] [Nonempty ι] where
  M : A → Mat ι
  q : ℤ
  q_pos : 0 < q
  R : ℚ
  T : ℚ
  R_nonneg : 0 ≤ R
  T_nonneg : 0 ≤ T
  col : ∀ a, ColBound (M a) R
  row : ∀ a, RowBound (M a) T
  grid : ∀ a i j, OnGrid q (M a i j)

noncomputable def RationalMachine.c {A : Type} (M : RationalMachine A ι) : CutCost A :=
  machineCutCost M.M M.R M.T M.R_nonneg M.T_nonneg M.col M.row

noncomputable def RationalMachine.period {A : Type} (M : RationalMachine A ι) :
    PeriodApprox M.c :=
  machinePeriod M.M M.q M.q_pos M.R M.T M.R_nonneg M.T_nonneg M.col M.row M.grid

theorem sameClass_period_diff {A : Type} (M : RationalMachine A ι) (u v : Word A)
    (h : normWord M.M u = normWord M.M v) :
    M.period.phi u - M.period.phi v = M.c.g u-M.c.g v := by
  apply le_antisymm
  · apply rational_le_of_linear_bound _ _ M.c.C
    intro n
    have h1 := (M.period.bounded u n).2
    have h2 := (M.period.bounded v n).1
    have hh := sameClass_cost_pow M.M u v h n
    change M.c.g (powWord u n)-M.c.g (powWord v n) = (n:ℚ)*(M.c.g u-M.c.g v) at hh
    linarith [show (n:ℚ)*(M.period.phi u-M.period.phi v) =
      (n:ℚ)*M.period.phi u-(n:ℚ)*M.period.phi v by ring]
  · apply rational_le_of_linear_bound _ _ M.c.C
    intro n
    have h1 := (M.period.bounded u n).1
    have h2 := (M.period.bounded v n).2
    have hh := sameClass_cost_pow M.M u v h n
    change M.c.g (powWord u n)-M.c.g (powWord v n) = (n:ℚ)*(M.c.g u-M.c.g v) at hh
    linarith [show (n:ℚ)*(M.period.phi u-M.period.phi v) =
      (n:ℚ)*M.period.phi u-(n:ℚ)*M.period.phi v by ring]

theorem defect_descends {A : Type} (M : RationalMachine A ι) (u v u' v' : Word A)
    (hu : normWord M.M u=normWord M.M u') (hv : normWord M.M v=normWord M.M v') :
    defect M.period u v = defect M.period u' v' := by
  have h1 := sameClass_period_diff M (u++v) (u'++v') (normWord_append_congr M.M u v u' v' hu hv)
  have h2 := sameClass_period_diff M u u' hu
  have h3 := sameClass_period_diff M v v' hv
  have h4 := sameClass_cost_add M.M u v u' v' hu hv
  change M.c.g (u++v)-M.c.g (u'++v') =
    (M.c.g u-M.c.g u')+(M.c.g v-M.c.g v') at h4
  unfold defect
  linarith

#print axioms normWord_append_congr
#print axioms sameClass_period_diff
#print axioms defect_descends
end A1
