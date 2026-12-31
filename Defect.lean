import Witness

namespace A1
variable {A : Type*}

def defect {c : CutCost A} (p : PeriodApprox c) (t u : Word A) : ℚ :=
  p.phi (t++u) - p.phi t - p.phi u

theorem loop_gap {c : CutCost A} (p : PeriodApprox c) (f : Word A → ℚ) (E : ℚ)
    (hEnd : ∀ w, |f w - c.g w| ≤ E) (b t u : Word A) (r : ℕ) :
    |f (b++powWord (t++u) r) - f (b++(powWord t r++powWord u r)) -
      (r : ℚ)*defect p t u| ≤ 3*c.C+2*E := by
  have h1 := abs_le.mp (hEnd (b++powWord (t++u) r))
  have h2 := abs_le.mp (hEnd (b++(powWord t r++powWord u r)))
  have h3 := p.bounded (t++u) r
  have h4 := p.bounded t r
  have h5 := p.bounded u r
  have h6 := c.lo b (powWord (t++u) r)
  have h7 := c.hi b (powWord (t++u) r)
  have h8 := c.lo b (powWord t r++powWord u r)
  have h9 := c.hi b (powWord t r++powWord u r)
  have h10 := c.lo (powWord t r) (powWord u r)
  have h11 := c.hi (powWord t r) (powWord u r)
  rw [abs_le]
  unfold defect
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,
    show (r:ℚ)*(p.phi (t++u)-p.phi t-p.phi u) =
      (r:ℚ)*p.phi (t++u)-(r:ℚ)*p.phi t-(r:ℚ)*p.phi u by ring]

theorem loop_abs_gap {c : CutCost A} (p : PeriodApprox c) (f : Word A → ℚ) (E : ℚ)
    (hEnd : ∀ w, |f w - c.g w| ≤ E) (b t u : Word A) (r : ℕ) :
    (r : ℚ)*|defect p t u|-(3*c.C+2*E) ≤
      |f (b++powWord (t++u) r) - f (b++(powWord t r++powWord u r))| := by
  have h := loop_gap p f E hEnd b t u r
  let x := f (b++powWord (t++u) r) - f (b++(powWord t r++powWord u r))
  change |x-(r:ℚ)*defect p t u| ≤ 3*c.C+2*E at h
  have he := abs_sub_le ((r:ℚ)*defect p t u) x 0
  rw [sub_zero, sub_zero, abs_sub_comm ((r:ℚ)*defect p t u) x] at he
  rw [abs_mul, Nat.abs_cast] at he
  change (r:ℚ)*|defect p t u|-(3*c.C+2*E) ≤ |x|
  linarith

theorem witness_length (b t u : Word A) (r : ℕ) :
    (b++powWord (t++u) r).length =
      (b++(powWord t r++powWord u r)).length := by
  simp [Nat.mul_add]

/-- Any nonzero same-suffix defect yields equal-count words with an
unbounded absolute cost gap. This is the algebraic obstruction in Lemma 1. -/
theorem nonzero_defect_unbounded [DecidableEq A] {c : CutCost A}
    (period : PeriodApprox c) (f : Word A → ℚ) (E : ℚ)
    (hEnd : ∀ w, |f w - c.g w| ≤ E)
    (p t u : Word A) (ht : EndsIn p t) (hu : EndsIn p u)
    (hne : defect period t u ≠ 0) (B : ℚ) :
    ∃ U V : Word A, U.length=V.length ∧
      (∀ m ≤ p.length, ∀ z : Word A, (windowList m U).count z = (windowList m V).count z) ∧
      B < |f U-f V| := by
  have hpos : 0 < |defect period t u| := abs_pos.mpr hne
  obtain ⟨r,hr⟩ := exists_nat_gt ((B+3*c.C+2*E)/|defect period t u|)
  have hm := (div_lt_iff₀ hpos).mp hr
  refine ⟨p++powWord (t++u) r, p++(powWord t r++powWord u r),
    witness_length p t u r, ?_, ?_⟩
  · intro m hm z
    exact kAbelian_witness p t u ht hu r m hm z
  · have hgap := loop_abs_gap period f E hEnd p t u r
    linarith

#print axioms loop_gap
#print axioms loop_abs_gap
#print axioms nonzero_defect_unbounded

/-- Connect the two definitionally different lawful list BEq instances. -/
theorem count_default_eq_decide [DecidableEq A] (z : Word A) (xs : List (Word A)) :
    xs.count z = @List.count (Word A) instBEqOfDecidableEq z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.count_cons, beq_iff_eq, ih]

/-- Full bounded-error same-suffix criterion at any fixed observed block order,
under a cut/period certificate and the short-word and endpoint estimates. -/
theorem bounded_representation_iff_suffixAdd [DecidableEq A] {c : CutCost A}
    (period : PeriodApprox c) (f : Word A → ℚ)
    (E W : ℚ) (hEnd : ∀ w, |f w - c.g w| ≤ E)
    (m : ℕ) (anchor : Word A) (ha : anchor.length=m)
    (hShort : ∀ w : Word A, w.length ≤ m → |c.g w| ≤ W) :
    SuffixAdd period.phi m ↔
      ∃ gamma : Word A → ℚ, ∃ B : ℚ,
        ∀ w, |f w-((windowList m w).map gamma).sum| ≤ B := by
  constructor
  · intro h
    exact ⟨windowWeight period.phi anchor m,E+W+2*c.C,
      bounded_window_representation period m anchor ha h f E W hEnd hShort⟩
  · rintro ⟨gamma,B,hB⟩ p hp t u ht hu
    by_contra h
    have hn : defect period t u ≠ 0 := by
      unfold defect
      intro hz
      apply h
      linarith
    obtain ⟨U,V,_,hcounts,hgap⟩ := nonzero_defect_unbounded period f E hEnd p t u ht hu hn (2*B)
    have he : ∀ z : Word A,
      @List.count (Word A) instBEqOfDecidableEq z (windowList m U) =
      @List.count (Word A) instBEqOfDecidableEq z (windowList m V) := by
      intro z
      rw [← count_default_eq_decide z (windowList m U), ← count_default_eq_decide z (windowList m V)]
      exact hcounts m (by omega) z
    have hw := equal_window_weight m U V he gamma
    have h1 := abs_le.mp (hB U)
    have h2 := abs_le.mp (hB V)
    have hbound : |f U-f V| ≤ 2*B := by
      apply abs_le.mpr
      constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
    exact (not_lt_of_ge hbound hgap)

#print axioms bounded_representation_iff_suffixAdd

end A1