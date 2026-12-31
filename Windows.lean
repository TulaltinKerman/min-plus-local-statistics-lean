import Periodic

namespace A1
variable {A : Type*}

def windowsFrom (p : Word A) : Word A → List (Word A)
  | [] => []
  | a :: as => (p ++ [a]) :: windowsFrom (advance p a) as

def windowList (m : ℕ) (w : Word A) : List (Word A) :=
  windowsFrom (w.take m) (w.drop m)

def windowWeight (phi : Word A → ℚ) (b : Word A) (m : ℕ) (z : Word A) : ℚ :=
  phi (z++b)-phi (z.take m++b)

theorem scoreFrom_windows (phi : Word A → ℚ) (b : Word A) (m : ℕ) (xs : Word A) :
    ∀ p : Word A, p.length = m →
      scoreFrom phi b p xs = ((windowsFrom p xs).map (windowWeight phi b m)).sum := by
  induction xs with
  | nil => intro p hp; rfl
  | cons a as ih =>
    intro p hp
    have ht : (p ++ [a]).take m = p := by
      rw [← hp]; simp
    simp only [scoreFrom, windowsFrom, List.map_cons, List.sum_cons, windowWeight, ht]
    rw [ih (advance p a) (by rw [advance_length, hp])]

/-- The weight sum is zero when the word is shorter than the window context. -/
theorem shortWindow (m : ℕ) (w : Word A) (h : w.length ≤ m) :
    windowList m w = [] := by
  unfold windowList
  rw [List.drop_eq_nil_iff.mpr h]
  rfl

/-- Equal observed window counts give equal weighted sums. -/
theorem equal_window_weight {A : Type*} [DecidableEq A] (m : ℕ) (u v : Word A)
    (heq : ∀ z : Word A, @List.count (Word A) instBEqOfDecidableEq z (windowList m u) = @List.count (Word A) instBEqOfDecidableEq z (windowList m v))
    (gamma : Word A → ℚ) :
    ((windowList m u).map gamma).sum = ((windowList m v).map gamma).sum := by
  have hp : (windowList m u).Perm (windowList m v) := List.perm_iff_count.mpr heq
  exact (hp.map gamma).sum_eq

theorem approx_cut_range {c : CutCost A} (p : PeriodApprox c) (u b : Word A) :
    c.g u + c.g b ≤ p.phi (u++b) ∧
    p.phi (u++b) ≤ c.g u+c.g b+2*c.C := by
  have h1 := p.one_bound (u++b)
  have h2 := c.lo u b
  have h3 := c.hi u b
  constructor <;> linarith [h1.1,h1.2]

/-- Paper Lemma 1, (b) → (c), at the level of a cut cost and its true
periodic approximation, for the exact context scanner. -/
theorem bounded_window_representation {c : CutCost A} (p : PeriodApprox c)
    (m : ℕ) (b : Word A) (hb : b.length = m) (hadd : SuffixAdd p.phi m)
    (f : Word A → ℚ) (E W : ℚ)
    (hEnd : ∀ w, |f w - c.g w| ≤ E)
    (hShort : ∀ w : Word A, w.length ≤ m → |c.g w| ≤ W) :
    ∀ w, |f w - ((windowList m w).map (windowWeight p.phi b m)).sum| ≤ E+W+2*c.C := by
  intro w
  have hEnd' := abs_le.mp (hEnd w)
  by_cases hw : m ≤ w.length
  · have h1 : (w.take m).length = m := by simp [List.length_take,min_eq_left hw]
    have hs := localScore_eq p.phi m p.cyclic hadd b hb w hw
    have ht := scoreFrom_windows p.phi b m (w.drop m) (w.take m) h1
    unfold localScore at hs
    rw [ht] at hs
    have ha := approx_cut_range p w b
    have hh := approx_cut_range p (w.take m) b
    have hShort' := abs_le.mp (hShort (w.take m) (by rw [h1]))
    apply abs_le.mpr
    unfold windowList
    constructor <;> linarith [hEnd'.1,hEnd'.2,ha.1,ha.2,hh.1,hh.2,hShort'.1,hShort'.2]
  · have hshort : w.length ≤ m := by omega
    have ht := abs_le.mp (hShort w hshort)
    rw [shortWindow m w hshort]
    simp only [List.map_nil,List.sum_nil,sub_zero]
    apply abs_le.mpr
    constructor <;> linarith [hEnd'.1,hEnd'.2,ht.1,ht.2,c.C_nonneg]

#print axioms scoreFrom_windows
#print axioms equal_window_weight
#print axioms bounded_window_representation

/-- Standard overlapping factors of length k, defined by dropping one letter
after emitting the initial block. -/
def blocksRec (k : ℕ) : Word A → List (Word A)
  | [] => []
  | a :: as => if k ≤ (a :: as).length then (a :: as).take k :: blocksRec k as else []

theorem blocksRec_short (k : ℕ) (w : Word A) (h : w.length < k) :
    blocksRec k w = [] := by
  cases w with
  | nil => rfl
  | cons a as =>
      have h' : as.length+1 < k := by simpa using h
      simp [blocksRec, Nat.not_le_of_gt h']

theorem blocksRec_step (k : ℕ) (w : Word A) (hk : 0 < k) (h : k ≤ w.length) :
    blocksRec k w = w.take k :: blocksRec k (w.drop 1) := by
  cases w with
  | nil => simp at h; omega
  | cons a as =>
      have h' : k ≤ as.length+1 := by simpa using h
      simp [blocksRec,h']

theorem scanner_eq_blocksRec (m : ℕ) (xs : Word A) :
    ∀ p : Word A, p.length=m →
      windowsFrom p xs = blocksRec (m+1) (p++xs) := by
  induction xs with
  | nil =>
    intro p hp
    simp only [windowsFrom, List.append_nil]
    rw [blocksRec_short]
    omega
  | cons a as ih =>
    intro p hp
    have hlen : m+1 ≤ (p++a::as).length := by
      simp [hp]
    have htake : (p++a::as).take (m+1) = p++[a] := by
      have hlen' : (p++[a]).length=m+1 := by simp [hp]
      have he : p++a::as = (p++[a])++as := by simp [List.append_assoc]
      rw [he]
      exact List.take_left' hlen'
    have hdrop : (p++a::as).drop 1 = advance p a ++ as := by
      cases p <;> simp [advance, List.append_assoc]
    rw [blocksRec_step _ _ (by omega) hlen, htake, hdrop]
    simp only [windowsFrom]
    rw [ih (advance p a) (by rw [advance_length,hp])]

theorem windowList_eq_blocksRec (m : ℕ) (w : Word A) :
    windowList m w = blocksRec (m+1) w := by
  by_cases h : m ≤ w.length
  · unfold windowList
    have h' := scanner_eq_blocksRec m (w.drop m) (w.take m)
      (by simp [List.length_take, min_eq_left h])
    rw [List.take_append_drop] at h'
    exact h'
  · rw [shortWindow m w (by omega), blocksRec_short _ _ (by omega)]

#print axioms windowList_eq_blocksRec

end A1