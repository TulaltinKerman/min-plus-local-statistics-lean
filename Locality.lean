import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

namespace A1
variable {A : Type*}

abbrev Word (A : Type*) := List A

/-- Word p is a suffix of w. -/
def EndsIn (p w : Word A) : Prop := ∃ x : Word A, w = x ++ p

def Cyclic (phi : Word A → ℚ) : Prop :=
  ∀ x y, phi (x ++ y) = phi (y ++ x)

def SuffixAdd (phi : Word A → ℚ) (m : ℕ) : Prop :=
  ∀ p : Word A, p.length = m → ∀ t u,
    EndsIn p t → EndsIn p u → phi (t ++ u) = phi t + phi u

theorem endsIn_append (p x : Word A) : EndsIn p (x ++ p) :=
  ⟨x, rfl⟩

/-- The central rearrangement in A1, manuscript p. 3. -/
theorem localIncrement
    (phi : Word A → ℚ) (m : ℕ)
    (hc : Cyclic phi) (ha : SuffixAdd phi m)
    (p b P : Word A) (a : A)
    (hp : p.length = m) (hb : b.length = m) (hP : EndsIn p P) :
    phi (P ++ [a] ++ b) - phi (P ++ b) =
      phi (p ++ [a] ++ b) - phi (p ++ b) := by
  have h1 := ha b hb (P ++ b) (p ++ [a] ++ b)
    (endsIn_append b P) (endsIn_append b (p ++ [a]))
  have h2 : EndsIn p ([a] ++ b ++ P) := by
    obtain ⟨x, hx⟩ := hP
    refine ⟨[a] ++ b ++ x, ?_⟩
    simp [hx, List.append_assoc]
  have h3 := ha p hp (b ++ p) ([a] ++ b ++ P)
    (endsIn_append p b) h2
  have hrot : phi ((P ++ b) ++ (p ++ [a] ++ b)) =
      phi ((b ++ p) ++ ([a] ++ b ++ P)) := by
    calc
      phi ((P ++ b) ++ (p ++ [a] ++ b)) =
        phi (P ++ (b ++ p ++ [a] ++ b)) := by simp [List.append_assoc]
      _ = phi ((b ++ p ++ [a] ++ b) ++ P) := hc _ _
      _ = phi ((b ++ p) ++ ([a] ++ b ++ P)) := by simp [List.append_assoc]
  have h4 : phi (b ++ p) = phi (p ++ b) := hc _ _
  have h5 : phi ([a] ++ b ++ P) = phi (P ++ [a] ++ b) := by
    rw [hc ([a] ++ b) P]
    simp [List.append_assoc]
  linarith

/-- Trailing context when a new symbol is read. -/
def advance (p : Word A) (a : A) : Word A := (p ++ [a]).drop 1

theorem advance_length (p : Word A) (a : A) :
    (advance p a).length = p.length := by
  simp [advance]

theorem endsIn_advance (p P : Word A) (a : A) (hP : EndsIn p P) :
    EndsIn (advance p a) (P ++ [a]) := by
  obtain ⟨x, hx⟩ := hP
  refine ⟨x ++ (p ++ [a]).take 1, ?_⟩
  rw [hx]
  simp only [advance, List.append_assoc]
  rw [List.take_append_drop]

/-- Sum of local weights along successive length-(m+1) windows. -/
def scoreFrom (phi : Word A → ℚ) (b p : Word A) : Word A → ℚ
  | [] => 0
  | a :: as =>
      (phi (p ++ [a] ++ b) - phi (p ++ b)) +
        scoreFrom phi b (advance p a) as

theorem score_telescopes
    (phi : Word A → ℚ) (m : ℕ)
    (hc : Cyclic phi) (ha : SuffixAdd phi m)
    (b : Word A) (hb : b.length = m)
    (xs : Word A) :
    ∀ p P : Word A, p.length = m → EndsIn p P →
      phi (P ++ xs ++ b) - phi (P ++ b) = scoreFrom phi b p xs := by
  induction xs with
  | nil =>
      intro p P hp hP
      simp [scoreFrom]
  | cons a as ih =>
      intro p P hp hP
      have h1 := localIncrement phi m hc ha p b P a hp hb hP
      have h2 := ih (advance p a) (P ++ [a]) (by rw [advance_length, hp])
        (endsIn_advance p P a hP)
      have he : (P ++ [a]) ++ as ++ b = P ++ (a :: as) ++ b := by
        simp [List.append_assoc]
      rw [he] at h2
      simp only [scoreFrom]
      linarith

/-- Finite local score in a word, with the first m symbols supplying context. -/
def localScore (phi : Word A → ℚ) (b : Word A) (m : ℕ) (w : Word A) :=
  scoreFrom phi b (w.take m) (w.drop m)

theorem localScore_eq
    (phi : Word A → ℚ) (m : ℕ)
    (hc : Cyclic phi) (ha : SuffixAdd phi m)
    (b : Word A) (hb : b.length = m) (w : Word A) (hw : m ≤ w.length) :
    phi (w ++ b) - phi (w.take m ++ b) = localScore phi b m w := by
  have h := score_telescopes phi m hc ha b hb (w.drop m) (w.take m) (w.take m)
    (by simp [List.length_take, min_eq_left hw])
    (⟨[], by simp⟩)
  rw [List.take_append_drop] at h
  exact h

/-- A two-sided cut-bound algebra for free-end word costs. -/
structure CutCost (A : Type*) where
  g : Word A → ℚ
  C : ℚ
  C_nonneg : 0 ≤ C
  empty : g [] = 0
  lo : ∀ u v, g u + g v ≤ g (u ++ v)
  hi : ∀ u v, g (u ++ v) ≤ g u + g v + C

def concatWords : List (Word A) → Word A := List.flatten

theorem cutMany (c : CutCost A) (ws : List (Word A)) :
    (ws.map c.g).sum ≤ c.g (concatWords ws) ∧
    c.g (concatWords ws) ≤ (ws.map c.g).sum + (ws.length : ℚ) * c.C := by
  induction ws with
  | nil =>
      simp [concatWords, c.empty]
  | cons w ws ih =>
      simp only [concatWords, List.flatten_cons, List.map_cons, List.sum_cons,
        List.length_cons, Nat.cast_succ] at *
      have h1 := c.lo w ws.flatten
      have h2 := c.hi w ws.flatten
      constructor <;> linarith [ih.1, ih.2]

/-- Sharper nonempty partition bound: at most length-1 cuts. -/
theorem cutManyNonempty (c : CutCost A) (ws : List (Word A)) (h : ws ≠ []) :
    (ws.map c.g).sum ≤ c.g ws.flatten ∧
    c.g ws.flatten ≤ (ws.map c.g).sum + ((ws.length - 1 : ℕ) : ℚ) * c.C := by
  induction ws with
  | nil => exact False.elim (h rfl)
  | cons w ws ih =>
      cases ws with
      | nil => simp [c.empty]
      | cons v vs =>
        have hn : v :: vs ≠ [] := by simp
        have hi := ih hn
        have h1 := c.lo w (v :: vs).flatten
        have h2 := c.hi w (v :: vs).flatten
        simp only [List.flatten_cons, List.map_cons, List.sum_cons,
          List.length_cons, Nat.add_sub_cancel, Nat.cast_succ] at *
        constructor <;> linarith [hi.1, hi.2]

#print axioms localIncrement
#print axioms score_telescopes
#print axioms localScore_eq
#print axioms cutManyNonempty
end A1
