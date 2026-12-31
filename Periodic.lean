import Locality

namespace A1
variable {A : Type*}

/-- Word powers; unlike exponentiation of a matrix, this includes the empty word. -/
def powWord (t : Word A) : ℕ → Word A
  | 0 => []
  | n+1 => powWord t n ++ t

@[simp] theorem powWord_zero (t : Word A) : powWord t 0 = [] := rfl
@[simp] theorem powWord_succ (t : Word A) (n : ℕ) :
    powWord t (n+1) = powWord t n ++ t := rfl

theorem powWord_add (t : Word A) (m n : ℕ) :
    powWord t (m+n) = powWord t m ++ powWord t n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.add_succ, powWord_succ, ih, powWord_succ, List.append_assoc]

theorem powWord_mul (t : Word A) (m n : ℕ) :
    powWord (powWord t m) n = powWord t (m*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [powWord_succ, ih, Nat.mul_succ, powWord_add]

@[simp] theorem powWord_length (t : Word A) (n : ℕ) :
    (powWord t n).length = n * t.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [powWord_succ, ih, Nat.succ_mul]

theorem rotate_powWord (u v : Word A) (n : ℕ) :
    powWord (u++v) n ++ u = u ++ powWord (v++u) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [powWord_succ]
      calc
        (powWord (u++v) n ++ (u++v)) ++ u =
          (powWord (u++v) n ++ u) ++ (v++u) := by simp [List.append_assoc]
        _ = (u ++ powWord (v++u) n) ++ (v++u) := by rw [ih]
        _ = u ++ (powWord (v++u) n ++ (v++u)) := by simp [List.append_assoc]

theorem rational_le_of_linear_bound (x y C : ℚ)
    (h : ∀ n : ℕ, (n : ℚ) * x ≤ (n : ℚ) * y + C) : x ≤ y := by
  by_contra! hxy
  have hpos : 0 < x-y := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (C/(x-y))
  have hh := (div_lt_iff₀ hpos).mp hn
  have hn' := h n
  linarith [show (n : ℚ)*(x-y) = (n : ℚ)*x - (n : ℚ)*y by ring]

/-- Abstract periodic cost certificate: the actual existence will be obtained from the finite projective monoid. -/
structure PeriodApprox (c : CutCost A) where
  phi : Word A → ℚ
  bounded : ∀ t n, c.g (powWord t n) ≤ (n : ℚ)*phi t ∧
    (n : ℚ)*phi t ≤ c.g (powWord t n) + c.C

theorem PeriodApprox.cyclic {c : CutCost A} (p : PeriodApprox c) : Cyclic p.phi := by
  intro u v
  have aux : ∀ a b : Word A, p.phi (a++b) ≤ p.phi (b++a) := by
    intro a b
    apply rational_le_of_linear_bound _ _ (2*c.C)
    intro n
    have h1 := (p.bounded (a++b) n).2
    have h2 := c.lo (powWord (a++b) n) a
    have h3 := c.hi a (powWord (b++a) n)
    rw [rotate_powWord a b n] at h2
    have h4 := (p.bounded (b++a) n).1
    linarith
  exact le_antisymm (aux u v) (aux v u)

theorem PeriodApprox.homogeneous {c : CutCost A} (p : PeriodApprox c) (t : Word A) (m : ℕ) :
    p.phi (powWord t m) = (m : ℚ) * p.phi t := by
  apply le_antisymm
  · apply rational_le_of_linear_bound _ _ c.C
    intro n
    have h1 := (p.bounded (powWord t m) n).2
    have h2 := (p.bounded t (m*n)).1
    rw [powWord_mul] at h1
    push_cast at h2
    linarith [show (m : ℚ)*(n : ℚ)*p.phi t = (n : ℚ)*((m : ℚ)*p.phi t) by ring]
  · apply rational_le_of_linear_bound _ _ c.C
    intro n
    have h1 := (p.bounded t (m*n)).2
    have h2 := (p.bounded (powWord t m) n).1
    rw [powWord_mul] at h2
    push_cast at h1
    linarith [show (m : ℚ)*(n : ℚ)*p.phi t = (n : ℚ)*((m : ℚ)*p.phi t) by ring]

theorem PeriodApprox.one_bound {c : CutCost A} (p : PeriodApprox c) (t : Word A) :
    c.g t ≤ p.phi t ∧ p.phi t ≤ c.g t+c.C := by
  simpa using p.bounded t 1

#print axioms rational_le_of_linear_bound
#print axioms PeriodApprox.cyclic
#print axioms PeriodApprox.homogeneous
end A1
