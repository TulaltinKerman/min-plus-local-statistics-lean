import Periodic
import Mathlib.Data.Fintype.Pigeonhole

namespace A1
variable {A : Type*}

/-- Concatenating r copies to an arbitrary prefix costs between r times the free
cost and r times that cost plus the cut cost. -/
theorem prefix_repeat_bounds (c : CutCost A) (u t : Word A) (r : ℕ) :
    c.g u + (r : ℚ)*c.g t ≤ c.g (u ++ powWord t r) ∧
    c.g (u ++ powWord t r) ≤ c.g u + (r : ℚ)*(c.g t+c.C) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [powWord_succ, ← List.append_assoc]
    push_cast
    have h1 := c.lo (u ++ powWord t r) t
    have h2 := c.hi (u ++ powWord t r) t
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

/-- Finite residual class costs: equal classes have identical future scalar increments. -/
structure FiniteResidual (c : CutCost A) where
  S : Type
  finiteS : Finite S
  cls : Word A → S
  inc : ∀ u v, cls u = cls v → ∀ t,
    c.g (u++t) - c.g u = c.g (v++t) - c.g v

theorem period_repeat_value {c : CutCost A} (r : FiniteResidual c)
    (t : Word A) (a p : ℕ) (heq : r.cls (powWord t a) = r.cls (powWord t (a+p))) :
    ∀ n : ℕ, c.g (powWord t (a+n*p)) =
      c.g (powWord t a) + (n : ℚ)*(c.g (powWord t (a+p)) - c.g (powWord t a)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := r.inc _ _ heq (powWord t (n*p))
    rw [← powWord_add, ← powWord_add] at h
    have hidx : a+p+n*p = a+(n+1)*p := by ring
    rw [hidx] at h
    push_cast
    linarith

theorem period_value_exists {c : CutCost A} (r : FiniteResidual c) (t : Word A) :
    ∃ value : ℚ, ∀ n : ℕ, c.g (powWord t n) ≤ (n : ℚ)*value ∧
      (n : ℚ)*value ≤ c.g (powWord t n)+c.C := by
  letI : Finite r.S := r.finiteS
  obtain ⟨i,j,hne,hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => r.cls (powWord t n))
  have hper : ∃ a p : ℕ, 0 < p ∧ r.cls (powWord t a) = r.cls (powWord t (a+p)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨i,j-i,by omega,?_⟩
      have hidx : i + (j-i) = j := by omega
      simpa only [hidx] using hij
    · refine ⟨j,i-j,by omega,?_⟩
      have hidx : j + (i-j) = i := by omega
      simpa only [hidx] using hij.symm
  obtain ⟨a,p,hpos,heq⟩ := hper
  let delta := c.g (powWord t (a+p)) - c.g (powWord t a)
  refine ⟨delta/(p : ℚ),?_⟩
  intro n
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hpos
  have hg := period_repeat_value r t a p heq n
  have hb := prefix_repeat_bounds c (powWord t a) (powWord t n) p
  rw [powWord_mul, ← powWord_add, hg] at hb
  change c.g (powWord t a) + (p : ℚ)*c.g (powWord t n) ≤
    c.g (powWord t a) + (n : ℚ)*delta ∧
    c.g (powWord t a) + (n : ℚ)*delta ≤
    c.g (powWord t a) + (p : ℚ)*(c.g (powWord t n)+c.C) at hb
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hpQ).2
    linarith [hb.1, show c.g (powWord t n)*(p : ℚ) = (p : ℚ)*c.g (powWord t n) by ring]
  · apply (div_le_iff₀ hpQ).2
    linarith [hb.2, show (c.g (powWord t n)+c.C)*(p : ℚ) =
      (p : ℚ)*(c.g (powWord t n)+c.C) by ring]

noncomputable def periodApproxOfFinite {c : CutCost A} (r : FiniteResidual c) : PeriodApprox c where
  phi := fun t => Classical.choose (period_value_exists r t)
  bounded := fun t => Classical.choose_spec (period_value_exists r t)

#print axioms period_value_exists
#print axioms periodApproxOfFinite
end A1
