import Upper
import Bounds

namespace A1
variable {A ι : Type} [Fintype A] [Nonempty A] [DecidableEq A] [Fintype ι] [Nonempty ι]

/-- A fixed weighted overlapping block statistic estimates the whole cost to bounded error. -/
def LocalCost (f : Word A → ℚ) : Prop :=
  ∃ m : ℕ, ∃ gamma : Word A → ℚ, ∃ B : ℚ,
    ∀ w, |f w-((windowList m w).map gamma).sum|≤B

/-- The normalized worst-case same-count discrepancy has reciprocal-order upper
and lower bounds. This formulation avoids a choice of limsup convention. -/
def PersistentCost (f : Word A → ℚ) : Prop :=
  ∃ c C : ℚ, 0<c ∧ 0≤C ∧
    (∀ m n0 : ℕ, ∃ U V : Word A, n0≤U.length ∧ FactorEquivalent m U V ∧
      c*(U.length:ℚ)≤((m:ℚ)+1)*|f U-f V|) ∧
    (∀ m : ℕ, ∃ B : ℚ, ∀ U V : Word A, FactorEquivalent m U V →
      |f U-f V| ≤ C*(U.length:ℚ)/((m:ℚ)+1)+B)

theorem no_local_persistent {f : Word A → ℚ} (h : LocalCost f) : ¬ PersistentCost f := by
  rintro ⟨c,C,hc,_,hl,_⟩
  obtain ⟨m,g,B,hg⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt (2*B*((m:ℚ)+1)/c)
  obtain ⟨U,V,hlen,heq,hgap⟩ := hl m n
  have hweights := factor_weight_equal m U V heq g
  have hu := abs_le.mp (hg U)
  have hv := abs_le.mp (hg V)
  have hb : |f U-f V|≤2*B := by
    apply abs_le.mpr
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  have hlt := (div_lt_iff₀ hc).mp hn
  have hlen' : (n:ℚ)≤(U.length:ℚ) := by exact_mod_cast hlen
  have h1 := mul_le_mul_of_nonneg_left hlen' hc.le
  have h2 := mul_le_mul_of_nonneg_left hb (show (0:ℚ)≤(m:ℚ)+1 by positivity)
  linarith

/-- Main qualitative and quantitative dichotomy, for arbitrary finite rational
min-plus matrices with finite entries and arbitrary finite endpoint weights. -/
theorem rational_machine_dichotomy (M : A → Mat ι) (alpha beta : ι → ℚ) :
    let f := endpointCost M alpha beta
    (LocalCost f ∧ ¬ PersistentCost f) ∨ (¬ LocalCost f ∧ PersistentCost f) := by
  classical
  dsimp only
  obtain ⟨mach,hm,W,hW,hmagnitude⟩ := machine_exists M
  obtain ⟨E,hE,hErr⟩ := actual_endpoint_error M alpha beta
  let f := endpointCost M alpha beta
  have hEnd : ∀ w, |f w-mach.c.g w|≤E := by
    intro w
    simpa [f,RationalMachine.c,machineCutCost,hm] using hErr w
  have hshort (m : ℕ) : ∀ w : Word A, w.length≤m → |mach.c.g w|≤(m:ℚ)*W := by
    intro w hw
    exact le_trans (hmagnitude w) (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hW)
  by_cases h : ∃ m, SuffixAdd mach.period.phi m
  · obtain ⟨m,ha⟩ := h
    let b : Word A := List.replicate m (Classical.choice ‹Nonempty A›)
    have hb : b.length=m := by simp [b]
    have hr := bounded_window_representation mach.period m b hb ha f E ((m:ℚ)*W) hEnd (hshort m)
    have hl : LocalCost f := ⟨m,_,_,hr⟩
    exact Or.inl ⟨hl,no_local_persistent hl⟩
  · have hp : ∀ m, ¬ SuffixAdd mach.period.phi m := by
      intro m hm; exact h ⟨m,hm⟩
    obtain ⟨c,hc,hl⟩ := persistent_gap_rate mach f E hEnd hp
    have hpers : PersistentCost f := by
      refine ⟨c,mach.c.C,hc,mach.c.C_nonneg,hl,?_⟩
      intro m
      refine ⟨2*mach.c.C+4*((m:ℚ)*W)+2*E,?_⟩
      intro U V heq
      have hbound := factor_gap_upper mach.c f E hEnd m ((m:ℚ)*W)
          (by positivity) (hshort m) U V heq
      linarith
    exact Or.inr ⟨fun hl => no_local_persistent hl hpers,hpers⟩

#print axioms no_local_persistent
#print axioms rational_machine_dichotomy

end A1