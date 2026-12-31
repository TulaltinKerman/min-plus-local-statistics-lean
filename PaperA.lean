import SharpRate

namespace A1
variable {A ι : Type} [Fintype A] [Nonempty A] [DecidableEq A] [Fintype ι] [Nonempty ι]

/-- The complete paper A dichotomy in finite-word threshold form (m=k-1).
The two branches are disjoint; the first is bounded-error approximation with
k≤s, the second has the explicit paper lower constant and the upper slope C/k.
The threshold inequalities are exactly the usual limsup inequalities for F_k(n)/n,
with additive upper constants disappearing when n tends to infinity. -/
theorem paperA (M : RationalMachine A ι) (alpha beta : ι → ℚ) :
    let S := Set.range (normWord M.M)
    letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
    let f := endpointCost M.M alpha beta
    ( (∃ m : ℕ, m+1≤Fintype.card S ∧ ∃ gamma : Word A → ℚ, ∃ B : ℚ,
         ∀ w, |f w-((windowList m w).map gamma).sum|≤B) ∧ ¬ PersistentCost f ) ∨
    (¬ LocalCost f ∧ PersistentCost f ∧
      (∀ m : ℕ, ∀ a : ℚ, 0≤a →
        a<1/(2*(M.q:ℚ)*(Fintype.card ι:ℚ)^3*((m:ℚ)+(Fintype.card S:ℚ)-1)) →
        ∀ n0 : ℕ, ∃ U V : Word A, n0≤U.length ∧ FactorEquivalent m U V ∧
          a*(U.length:ℚ)≤|f U-f V|) ∧
      (∀ m : ℕ, ∃ B : ℚ, ∀ U V : Word A, FactorEquivalent m U V →
        |f U-f V|≤M.c.C*(U.length:ℚ)/((m:ℚ)+1)+B)) := by
  classical
  dsimp only
  let S := Set.range (normWord M.M)
  letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
  let f := endpointCost M.M alpha beta
  obtain ⟨E,hE,hErr⟩ := actual_endpoint_error M.M alpha beta
  have hEnd : ∀ w, |f w-M.c.g w|≤E := hErr
  obtain ⟨W,hW,habs⟩ := machine_magnitude M.M
  have hshort (m : ℕ) : ∀ w : Word A, w.length≤m → |M.c.g w|≤(m:ℚ)*W := by
    intro w hw
    exact le_trans (wordCost_magnitude M.M W hW habs w)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hW)
  have hs : 0<Fintype.card S := by
    haveI : Nonempty S := ⟨⟨normWord M.M [],⟨[],rfl⟩⟩⟩
    exact Fintype.card_pos
  by_cases h : ∃ m, SuffixAdd M.period.phi m
  · obtain ⟨m,hm⟩ := h
    have hadd := finite_cutoff_sharp M m hm
    let k := Fintype.card S-1
    have hk : k+1≤Fintype.card S := by dsimp [k]; omega
    let b : Word A := List.replicate k (Classical.choice ‹Nonempty A›)
    have hb : b.length=k := by simp [b]
    have hr := bounded_window_representation M.period k b hb hadd f E ((k:ℚ)*W) hEnd (hshort k)
    have hl : LocalCost f := ⟨k,_,_,hr⟩
    exact Or.inl ⟨⟨k,hk,_,_,hr⟩,no_local_persistent hl⟩
  · have hp : ∀ m, ¬ SuffixAdd M.period.phi m := by
      intro m hm; exact h ⟨m,hm⟩
    obtain ⟨c,hc,hl⟩ := persistent_gap_rate M f E hEnd hp
    have hupper : ∀ m : ℕ, ∃ B : ℚ, ∀ U V : Word A, FactorEquivalent m U V →
        |f U-f V|≤M.c.C*(U.length:ℚ)/((m:ℚ)+1)+B := by
      intro m
      refine ⟨2*M.c.C+4*((m:ℚ)*W)+2*E,?_⟩
      intro U V heq
      have hbound := factor_gap_upper M.c f E hEnd m ((m:ℚ)*W)
          (by positivity) (hshort m) U V heq
      linarith
    have hpers : PersistentCost f := ⟨c,M.c.C,hc,M.c.C_nonneg,hl,hupper⟩
    exact Or.inr ⟨fun hl => no_local_persistent hl hpers,hpers,
      sharp_persistent_rate M f E hEnd hp,hupper⟩

/-- Exact fixed-order bounded-error criterion, paired with the finite tests in
Decision.lean. -/
theorem fixed_order_criterion (M : RationalMachine A ι) (alpha beta : ι → ℚ) (m : ℕ) :
    SuffixAdd M.period.phi m ↔ ∃ gamma : Word A → ℚ, ∃ B : ℚ,
      ∀ w, |endpointCost M.M alpha beta w-((windowList m w).map gamma).sum|≤B := by
  obtain ⟨E,hE,hEnd⟩ := actual_endpoint_error M.M alpha beta
  obtain ⟨W,hW,habs⟩ := machine_magnitude M.M
  let b : Word A := List.replicate m (Classical.choice ‹Nonempty A›)
  have hb : b.length=m := by simp [b]
  apply bounded_representation_iff_suffixAdd M.period (endpointCost M.M alpha beta)
    E ((m:ℚ)*W) hEnd m b hb
  intro w hw
  exact le_trans (wordCost_magnitude M.M W hW habs w)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hW)

#print axioms paperA
#print axioms fixed_order_criterion
end A1