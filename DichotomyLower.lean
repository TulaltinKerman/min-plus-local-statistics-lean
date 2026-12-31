import FiniteDefects

namespace A1
variable {A ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq A]

def FactorEquivalent (m : ℕ) (u v : Word A) : Prop :=
  u.length=v.length ∧ ∀ j ≤ m, ∀ z : Word A, (windowList j u).count z=(windowList j v).count z

theorem not_suffixAdd_defect {c : CutCost A} (p : PeriodApprox c) (m : ℕ)
    (h : ¬ SuffixAdd p.phi m) :
    ∃ b t u : Word A, b.length=m ∧ EndsIn b t ∧ EndsIn b u ∧ defect p t u ≠ 0 := by
  classical
  unfold SuffixAdd at h
  push_neg at h
  obtain ⟨b,hb,t,u,ht,hu,hne⟩ := h
  refine ⟨b,t,u,hb,ht,hu,?_⟩
  unfold defect
  intro hz
  apply hne
  linarith

theorem PeriodApprox.empty {c : CutCost A} (p : PeriodApprox c) : p.phi [] = 0 := by
  simpa using p.homogeneous [] 0

theorem nonzero_defect_nonempty {c : CutCost A} (period : PeriodApprox c) (t u : Word A)
    (h : defect period t u ≠ 0) : 0 < t.length + u.length := by
  by_contra! hz
  have ht : t=[] := List.length_eq_zero_iff.mp (by omega)
  have hu : u=[] := List.length_eq_zero_iff.mp (by omega)
  subst t; subst u
  apply h
  simp [defect,period.empty]

/-- Uniform finite witness formulation of the lower-bound part of the
persistent branch, retaining the exact block-equivalence constraint. -/
theorem persistent_witness_family (M : RationalMachine A ι)
    (f : Word A → ℚ) (E : ℚ) (hEnd : ∀ w, |f w-M.c.g w|≤E)
    (hPersistent : ∀ m, ¬ SuffixAdd M.period.phi m) :
    ∃ δ : ℚ, 0<δ ∧ ∃ N : ℕ, ∀ m : ℕ,
      ∃ b t u : Word A, b.length=m ∧ EndsIn b t ∧ EndsIn b u ∧
        0<t.length+u.length ∧ t.length+u.length≤2*(m+N) ∧
        ∀ r : ℕ,
          FactorEquivalent m (b++powWord (t++u) r) (b++(powWord t r++powWord u r)) ∧
          (b++powWord (t++u) r).length=m+r*(t.length+u.length) ∧
          (r:ℚ)*δ-(3*M.c.C+2*E) ≤
          |f (b++powWord (t++u) r)-f (b++(powWord t r++powWord u r))| := by
  obtain ⟨δ,hδ,hgap⟩ := defect_gap_uniform M
  obtain ⟨N,hN⟩ := bounded_representatives M
  refine ⟨δ,hδ,N,?_⟩
  intro m
  obtain ⟨b,t,u,hb,ht,hu,hne⟩ := not_suffixAdd_defect M.period m (hPersistent m)
  obtain ⟨t',u',ht',hu',hlen,hdef⟩ := short_defect_witness M N hN b t u ht hu hne
  have hn' : defect M.period t' u' ≠ 0 := by rwa [hdef]
  refine ⟨b,t',u',hb,ht',hu',nonzero_defect_nonempty M.period t' u' hn',by simpa [hb] using hlen,?_⟩
  intro r
  refine ⟨⟨witness_length b t' u' r,?_⟩,?_,?_⟩
  · intro j hj z
    exact kAbelian_witness b t' u' ht' hu' r j (by omega) z
  · simp [hb]
  · have hg := loop_abs_gap M.period f E hEnd b t' u' r
    have hd := hgap t' u' hn'
    exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)) _) hg

#print axioms persistent_witness_family

/-- Persistent alternative in a finite-word, asymptotically normalized form:
for every k=m+1, arbitrarily long equivalent words have per-letter discrepancy
at least c/k, with the same machine-dependent positive c. -/
theorem persistent_gap_rate (M : RationalMachine A ι)
    (f : Word A → ℚ) (E : ℚ) (hEnd : ∀ w, |f w-M.c.g w|≤E)
    (hPersistent : ∀ m, ¬ SuffixAdd M.period.phi m) :
    ∃ c : ℚ, 0<c ∧ ∀ m n0 : ℕ,
      ∃ U V : Word A, n0≤U.length ∧ FactorEquivalent m U V ∧
        c*(U.length:ℚ) ≤ ((m:ℚ)+1)*|f U-f V| := by
  obtain ⟨δ,hδ,N,hfam⟩ := persistent_witness_family M f E hEnd hPersistent
  have denpos : (0:ℚ)<6*((N:ℚ)+1) := by positivity
  refine ⟨δ/(6*((N:ℚ)+1)),div_pos hδ denpos,?_⟩
  intro m n0
  obtain ⟨b,t,u,hb,ht,hu,hLpos,hL,hfamily⟩ := hfam m
  let B : ℚ := 3*M.c.C+2*E
  obtain ⟨r0,hr0⟩ := exists_nat_gt (2*B/δ)
  let r := r0+n0+1
  have hr0r : (r0:ℚ) ≤ (r:ℚ) := by exact_mod_cast (show r0≤r by dsimp [r]; omega)
  have hr1 : (1:ℚ) ≤ (r:ℚ) := by exact_mod_cast (show 1≤r by dsimp [r]; omega)
  have h2B : 2*B ≤ (r:ℚ)*δ :=
    le_of_lt ((div_lt_iff₀ hδ).mp (lt_of_lt_of_le hr0 hr0r))
  obtain ⟨heq,hlen,hgap⟩ := hfamily r
  let U := b++powWord (t++u) r
  let V := b++(powWord t r++powWord u r)
  have hUL : U.length=m+r*(t.length+u.length) := hlen
  have hrL : r≤r*(t.length+u.length) := by
    simpa using Nat.mul_le_mul_left r (show 1≤t.length+u.length by omega)
  have hlen0 : n0≤U.length := by
    rw [hUL]
    dsimp [r] at hrL ⊢
    omega
  refine ⟨U,V,hlen0,heq,?_⟩
  have hgap' : (r:ℚ)*δ/2 ≤ |f U-f V| := by
    change (r:ℚ)*δ-B ≤ |f U-f V| at hgap
    linarith
  have hmN : (m:ℚ)+(N:ℚ) ≤ ((m:ℚ)+1)*((N:ℚ)+1) := by
    nlinarith [mul_nonneg (show (0:ℚ)≤(m:ℚ) by positivity) (show (0:ℚ)≤(N:ℚ) by positivity)]
  have hLQ : (t.length:ℚ)+(u.length:ℚ) ≤ 2*((m:ℚ)+(N:ℚ)) := by exact_mod_cast hL
  have hLQ' : (t.length:ℚ)+(u.length:ℚ) ≤ 2*((m:ℚ)+1)*((N:ℚ)+1) := by linarith
  have hmul1 := mul_le_mul_of_nonneg_left hLQ' (show (0:ℚ)≤(r:ℚ) by positivity)
  have hmR : (m:ℚ) ≤ (r:ℚ)*((m:ℚ)+1) := by
    nlinarith [mul_nonneg (show (r:ℚ)-1≥0 by linarith) (show (m:ℚ)≥0 by positivity)]
  have hmR' : (m:ℚ) ≤ (r:ℚ)*((m:ℚ)+1)*((N:ℚ)+1) := by
    calc
      (m:ℚ) ≤ (r:ℚ)*((m:ℚ)+1) := hmR
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℚ) N])
  have hULQ : (U.length:ℚ) =
      (m:ℚ)+(r:ℚ)*((t.length:ℚ)+(u.length:ℚ)) := by exact_mod_cast hUL
  have hUb : (U.length:ℚ) ≤ 3*(r:ℚ)*((m:ℚ)+1)*((N:ℚ)+1) := by linarith
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ denpos).2
  calc
    δ*(U.length:ℚ) ≤ δ*(3*(r:ℚ)*((m:ℚ)+1)*((N:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left hUb hδ.le
    _ = (((m:ℚ)+1)*((r:ℚ)*δ/2))*(6*((N:ℚ)+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgap' (by positivity)) denpos.le

#print axioms persistent_gap_rate

end A1