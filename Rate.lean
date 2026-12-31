import PaperA
import Mathlib.Data.Real.Archimedean

namespace A1
variable {A : Type} [Nonempty A] [DecidableEq A]

/-- The eventual upper-rate set, giving the usual limsup of the maximum
normalized same-count discrepancy. The length-zero word is excluded. -/
def eventualRates (f : Word A → ℚ) (m : ℕ) : Set ℝ :=
  {r | ∃ N : ℕ, 0<N ∧ ∀ u v : Word A, N≤u.length → FactorEquivalent m u v →
    ((|f u-f v|:ℚ):ℝ)≤r*(u.length:ℝ)}

noncomputable def asymptoticRate (f : Word A → ℚ) (m : ℕ) : ℝ :=
  sInf (eventualRates f m)

theorem rates_nonneg (f : Word A → ℚ) (m : ℕ) :
    BddBelow (eventualRates f m) := by
  refine ⟨0,?_⟩
  rintro r ⟨N,hN,h⟩
  let u : Word A := List.replicate N (Classical.choice ‹Nonempty A›)
  have hu : u.length=N := by simp [u]
  have he : FactorEquivalent m u u := ⟨rfl,by intros; rfl⟩
  have hr := h u u (by rw [hu]) he
  rw [hu] at hr
  simp only [sub_self,abs_zero,Rat.cast_zero] at hr
  exact nonneg_of_mul_nonneg_left hr (by exact_mod_cast hN)

theorem rate_upper (f : Word A → ℚ) (m : ℕ) (C B : ℚ)
    (h : ∀ u v : Word A, FactorEquivalent m u v →
      |f u-f v|≤C*(u.length:ℚ)+B) : asymptoticRate f m≤(C:ℝ) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply csInf_le (rates_nonneg f m)
  obtain ⟨N,hN⟩ := exists_nat_gt ((B:ℝ)/ε)
  refine ⟨N+1,by omega,?_⟩
  intro u v hu he
  have hh : ((|f u-f v|:ℚ):ℝ)≤(C:ℝ)*(u.length:ℝ)+(B:ℝ) := by
    exact_mod_cast h u v he
  have hlen : (N:ℝ)≤(u.length:ℝ) := by exact_mod_cast (show N≤u.length by omega)
  have hB : (B:ℝ)≤ε*(u.length:ℝ) := by
    have hN' := (div_lt_iff₀ hε).mp hN
    have h1 := mul_le_mul_of_nonneg_right hlen hε.le
    linarith
  linarith

theorem rates_nonempty (f : Word A → ℚ) (m : ℕ) (C B : ℚ)
    (h : ∀ u v : Word A, FactorEquivalent m u v →
      |f u-f v|≤C*(u.length:ℚ)+B) : (eventualRates f m).Nonempty := by
  refine ⟨(C:ℝ)+max (B:ℝ) 0,1,by omega,?_⟩
  intro u v hu he
  have hh : ((|f u-f v|:ℚ):ℝ)≤(C:ℝ)*(u.length:ℝ)+(B:ℝ) := by exact_mod_cast h u v he
  have hlen : (1:ℝ)≤(u.length:ℝ) := by exact_mod_cast hu
  have hmax : (B:ℝ)≤max (B:ℝ) 0*(u.length:ℝ) := by
    exact le_trans (le_max_left _ _) (le_mul_of_one_le_right (le_max_right _ _) hlen)
  linarith

theorem rate_nonnegative (f : Word A → ℚ) (m : ℕ)
    (h : (eventualRates f m).Nonempty) : 0≤asymptoticRate f m := by
  apply le_csInf h
  intro r hr
  obtain ⟨N,hN,hN'⟩ := hr
  let u : Word A := List.replicate N (Classical.choice ‹Nonempty A›)
  have hu : u.length=N := by simp [u]
  have hh := hN' u u (by rw [hu]) ⟨rfl,by intros; rfl⟩
  rw [hu] at hh
  simp only [sub_self,abs_zero,Rat.cast_zero] at hh
  exact nonneg_of_mul_nonneg_left hh (by exact_mod_cast hN)

theorem rate_lower (f : Word A → ℚ) (m : ℕ) (L : ℚ)
    (hL : 0<L) (hne : (eventualRates f m).Nonempty)
    (h : ∀ a : ℚ, 0≤a → a<L → ∀ n0 : ℕ,
      ∃ U V : Word A, n0≤U.length ∧ FactorEquivalent m U V ∧ a*(U.length:ℚ)≤|f U-f V|) :
    (L:ℝ)≤asymptoticRate f m := by
  apply le_csInf hne
  rintro r ⟨N,hN,hr⟩
  by_contra! hlt
  have hpos : (0:ℝ)<(L:ℝ) := by exact_mod_cast hL
  obtain ⟨a,ha,haL⟩ := exists_rat_btwn (show max r 0<(L:ℝ) from max_lt hlt hpos)
  have ha0 : (0:ℚ)≤a := by exact_mod_cast (show (0:ℝ)≤(a:ℝ) from le_trans (le_max_right _ _) ha.le)
  have haL' : a<L := by exact_mod_cast haL
  obtain ⟨U,V,hU,he,hgap⟩ := h a ha0 haL' N
  have hupper := hr U V hU he
  have hgap' : (a:ℝ)*(U.length:ℝ)≤((|f U-f V|:ℚ):ℝ) := by exact_mod_cast hgap
  have hlen : (0:ℝ)<(U.length:ℝ) := by exact_mod_cast (show 0<U.length by omega)
  have har : r<(a:ℝ) := lt_of_le_of_lt (le_max_left _ _) ha
  linarith [mul_lt_mul_of_pos_right har hlen]

#print axioms rate_upper
#print axioms rate_lower
variable {ι : Type} [Fintype A] [Fintype ι] [Nonempty ι]

theorem paperA_rate (M : RationalMachine A ι) (alpha beta : ι → ℚ) :
    let S := Set.range (normWord M.M)
    letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
    let f := endpointCost M.M alpha beta
    (∃ m : ℕ, m+1≤Fintype.card S ∧ ∃ gamma : Word A → ℚ, ∃ B : ℚ,
      (∀ w, |f w-((windowList m w).map gamma).sum|≤B) ∧ asymptoticRate f m=0) ∨
    (¬ LocalCost f ∧ ∀ m : ℕ,
      ((1/(2*(M.q:ℚ)*(Fintype.card ι:ℚ)^3*((m:ℚ)+(Fintype.card S:ℚ)-1)):ℚ):ℝ)
          ≤ asymptoticRate f m ∧
      asymptoticRate f m≤(↑(M.c.C/((m:ℚ)+1)) : ℝ)) := by
  classical
  dsimp only
  let S := Set.range (normWord M.M)
  letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
  let f := endpointCost M.M alpha beta
  rcases paperA M alpha beta with h | h
  · obtain ⟨⟨m,hm,g,B,hg⟩,_⟩ := h
    have hbound : ∀ u v : Word A, FactorEquivalent m u v → |f u-f v|≤0*(u.length:ℚ)+2*B := by
      intro u v he
      have hw := factor_weight_equal m u v he g
      have hu := abs_le.mp (hg u)
      have hv := abs_le.mp (hg v)
      apply abs_le.mpr
      constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
    have hup := rate_upper f m 0 (2*B) hbound
    have hne := rates_nonempty f m 0 (2*B) hbound
    refine Or.inl ⟨m,hm,g,B,hg,?_⟩
    exact le_antisymm (by simpa using hup) (rate_nonnegative f m hne)
  · obtain ⟨hn,_,hl,hu⟩ := h
    refine Or.inr ⟨hn,?_⟩
    intro m
    obtain ⟨B,hB⟩ := hu m
    let C := M.c.C/((m:ℚ)+1)
    have hupper : ∀ u v : Word A, FactorEquivalent m u v →
        |f u-f v|≤C*(u.length:ℚ)+B := by
      intro u v he
      simpa [C,div_mul_eq_mul_div] using hB u v he
    have hne := rates_nonempty f m C B hupper
    refine ⟨?_,rate_upper f m C B hupper⟩
    let L : ℚ := 1/(2*(M.q:ℚ)*(Fintype.card ι:ℚ)^3*((m:ℚ)+(Fintype.card S:ℚ)-1))
    change (L:ℝ)≤asymptoticRate f m
    by_cases hL : 0<L
    · exact rate_lower f m L hL hne (hl m)
    · exact le_trans (by exact_mod_cast (le_of_not_gt hL : L≤0)) (rate_nonnegative f m hne)

#print axioms paperA_rate

end A1