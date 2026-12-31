import SharpGap

namespace A1
variable {A ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq A]

/-- Paper's exact lower constant in its equivalent threshold sense:
for every strictly smaller nonnegative rate, equivalent words of arbitrarily
large length attain at least that rate. -/
theorem sharp_persistent_rate (M : RationalMachine A ι) (f : Word A → ℚ) (E : ℚ)
    (hEnd : ∀ w, |f w-M.c.g w|≤E) (hPersistent : ∀ m, ¬ SuffixAdd M.period.phi m) :
    let S := Set.range (normWord M.M)
    letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
    ∀ m : ℕ, ∀ a : ℚ, 0≤a →
      a < 1/(2*(M.q:ℚ)*(Fintype.card ι:ℚ)^3*((m:ℚ)+(Fintype.card S:ℚ)-1)) →
      ∀ n0 : ℕ, ∃ U V : Word A, n0≤U.length ∧ FactorEquivalent m U V ∧
        a*(U.length:ℚ)≤|f U-f V| := by
  classical
  dsimp only
  let S := Set.range (normWord M.M)
  letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
  intro m a ha hlt n0
  obtain ⟨b,t,u,hb,ht,hu,hne⟩ := not_suffixAdd_defect M.period m (hPersistent m)
  have hrep : ∀ w : Word A, ∃ v : Word A, v.length≤Fintype.card S-1 ∧ normWord M.M v=normWord M.M w :=
    short_representatives_card M
  obtain ⟨T,U,hT,hU,hL,hdef⟩ := short_defect_witness M (Fintype.card S-1) hrep b t u ht hu hne
  have hn : defect M.period T U≠0 := by rw [hdef]; exact hne
  have hLpos := nonzero_defect_nonempty M.period T U hn
  have hs : 0<Fintype.card S := by
    haveI : Nonempty S := ⟨⟨normWord M.M [],⟨[],rfl⟩⟩⟩
    exact Fintype.card_pos
  have hs1 : 1≤Fintype.card S := by omega
  let L : ℚ := 2*((m:ℚ)+(Fintype.card S:ℚ)-1)
  have hL' : ((T.length:ℚ)+(U.length:ℚ))≤L := by
    rw [hb] at hL
    have hQ : (T.length:ℚ)+(U.length:ℚ)≤2*((m:ℚ)+((Fintype.card S-1:ℕ):ℚ)) := by exact_mod_cast hL
    rw [Nat.cast_sub hs1,Nat.cast_one] at hQ
    dsimp [L]; linarith
  have hLposQ : 0<L := by
    have h : (0:ℚ)<(T.length:ℚ)+(U.length:ℚ) := by exact_mod_cast hLpos
    linarith
  let D : ℚ := (M.q:ℚ)*(Fintype.card ι:ℚ)^3
  have hD : 0<D := by dsimp [D]; exact mul_pos (by exact_mod_cast M.q_pos) (pow_pos (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card ι)) _)
  let δ : ℚ := 1/D
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hrate : a<δ/L := by
    have heq : D*L=2*(M.q:ℚ)*(Fintype.card ι:ℚ)^3*((m:ℚ)+(Fintype.card S:ℚ)-1) := by dsimp [D,L]; ring
    rw [← heq] at hlt
    change a<(1/D)/L
    rw [div_div]
    exact hlt
  have hmargin : 0<δ-a*L := sub_pos.mpr ((lt_div_iff₀ hLposQ).mp hrate)
  let B : ℚ := 3*M.c.C+2*E
  obtain ⟨r0,hr0⟩ := exists_nat_gt ((a*(m:ℚ)+B)/(δ-a*L))
  let r := r0+n0+1
  have hrge : (r0:ℚ)≤(r:ℚ) := by exact_mod_cast (show r0≤r by dsimp [r]; omega)
  have hrmargin := (div_lt_iff₀ hmargin).mp (lt_of_lt_of_le hr0 hrge)
  let V1 := b++powWord (T++U) r
  let V2 := b++(powWord T r++powWord U r)
  have hlen : V1.length=m+r*(T.length+U.length) := by simp [V1,hb]
  have hlen0 : n0≤V1.length := by
    rw [hlen]
    have help := Nat.mul_le_mul_left r (show 1≤T.length+U.length by omega)
    simp at help
    dsimp [r] at help ⊢
    omega
  have heq : FactorEquivalent m V1 V2 := by
    constructor
    · exact witness_length b T U r
    · intro j hj z
      exact kAbelian_witness b T U hT hU r j (by omega) z
  refine ⟨V1,V2,hlen0,heq,?_⟩
  have hgap := loop_abs_gap M.period f E hEnd b T U r
  have hδbound := explicit_defect_gap M T U hn
  change δ≤|defect M.period T U| at hδbound
  have hgap' : (r:ℚ)*δ-B≤|f V1-f V2| :=
    le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hδbound (Nat.cast_nonneg _)) _) hgap
  have hlen' : (V1.length:ℚ)=(m:ℚ)+(r:ℚ)*((T.length:ℚ)+(U.length:ℚ)) := by exact_mod_cast hlen
  have hbound : (V1.length:ℚ)≤(m:ℚ)+(r:ℚ)*L := by
    rw [hlen']
    linarith [mul_le_mul_of_nonneg_left hL' (show (0:ℚ)≤r by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hbound ha
  nlinarith [hrmargin,hgap',hmul]

#print axioms sharp_persistent_rate
end A1