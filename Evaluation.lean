import Decision
import Main

namespace A1
variable {A ι : Type} [Fintype ι] [Nonempty ι]

/-- Exact rational evaluation of the periodic value from a repeat of normalized
products. The repeat can be found by finite enumeration of consecutive powers. -/
theorem period_value_of_repeat (M : RationalMachine A ι) (t : Word A)
    (a b : ℕ) (hlt : a<b) (h : normWord M.M (powWord t a)=normWord M.M (powWord t b)) :
    M.period.phi t = (M.c.g (powWord t b)-M.c.g (powWord t a))/((b:ℚ)-(a:ℚ)) := by
  have hd := sameClass_period_diff M _ _ h
  rw [M.period.homogeneous t a,M.period.homogeneous t b] at hd
  have hne : (b:ℚ)-(a:ℚ)≠0 := by exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hlt))
  apply (eq_div_iff hne).2
  linarith [show M.period.phi t*((b:ℚ)-(a:ℚ)) =
    (b:ℚ)*M.period.phi t-(a:ℚ)*M.period.phi t by ring]

theorem bounded_period_repeat (M : RationalMachine A ι) (t : Word A) :
    let S := Set.range (normWord M.M)
    letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
    ∃ a b : ℕ, a<b ∧ b≤Fintype.card S ∧ normWord M.M (powWord t a)=normWord M.M (powWord t b) := by
  classical
  dsimp only
  let S := Set.range (normWord M.M)
  letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
  let f : Fin (Fintype.card S+1) → S := fun i => ⟨normWord M.M (powWord t i.val),⟨_,rfl⟩⟩
  have hn : ¬ Function.Injective f := by
    intro hi
    have hh := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin] at hh
    omega
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨i,j,he,hne⟩ := hn
  have hh : i.val≠j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hh with h | h
  · exact ⟨i.val,j.val,h,Nat.le_of_lt_succ j.isLt, congrArg Subtype.val he⟩
  · exact ⟨j.val,i.val,h,Nat.le_of_lt_succ i.isLt, (congrArg Subtype.val he).symm⟩

#print axioms period_value_of_repeat
#print axioms bounded_period_repeat
end A1