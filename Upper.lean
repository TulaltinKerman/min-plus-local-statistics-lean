import DichotomyLower

namespace A1
open Finset
variable {A : Type} [DecidableEq A]

/-- Nonoverlapping blocks, except the last may be shorter. -/
noncomputable def chunkScore (c : CutCost A) (m : ℕ) (w : Word A) : ℚ :=
  if h : w = [] then 0
  else c.g (w.take (m+1)) + chunkScore c m (w.drop (m+1))
termination_by w.length
decreasing_by
  have hp : 0 < w.length := List.length_pos.mpr h
  simp [List.length_drop]
  omega

@[simp] theorem chunkScore_nil (c : CutCost A) (m : ℕ) : chunkScore c m [] = 0 := by
  rw [chunkScore]
  simp

theorem chunkScore_step (c : CutCost A) (m : ℕ) (w : Word A) (h : w≠[]) :
    chunkScore c m w = c.g (w.take (m+1)) + chunkScore c m (w.drop (m+1)) := by
  rw [chunkScore, dif_neg h]

theorem chunkScore_bounds (c : CutCost A) (m : ℕ) (w : Word A) :
    chunkScore c m w ≤ c.g w ∧
    c.g w ≤ chunkScore c m w + ((w.length:ℚ)/((m:ℚ)+1)+1)*c.C := by
  by_cases h : w=[]
  · subst w
    simp [c.empty, c.C_nonneg]
  · rw [chunkScore_step c m w h]
    by_cases hm : m+1 ≤ w.length
    · have ih := chunkScore_bounds c m (w.drop (m+1))
      have hlo := c.lo (w.take (m+1)) (w.drop (m+1))
      have hhi := c.hi (w.take (m+1)) (w.drop (m+1))
      rw [List.take_append_drop] at hlo hhi
      have hh : ((w.drop (m+1)).length:ℚ) = (w.length:ℚ)-((m:ℚ)+1) := by
        rw [List.length_drop, Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]
      rw [hh] at ih
      have hmQ : (m:ℚ)+1≠0 := by positivity
      have hr : (((w.length:ℚ)-((m:ℚ)+1))/((m:ℚ)+1)+1)*c.C + c.C =
        ((w.length:ℚ)/((m:ℚ)+1)+1)*c.C := by field_simp <;> ring
      constructor
      · linarith [ih.1]
      · linarith [ih.2]
    · have ht : w.take (m+1)=w := List.take_of_length_le (by omega)
      have hd : w.drop (m+1)=[] := List.drop_eq_nil_iff.mpr (by omega)
      rw [ht,hd,chunkScore_nil]
      constructor
      · simp
      · have hz : 0 ≤ ((w.length:ℚ)/((m:ℚ)+1)+1)*c.C := mul_nonneg (by positivity) c.C_nonneg
        linarith
termination_by w.length
decreasing_by
  have hp : 0 < w.length := List.length_pos.mpr h
  simp [List.length_drop]
  omega

/-- Total score over all k residue phases. -/
noncomputable def phaseTotal (c : CutCost A) (m : ℕ) (w : Word A) : ℚ :=
  ∑ i ∈ Finset.range (m+1), chunkScore c m (w.drop i)

theorem phaseTotal_nil (c : CutCost A) (m : ℕ) : phaseTotal c m []=0 := by
  simp [phaseTotal]

theorem phaseTotal_shift (c : CutCost A) (m : ℕ) (w : Word A) (h : w≠[]) :
    phaseTotal c m w = c.g (w.take (m+1)) + phaseTotal c m (w.drop 1) := by
  unfold phaseTotal
  rw [Finset.sum_range_succ']
  rw [Finset.sum_range_succ]
  simp only [List.drop_zero, List.drop_drop]
  have hh := chunkScore_step c m w h
  have hs : (∑ i ∈ range m, chunkScore c m (List.drop (i+1) w)) =
      ∑ i ∈ range m, chunkScore c m (List.drop (1+i) w) := by
    apply sum_congr rfl; intro i _
    rw [Nat.add_comm i 1]
  rw [hs]
  rw [Nat.add_comm 1 m] at *
  linarith

/-- Every nonempty suffix contributes its leading k letters (possibly truncated). -/
def allBlocks (m : ℕ) : Word A → List (Word A)
  | [] => []
  | a :: as => (a::as).take (m+1) :: allBlocks m as

theorem phaseTotal_eq_blocks (c : CutCost A) (m : ℕ) (w : Word A) :
    phaseTotal c m w = ((allBlocks m w).map c.g).sum := by
  induction w with
  | nil => simp [phaseTotal_nil,allBlocks]
  | cons a as ih =>
    rw [phaseTotal_shift c m (a::as) (by simp)]
    simp only [List.drop_succ_cons, List.drop_zero, allBlocks, List.map_cons,List.sum_cons]
    rw [ih]

#print axioms chunkScore_bounds
#print axioms phaseTotal_shift
#print axioms phaseTotal_eq_blocks

theorem allBlocks_short_bound (c : CutCost A) (m : ℕ) (W : ℚ)
    (hshort : ∀ w : Word A, w.length≤m → |c.g w|≤W) (w : Word A) (hw : w.length≤m) :
    |((allBlocks m w).map c.g).sum| ≤ (w.length:ℚ)*W := by
  induction w with
  | nil => simp [allBlocks]
  | cons a as ih =>
    have has : as.length≤m := by simp only [List.length_cons] at hw; omega
    have ht : ((a::as).take (m+1)).length≤m := by
      rw [List.length_take]; exact le_trans (min_le_right _ _) hw
    have hh := abs_le.mp (hshort _ ht)
    have htail := abs_le.mp (ih has)
    simp only [allBlocks, List.map_cons, List.sum_cons,List.length_cons,Nat.cast_succ]
    rw [abs_le]
    constructor <;> linarith [hh.1,hh.2,htail.1,htail.2]

theorem allBlocks_full_error (c : CutCost A) (m : ℕ) (W : ℚ) (hW : 0≤W)
    (hshort : ∀ w : Word A, w.length≤m → |c.g w|≤W) (w : Word A) :
    |((allBlocks m w).map c.g).sum-((blocksRec (m+1) w).map c.g).sum|≤(m:ℚ)*W := by
  induction w with
  | nil => simp [allBlocks,blocksRec,mul_nonneg (Nat.cast_nonneg _) hW]
  | cons a as ih =>
    by_cases h : m+1≤(a::as).length
    · rw [blocksRec_step _ _ (by omega) h]
      simp only [allBlocks,List.map_cons,List.sum_cons,List.drop_succ_cons,List.drop_zero]
      rw [add_sub_add_left_eq_sub]
      exact ih
    · have hw : (a::as).length≤m := by omega
      rw [blocksRec_short _ _ (by omega)]
      simp only [List.map_nil,List.sum_nil,sub_zero]
      exact le_trans (allBlocks_short_bound c m W hshort _ hw)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hW)

noncomputable def headTotal (c : CutCost A) (m : ℕ) (w : Word A) : ℚ :=
  ∑ i ∈ Finset.range (m+1), c.g (w.take i)

theorem headTotal_bound (c : CutCost A) (m : ℕ) (W : ℚ)
    (hshort : ∀ w : Word A, w.length≤m → |c.g w|≤W) (w : Word A) :
    |headTotal c m w|≤((m:ℚ)+1)*W := by
  unfold headTotal
  calc
    |∑ i ∈ Finset.range (m+1), c.g (w.take i)| ≤
      ∑ i ∈ Finset.range (m+1), |c.g (w.take i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (m+1), W := by
      apply Finset.sum_le_sum
      intro i hi
      apply hshort
      exact le_trans (List.length_take_le _ _) (by have h := Finset.mem_range.mp hi; omega)
    _ = _ := by simp [nsmul_eq_mul]

theorem phase_partition_bounds (c : CutCost A) (m : ℕ) (w : Word A) :
    headTotal c m w+phaseTotal c m w ≤ ((m:ℚ)+1)*c.g w ∧
    ((m:ℚ)+1)*c.g w ≤ headTotal c m w+phaseTotal c m w+
      ((w.length:ℚ)+2*((m:ℚ)+1))*c.C := by
  have pointLo (i : ℕ) : c.g (w.take i)+chunkScore c m (w.drop i)≤c.g w := by
    have h1 := (chunkScore_bounds c m (w.drop i)).1
    have h2 := c.lo (w.take i) (w.drop i)
    rw [List.take_append_drop] at h2
    linarith
  have pointHi (i : ℕ) : c.g w≤ c.g (w.take i)+chunkScore c m (w.drop i)+
      ((w.length:ℚ)/((m:ℚ)+1)+2)*c.C := by
    have h1 := (chunkScore_bounds c m (w.drop i)).2
    have h2 := c.hi (w.take i) (w.drop i)
    rw [List.take_append_drop] at h2
    have hlen : ((w.drop i).length:ℚ)≤(w.length:ℚ) := by rw [List.length_drop]; exact_mod_cast Nat.sub_le w.length i
    have hdiv := div_le_div_of_nonneg_right hlen (show (0:ℚ)≤(m:ℚ)+1 by positivity)
    have hmul := mul_le_mul_of_nonneg_right hdiv c.C_nonneg
    linarith
  have lo : (∑ i ∈ Finset.range (m+1), (c.g (w.take i)+chunkScore c m (w.drop i))) ≤
      ∑ _i ∈ Finset.range (m+1), c.g w := Finset.sum_le_sum (fun i _=>pointLo i)
  have hi : (∑ _i ∈ Finset.range (m+1), c.g w) ≤
      ∑ i ∈ Finset.range (m+1), (c.g (w.take i)+chunkScore c m (w.drop i)+
      ((w.length:ℚ)/((m:ℚ)+1)+2)*c.C) := Finset.sum_le_sum (fun i _=>pointHi i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at lo hi
  have hmul : ((m:ℚ)+1)*(((w.length:ℚ)/((m:ℚ)+1)+2)*c.C) =
      ((w.length:ℚ)+2*((m:ℚ)+1))*c.C := by
    have hne : ((m:ℚ)+1)≠0 := by positivity
    field_simp <;> ring
  rw [hmul] at hi
  exact ⟨lo,hi⟩

#print axioms allBlocks_full_error
#print axioms phase_partition_bounds

/-- Averaging all block phases bounds the discrepancy from the weighted full windows. -/
theorem partition_full_bounds (c : CutCost A) (m : ℕ) (W : ℚ) (hW : 0≤W)
    (hshort : ∀ w : Word A, w.length≤m → |c.g w|≤W) (w : Word A) :
    -2*((m:ℚ)+1)*W ≤ ((m:ℚ)+1)*c.g w-((windowList m w).map c.g).sum ∧
    ((m:ℚ)+1)*c.g w-((windowList m w).map c.g).sum ≤
      ((w.length:ℚ)+2*((m:ℚ)+1))*c.C+2*((m:ℚ)+1)*W := by
  have hp := phase_partition_bounds c m w
  have hh := abs_le.mp (headTotal_bound c m W hshort w)
  have hf := abs_le.mp (allBlocks_full_error c m W hW hshort w)
  rw [← phaseTotal_eq_blocks, ← windowList_eq_blocksRec] at hf
  constructor <;> linarith [hp.1,hp.2,hh.1,hh.2,hf.1,hf.2]

theorem factor_weight_equal (m : ℕ) (u v : Word A) (h : FactorEquivalent m u v)
    (g : Word A → ℚ) :
    ((windowList m u).map g).sum = ((windowList m v).map g).sum := by
  apply equal_window_weight m u v _ g
  intro z
  rw [← count_default_eq_decide z (windowList m u), ← count_default_eq_decide z (windowList m v)]
  exact h.2 m le_rfl z

theorem factor_gap_upper (c : CutCost A) (f : Word A → ℚ) (E : ℚ)
    (hEnd : ∀ w, |f w-c.g w|≤E) (m : ℕ) (W : ℚ) (hW : 0≤W)
    (hshort : ∀ w : Word A, w.length≤m → |c.g w|≤W)
    (u v : Word A) (h : FactorEquivalent m u v) :
    |f u-f v| ≤ c.C*(u.length:ℚ)/((m:ℚ)+1)+2*c.C+4*W+2*E := by
  have hu := partition_full_bounds c m W hW hshort u
  have hv := partition_full_bounds c m W hW hshort v
  have he := factor_weight_equal m u v h c.g
  rw [← he, ← h.1] at hv
  have h1 := abs_le.mp (hEnd u)
  have h2 := abs_le.mp (hEnd v)
  have hk : 0 < (m:ℚ)+1 := by positivity
  have hb : |c.g u-c.g v| ≤ c.C*(u.length:ℚ)/((m:ℚ)+1)+2*c.C+4*W := by
    rw [abs_le]
    constructor
    · have hx : -((u.length:ℚ)+2*((m:ℚ)+1))*c.C-4*((m:ℚ)+1)*W ≤
          ((m:ℚ)+1)*(c.g u-c.g v) := by linarith [hu.1,hv.2]
      have hy := (div_le_iff₀ hk).2 (show
        -((u.length:ℚ)+2*((m:ℚ)+1))*c.C-4*((m:ℚ)+1)*W ≤
        (c.g u-c.g v)*((m:ℚ)+1) by simpa [mul_comm] using hx)
      have hz : (-((u.length:ℚ)+2*((m:ℚ)+1))*c.C-4*((m:ℚ)+1)*W)/((m:ℚ)+1) =
        -(c.C*(u.length:ℚ)/((m:ℚ)+1)+2*c.C+4*W) := by field_simp <;> ring
      rw [hz] at hy
      exact hy
    · have hx : (c.g u-c.g v)*((m:ℚ)+1) ≤
          ((u.length:ℚ)+2*((m:ℚ)+1))*c.C+4*((m:ℚ)+1)*W := by linarith [hu.2,hv.1]
      have hy := (le_div_iff₀ hk).2 hx
      have hz : (((u.length:ℚ)+2*((m:ℚ)+1))*c.C+4*((m:ℚ)+1)*W)/((m:ℚ)+1) =
        c.C*(u.length:ℚ)/((m:ℚ)+1)+2*c.C+4*W := by field_simp <;> ring
      rw [hz] at hy
      exact hy
  have hbb := abs_le.mp hb
  apply abs_le.mpr
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,hbb.1,hbb.2]

#print axioms partition_full_bounds
#print axioms factor_gap_upper

end A1