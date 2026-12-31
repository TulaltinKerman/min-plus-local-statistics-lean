import DichotomyLower

namespace A1
open Finset
variable {A ι : Type} [Fintype A] [Fintype ι] [Nonempty ι]

theorem grid_scale (q s : ℤ) (x : ℚ) (h : OnGrid q x) : OnGrid (s*q) x := by
  obtain ⟨z,hz⟩ := h
  refine ⟨s*z,?_⟩
  push_cast
  rw [mul_assoc,hz]

theorem grid_den (x : ℚ) : OnGrid (x.den : ℤ) x := by
  refine ⟨x.num,?_⟩
  have hd : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have hx : (x.num:ℚ)/(x.den:ℚ)=x := x.num_div_den
  have hh := (div_eq_iff hd).mp hx
  push_cast
  linarith [show (x.den:ℚ)*x = x*(x.den:ℚ) by ring]

theorem common_grid_finset (s : Finset ℚ) : ∃ q : ℤ, 0<q ∧ ∀ x∈s, OnGrid q x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨q,hq,hqgrid⟩ := ih
    have ha : (0:ℤ)<(a.den:ℤ) := by exact_mod_cast a.den_pos
    refine ⟨(a.den:ℤ)*q,mul_pos ha hq,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [mul_comm]; exact grid_scale _ _ _ (grid_den x)
    · exact grid_scale _ _ _ (hqgrid x hx)

theorem common_machine_grid (M : A → Mat ι) : ∃ q : ℤ, 0<q ∧ ∀ a i j, OnGrid q (M a i j) := by
  classical
  let s := (Finset.univ : Finset (A×ι×ι)).image (fun p => M p.1 p.2.1 p.2.2)
  obtain ⟨q,hq,hg⟩ := common_grid_finset s
  refine ⟨q,hq,?_⟩
  intro a i j
  apply hg
  exact Finset.mem_image.mpr ⟨(a,i,j),Finset.mem_univ _,rfl⟩

/-- A finite alphabet has a uniform entry bound. No nonemptiness of alphabet is needed. -/
theorem machine_magnitude (M : A → Mat ι) : ∃ W : ℚ, 0≤W ∧ ∀ a i j, |M a i j|≤W := by
  let f : A × ι × ι → ℚ := fun p => |M p.1 p.2.1 p.2.2|
  have hfin : (Set.range f).Finite := Set.finite_range f
  obtain ⟨b,hb⟩ := hfin.bddAbove
  refine ⟨max 0 b, le_max_left _ _, ?_⟩
  intro a i j
  exact le_trans (hb ⟨(a,i,j),rfl⟩) (le_max_right _ _)
theorem bounds_of_abs (M : A → Mat ι) (W : ℚ) (h : ∀ a i j, |M a i j|≤W) :
    (∀ a, ColBound (M a) (2*W)) ∧ (∀ a, RowBound (M a) (2*W)) := by
  constructor
  · intro a i j k
    linarith [(abs_le.mp (h a i j)).2,(abs_le.mp (h a k j)).1]
  · intro a i j k
    linarith [(abs_le.mp (h a i j)).2,(abs_le.mp (h a i k)).1]

theorem wordMat_magnitude (M : A → Mat ι) (W : ℚ)
    (h : ∀ a i j, |M a i j|≤W) :
    ∀ w X, wordMat M w=some X → ∀ i j, |X i j|≤(w.length:ℚ)*W := by
  intro w
  induction w with
  | nil => intro X hx; simp [wordMat] at hx
  | cons a as ih =>
    intro X hx i j
    cases hw : wordMat M as with
    | none =>
      have hempty : as=[] := by
        cases as with
        | nil => rfl
        | cons b bs =>
          simp [wordMat] at hw
          cases hbs : wordMat M bs <;> simp [hbs,optMul] at hw
      subst as
      simp [wordMat,optMul] at hx
      subst X
      simpa using h a i j
    | some Y =>
      simp [wordMat, hw, optMul] at hx
      subst X
      obtain ⟨k,hk⟩ := mpMul_attained (M a) Y i j
      rw [hk,abs_le]
      simp only [List.length_cons,Nat.cast_succ]
      constructor <;> linarith [(abs_le.mp (h a i k)).1,(abs_le.mp (h a i k)).2,
        (abs_le.mp (ih Y hw k j)).1,(abs_le.mp (ih Y hw k j)).2]

theorem wordCost_magnitude (M : A → Mat ι) (W : ℚ) (hW : 0≤W)
    (h : ∀ a i j, |M a i j|≤W) (w : Word A) :
    |wordCost M w|≤(w.length:ℚ)*W := by
  cases hx : wordMat M w with
  | none => simp [wordCost,hx,mul_nonneg (Nat.cast_nonneg _) hW]
  | some X =>
    obtain ⟨i,j,hij⟩ := freeMin_attained X
    simpa [wordCost,hx,hij] using wordMat_magnitude M W h w X hx i j

theorem vector_bound (v : ι→ℚ) : ∃ E : ℚ, 0≤E ∧ ∀ i, |v i|≤E := by
  classical
  refine ⟨∑ i, |v i|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro i
  exact Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)

theorem actual_endpoint_error (M : A → Mat ι) (alpha beta : ι→ℚ) :
    ∃ E : ℚ, 0≤E ∧ ∀ w, |endpointCost M alpha beta w-wordCost M w|≤E := by
  obtain ⟨Ea,ha0,ha⟩ := vector_bound alpha
  obtain ⟨Eb,hb0,hb⟩ := vector_bound beta
  refine ⟨Ea+Eb,by linarith,?_⟩
  intro w
  have hh := endpoint_cost_bounds M alpha beta w (-Ea) Ea (-Eb) Eb
    (fun i => abs_le.mp (ha i)) (fun i => abs_le.mp (hb i))
  apply abs_le.mpr
  constructor <;> linarith [hh.1,hh.2]

theorem machine_exists (M : A → Mat ι) :
    ∃ machine : RationalMachine A ι, machine.M=M ∧
      ∃ W : ℚ, 0≤W ∧ ∀ w, |machine.c.g w|≤(w.length:ℚ)*W := by
  obtain ⟨q,hq,hgrid⟩ := common_machine_grid M
  obtain ⟨W,hW,habs⟩ := machine_magnitude M
  have hb := bounds_of_abs M W habs
  let machine : RationalMachine A ι := {
    M:=M, q:=q, q_pos:=hq, R:=2*W, T:=2*W,
    R_nonneg:=by positivity, T_nonneg:=by positivity,
    col:=hb.1, row:=hb.2,grid:=hgrid }
  exact ⟨machine,rfl,W,hW,wordCost_magnitude M W hW habs⟩

#print axioms common_machine_grid
#print axioms actual_endpoint_error
#print axioms machine_exists
end A1
