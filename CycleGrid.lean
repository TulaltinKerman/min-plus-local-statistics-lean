import Eigen

namespace A1
variable {A ι : Type} [Fintype ι] [Nonempty ι]

/-- Follow attaining predecessors in an exact min-plus eigenvector. A repeated
vertex among d+1 consecutive vertices gives an integral multiple of lam of order
at most d, since the potential differences telescope. -/
theorem eigenvalue_grid (X : Mat ι) (q : ℤ) (lam : ℚ) (V : ι → ℚ)
    (hX : ∀ i j, OnGrid q (X i j))
    (hV : ∀ j, V j=minOver (fun i => V i+X i j-lam)) :
    ∃ r : ℕ, 0<r ∧ r≤Fintype.card ι ∧ OnGrid (q*(r:ℤ)) lam := by
  classical
  have hex (j : ι) : ∃ i, V j=V i+X i j-lam := by
    obtain ⟨i,hi⟩ := minOver_attained (fun i => V i+X i j-lam)
    exact ⟨i,(hV j).trans hi⟩
  let pred : ι → ι := fun j => Classical.choose (hex j)
  have hp (j : ι) : V j=V (pred j)+X (pred j) j-lam := Classical.choose_spec (hex j)
  let x : ℕ → ι := fun n => (pred^[n]) (Classical.choice ‹Nonempty ι›)
  have hx (n : ℕ) : x (n+1)=pred (x n) := by simp [x,Function.iterate_succ_apply']
  let f : Fin (Fintype.card ι+1) → ι := fun i => x i.val
  have hn : ¬ Function.Injective f := by
    intro hi
    have hh := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin] at hh
    omega
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨i,j,he,hne⟩ := hn
  have hh : i.val≠j.val := fun h => hne (Fin.ext h)
  have hrep : ∃ a b : ℕ, a<b ∧ b≤Fintype.card ι ∧ x a=x b := by
    rcases lt_or_gt_of_ne hh with h | h
    · exact ⟨i.val,j.val,h,Nat.le_of_lt_succ j.isLt,he⟩
    · exact ⟨j.val,i.val,h,Nat.le_of_lt_succ i.isLt,he.symm⟩
  obtain ⟨a,b,hab,hb,he⟩ := hrep
  have htel (n : ℕ) : OnGrid q ((n:ℚ)*lam+V (x a)-V (x (a+n))) := by
    induction n with
    | zero => refine ⟨0,?_⟩; simp
    | succ n ih =>
      have hstep := hp (x (a+n))
      rw [← hx] at hstep
      have hgrid := hX (x (a+n+1)) (x (a+n))
      have h := onGrid_add q ih hgrid
      have hcalc : (↑(n+1):ℚ)*lam+V (x a)-V (x (a+(n+1))) =
          (n:ℚ)*lam+V (x a)-V (x (a+n))+X (x (a+n+1)) (x (a+n)) := by
        rw [← Nat.add_assoc]
        push_cast
        linarith
      rw [hcalc]
      exact h
  have h := htel (b-a)
  rw [show a+(b-a)=b by omega,he] at h
  have hgrid : OnGrid q (((b-a:ℕ):ℚ)*lam) := by
    simpa using h
  obtain ⟨z,hz⟩ := hgrid
  refine ⟨b-a,by omega,by omega,z,?_⟩
  push_cast
  push_cast at hz
  linarith [show (q:ℚ)*(↑b-↑a)*lam = (q:ℚ)*((↑b-↑a)*lam) by ring]

theorem period_grid_d (M : RationalMachine A ι) (t : Word A) :
    ∃ r : ℕ, 0<r ∧ r≤Fintype.card ι ∧ OnGrid (M.q*(r:ℤ)) (M.period.phi t) := by
  classical
  cases ht : wordMat M.M t with
  | none =>
    have hnil : t=[] := by
      cases t with
      | nil => rfl
      | cons a as =>
        simp [wordMat] at ht
        cases hh : wordMat M.M as <;> simp [optMul,hh] at ht
    subst t
    refine ⟨1,by omega,Fintype.card_pos,0,?_⟩
    simp [M.period.empty]
  | some X =>
    have hX := wordMat_grid M.M M.q M.grid t X ht
    obtain ⟨V,hV⟩ := periodic_eigenvector M t X ht
    exact eigenvalue_grid X M.q (M.period.phi t) V hX hV

#print axioms eigenvalue_grid
#print axioms period_grid_d
end A1