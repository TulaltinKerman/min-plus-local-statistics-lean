import CycleGrid

namespace A1
variable {A ι : Type} [Fintype ι] [Nonempty ι]

theorem nonzero_grid_gap (q : ℤ) (hq : 0<q) (x : ℚ)
    (hg : OnGrid q x) (hx : x≠0) : 1/(q:ℚ)≤|x| := by
  obtain ⟨z,hz⟩ := hg
  have hqQ : (0:ℚ)<q := by exact_mod_cast hq
  have hz0 : z≠0 := by
    intro h
    rw [h,Int.cast_zero] at hz
    exact hx ((mul_eq_zero.mp hz).resolve_left hqQ.ne')
  have ha : (1:ℤ)≤|z| := by
    rcases lt_or_gt_of_ne hz0 with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have haQ : (1:ℚ)≤|(z:ℚ)| := by exact_mod_cast ha
  rw [← hz,abs_mul,abs_of_pos hqQ] at haQ
  apply (div_le_iff₀ hqQ).2
  linarith [show |x| * (q:ℚ)=(q:ℚ) * |x| by ring]

theorem explicit_defect_gap (M : RationalMachine A ι) (t u : Word A)
    (h : defect M.period t u≠0) :
    1/((M.q:ℚ)*(Fintype.card ι:ℚ)^3) ≤ |defect M.period t u| := by
  obtain ⟨r,hr,hrd,hgr⟩ := period_grid_d M (t++u)
  obtain ⟨s,hs,hsd,hgs⟩ := period_grid_d M t
  obtain ⟨v,hv,hvd,hgv⟩ := period_grid_d M u
  let Q : ℤ := M.q*(r:ℤ)*(s:ℤ)*(v:ℤ)
  have hQ : 0<Q := by dsimp [Q]; exact mul_pos (mul_pos (mul_pos M.q_pos (by exact_mod_cast hr)) (by exact_mod_cast hs)) (by exact_mod_cast hv)
  have h1 : OnGrid Q (M.period.phi (t++u)) := by
    convert grid_scale (M.q*(r:ℤ)) ((s:ℤ)*(v:ℤ)) _ hgr using 1 <;> simp [Q] <;> ring
  have h2 : OnGrid Q (M.period.phi t) := by
    convert grid_scale (M.q*(s:ℤ)) ((r:ℤ)*(v:ℤ)) _ hgs using 1 <;> simp [Q] <;> ring
  have h3 : OnGrid Q (M.period.phi u) := by
    convert grid_scale (M.q*(v:ℤ)) ((r:ℤ)*(s:ℤ)) _ hgv using 1 <;> simp [Q] <;> ring
  have hg : OnGrid Q (defect M.period t u) := by
    unfold defect
    simpa only [sub_eq_add_neg] using onGrid_add Q (onGrid_add Q h1 (onGrid_neg Q h2)) (onGrid_neg Q h3)
  have hgap := nonzero_grid_gap Q hQ _ hg h
  have hqr : (0:ℚ)<M.q := by exact_mod_cast M.q_pos
  have hrd' : (r:ℚ)≤(Fintype.card ι:ℚ) := by exact_mod_cast hrd
  have hsd' : (s:ℚ)≤(Fintype.card ι:ℚ) := by exact_mod_cast hsd
  have hvd' : (v:ℚ)≤(Fintype.card ι:ℚ) := by exact_mod_cast hvd
  have hle : (Q:ℚ)≤(M.q:ℚ)*(Fintype.card ι:ℚ)^3 := by
    dsimp [Q]
    push_cast
    rw [pow_succ,pow_succ,pow_one,← mul_assoc,← mul_assoc]
    gcongr
  exact le_trans (one_div_le_one_div_of_le (by exact_mod_cast hQ) hle) hgap

#print axioms explicit_defect_gap
end A1