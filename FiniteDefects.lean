import ClassDefect

namespace A1
variable {ι A : Type} [Fintype ι] [Nonempty ι]

/-- Finite normalized classes give a uniform bound on representative lengths. -/
noncomputable def classRep (M : RationalMachine A ι) (z : Set.range (normWord M.M)) : Word A :=
  Classical.choose z.property

theorem classRep_eq (M : RationalMachine A ι) (z : Set.range (normWord M.M)) :
    normWord M.M (classRep M z) = z.val := Classical.choose_spec z.property

theorem bounded_representatives (M : RationalMachine A ι) :
    ∃ N : ℕ, ∀ w : Word A, ∃ v : Word A, v.length≤N ∧ normWord M.M v=normWord M.M w := by
  classical
  let S := Set.range (normWord M.M)
  letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
  let lengthSum := ∑ z : S, (classRep M z).length
  refine ⟨lengthSum,?_⟩
  intro w
  let z : S := ⟨normWord M.M w, ⟨w,rfl⟩⟩
  refine ⟨classRep M z, ?_, classRep_eq M z⟩
  exact Finset.single_le_sum (f:=fun z : S => (classRep M z).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)

/-- If k-1 context p admits a defect, choose representatives of its two prefixes
with total length at most 2*(context length + machine-dependent N). -/
theorem short_defect_witness (M : RationalMachine A ι) (N : ℕ)
    (hN : ∀ w : Word A, ∃ v : Word A, v.length≤N ∧ normWord M.M v=normWord M.M w)
    (p t u : Word A) (ht : EndsIn p t) (hu : EndsIn p u)
    (hne : defect M.period t u ≠ 0) :
    ∃ t' u' : Word A, EndsIn p t' ∧ EndsIn p u' ∧
      t'.length+u'.length ≤ 2*(p.length+N) ∧ defect M.period t' u'=defect M.period t u := by
  obtain ⟨x,rfl⟩ := ht
  obtain ⟨y,rfl⟩ := hu
  obtain ⟨x',hx',hxClass⟩ := hN x
  obtain ⟨y',hy',hyClass⟩ := hN y
  refine ⟨x'++p,y'++p,endsIn_append p x',endsIn_append p y',?_,?_⟩
  · simp only [List.length_append]
    omega
  · exact defect_descends M _ _ _ _
      (normWord_append_congr M.M x' p x p hxClass rfl)
      (normWord_append_congr M.M y' p y p hyClass rfl)

/-- Defect values form a finite set; no spectral denominator lemma is required
for existence of a positive machine-dependent separation. -/
theorem finite_defect_range (M : RationalMachine A ι) :
    (Set.range (fun w : Word A × Word A => defect M.period w.1 w.2)).Finite := by
  classical
  let S := Set.range (normWord M.M)
  letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
  let F : S × S → ℚ := fun z => defect M.period (classRep M z.1) (classRep M z.2)
  refine (Set.finite_range F).subset ?_
  rintro d ⟨⟨u,v⟩, rfl⟩
  let x : S := ⟨normWord M.M u,⟨u,rfl⟩⟩
  let y : S := ⟨normWord M.M v,⟨v,rfl⟩⟩
  refine ⟨(x,y), ?_⟩
  exact defect_descends M _ _ u v (classRep_eq M x) (classRep_eq M y)

theorem defect_gap_uniform (M : RationalMachine A ι) :
    ∃ δ : ℚ, 0<δ ∧ ∀ t u, defect M.period t u ≠ 0 → δ ≤ |defect M.period t u| := by
  classical
  let S := Set.range (fun w : Word A × Word A => defect M.period w.1 w.2)
  have hS : S.Finite := finite_defect_range M
  let fs : Finset ℚ := (hS.toFinset.image abs).filter (fun z => 0 < z)
  by_cases h : fs.Nonempty
  · refine ⟨fs.min' h, ?_, ?_⟩
    · exact (Finset.mem_filter.mp (Finset.min'_mem fs h)).2
    · intro t u hne
      apply Finset.min'_le
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_image.mpr ⟨defect M.period t u, hS.mem_toFinset.mpr ⟨(t,u),rfl⟩,rfl⟩
      · exact abs_pos.mpr hne
  · refine ⟨1,by norm_num,?_⟩
    intro t u hne
    have hh : |defect M.period t u| ∈ fs := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_image.mpr ⟨defect M.period t u,hS.mem_toFinset.mpr ⟨(t,u),rfl⟩,rfl⟩,
        abs_pos.mpr hne⟩
    exact False.elim (h ⟨_,hh⟩)

#print axioms bounded_representatives
#print axioms short_defect_witness
#print axioms defect_gap_uniform
end A1
