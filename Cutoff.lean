import DichotomyLower

namespace A1
variable {A ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq A]

def BadContext (M : RationalMachine A ι) (p : Word A) : Prop :=
  ∃ x y : Word A, defect M.period (x++p) (y++p) ≠ 0

theorem bad_congr (M : RationalMachine A ι) (p q : Word A)
    (h : normWord M.M p=normWord M.M q) : BadContext M p → BadContext M q := by
  rintro ⟨x,y,hne⟩
  refine ⟨x,y,?_⟩
  rw [← defect_descends M (x++p) (y++p) (x++q) (y++q)
    (normWord_append_congr M.M x p x q rfl h) (normWord_append_congr M.M y p y q rfl h)]
  exact hne

theorem bad_suffix (M : RationalMachine A ι) (p q : Word A)
    (h : BadContext M (p++q)) : BadContext M q := by
  obtain ⟨x,y,hne⟩ := h
  exact ⟨x++p,y++p,by simpa [List.append_assoc] using hne⟩

theorem no_bad_of_suffixAdd (M : RationalMachine A ι) (m : ℕ)
    (h : SuffixAdd M.period.phi m) (p : Word A) (hp : m≤p.length) : ¬ BadContext M p := by
  intro hb
  let q := p.drop (p.length-m)
  have hq : q.length=m := by simp [q,List.length_drop]; omega
  have hh : BadContext M q := by
    apply bad_suffix M (p.take (p.length-m))
    simpa [q] using hb
  obtain ⟨x,y,hn⟩ := hh
  apply hn
  unfold defect
  rw [h q hq _ _ (endsIn_append q x) (endsIn_append q y)]
  ring

theorem suffixAdd_of_no_bad (M : RationalMachine A ι) (m : ℕ)
    (h : ∀ p : Word A, p.length=m → ¬ BadContext M p) : SuffixAdd M.period.phi m := by
  intro p hp t u ht hu
  obtain ⟨x,rfl⟩ := ht
  obtain ⟨y,rfl⟩ := hu
  have hz : defect M.period (x++p) (y++p)=0 := by
    by_contra hn
    exact h p hp ⟨x,y,hn⟩
  unfold defect at hz
  linarith

theorem pump_class (M : RationalMachine A ι) (a b : Word A)
    (h : normWord M.M (a++b)=normWord M.M a) (r : ℕ) :
    normWord M.M (a++powWord b r)=normWord M.M a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [powWord_succ,← List.append_assoc]
    exact (normWord_append_congr M.M _ _ _ _ ih rfl).trans h

theorem bad_prefix_injective (M : RationalMachine A ι) (p : Word A)
    (hb : BadContext M p) (m : ℕ) (hgood : SuffixAdd M.period.phi m) :
    Function.Injective (fun i : Fin (p.length+1) => normWord M.M (p.take i.val)) := by
  intro i j he
  by_contra hn
  have hij : i.val≠j.val := fun h => hn (Fin.ext h)
  have hcontr (i j : ℕ) (hi : i≤p.length) (hj : j≤p.length) (hlt : i<j)
      (he : normWord M.M (p.take i)=normWord M.M (p.take j)) : False := by
    let a := p.take i
    let b := (p.take j).drop i
    let c := p.drop j
    have hab : a++b=p.take j := by
      dsimp [a,b]
      have ht : (p.take j).take i=p.take i := by rw [List.take_take,min_eq_left (Nat.le_of_lt hlt)]
      rw [← ht,List.take_append_drop]
    have hp : (a++b)++c=p := by rw [hab]; exact List.take_append_drop j p
    have hbpos : 0<b.length := by
      simp [b,List.length_drop,List.length_take,min_eq_left hj]
      omega
    have hnorm : normWord M.M (a++b)=normWord M.M a := by rw [hab]; exact he.symm
    let P := (a++powWord b m)++c
    have hclass : normWord M.M p=normWord M.M P := by
      rw [← hp]
      apply normWord_append_congr M.M _ _ _ _ _ rfl
      exact hnorm.trans (pump_class M a b hnorm m).symm
    have hP : BadContext M P := bad_congr M p P hclass hb
    have hlen : m≤P.length := by
      simp only [P,List.length_append,powWord_length]
      have h1 := Nat.mul_le_mul_left m (show 1≤b.length by omega)
      simp at h1
      omega
    exact no_bad_of_suffixAdd M m hgood P hlen hP
  rcases lt_or_gt_of_ne hij with h | h
  · exact hcontr i.val j.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) h he
  · exact hcontr j.val i.val (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ i.isLt) h he.symm

/-- If finite locality occurs at all, it already occurs at context length at most
the number of normalized product classes, including the formal empty class. -/
theorem finite_cutoff (M : RationalMachine A ι) (m : ℕ) (h : SuffixAdd M.period.phi m) :
    let S := Set.range (normWord M.M)
    letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
    SuffixAdd M.period.phi (Fintype.card S) := by
  classical
  dsimp only
  let S := Set.range (normWord M.M)
  letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
  apply suffixAdd_of_no_bad M
  intro p hp hb
  let f : Fin (p.length+1) → S := fun i => ⟨normWord M.M (p.take i.val),⟨_,rfl⟩⟩
  have hinj : Function.Injective f := by
    intro i j he
    apply bad_prefix_injective M p hb m h
    exact congrArg Subtype.val he
  have hn := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at hn
  change p.length=Fintype.card S at hp
  omega

#print axioms finite_cutoff
theorem bad_prefix (M : RationalMachine A ι) (p q : Word A) (h : BadContext M (p++q)) :
    BadContext M p := by
  obtain ⟨x,y,hne⟩ := h
  refine ⟨q++x,q++y,?_⟩
  have h1 := M.period.cyclic (x++p) q
  have h2 := M.period.cyclic (y++p) q
  have h3 := M.period.cyclic ((x++p)++q++(y++p)) q
  simp only [List.append_assoc] at h1 h2 h3 hne ⊢
  unfold defect at hne ⊢
  simp only [List.append_assoc] at hne ⊢
  rw [← h1,← h2]
  intro hz
  apply hne
  linarith [h3]

theorem bad_take (M : RationalMachine A ι) (p : Word A) (hb : BadContext M p) (i : ℕ) :
    BadContext M (p.take i) := by
  apply bad_prefix M (p.take i) (p.drop i)
  simpa using hb

theorem finite_cutoff_sharp [Nonempty A] (M : RationalMachine A ι) (m : ℕ)
    (h : SuffixAdd M.period.phi m) :
    let S := Set.range (normWord M.M)
    letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
    SuffixAdd M.period.phi (Fintype.card S-1) := by
  classical
  dsimp only
  let S := Set.range (normWord M.M)
  letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
  let g : Word A := List.replicate m (Classical.choice ‹Nonempty A›)
  have hg : ¬ BadContext M g := no_bad_of_suffixAdd M m h g (by simp [g])
  apply suffixAdd_of_no_bad M
  intro p hp hb
  let f : Option (Fin (p.length+1)) → S := fun i =>
    match i with
    | none => ⟨normWord M.M g,⟨g,rfl⟩⟩
    | some i => ⟨normWord M.M (p.take i.val),⟨_,rfl⟩⟩
  have hinj : Function.Injective f := by
    intro i j he
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        have hh : normWord M.M g=normWord M.M (p.take j.val) := congrArg Subtype.val he
        exact False.elim (hg (bad_congr M _ _ hh.symm (bad_take M p hb j.val)))
    | some i =>
      cases j with
      | none =>
        have hh : normWord M.M (p.take i.val)=normWord M.M g := congrArg Subtype.val he
        exact False.elim (hg (bad_congr M _ _ hh (bad_take M p hb i.val)))
      | some j =>
        have hh : i=j := bad_prefix_injective M p hb m h (congrArg Subtype.val he)
        rw [hh]
  have hn := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_option,Fintype.card_fin] at hn
  change p.length=Fintype.card S-1 at hp
  omega

#print axioms finite_cutoff_sharp

end A1