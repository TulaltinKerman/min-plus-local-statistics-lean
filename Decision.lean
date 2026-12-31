import Cutoff
import Bounds

namespace A1
variable {A ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq A]

theorem minimal_rep_prefix_injective (M : RationalMachine A ι) (p : Word A)
    (hmin : ∀ q : Word A, normWord M.M q=normWord M.M p → p.length≤q.length) :
    Function.Injective (fun i : Fin (p.length+1) => normWord M.M (p.take i.val)) := by
  intro i j he
  by_contra hn
  have hij : i.val≠j.val := fun h => hn (Fin.ext h)
  have hcontr (i j : ℕ) (hi : i≤p.length) (hj : j≤p.length) (hlt : i<j)
      (he : normWord M.M (p.take i)=normWord M.M (p.take j)) : False := by
    let q := p.take i ++ p.drop j
    have hclass : normWord M.M q=normWord M.M p := by
      have h := normWord_append_congr M.M (p.take i) (p.drop j) (p.take j) (p.drop j) he rfl
      rw [List.take_append_drop] at h
      exact h
    have hlen := hmin q hclass
    dsimp [q] at hlen
    simp only [List.length_append,List.length_take,List.length_drop,min_eq_left hi] at hlen
    omega
  rcases lt_or_gt_of_ne hij with h | h
  · exact hcontr i.val j.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) h he
  · exact hcontr j.val i.val (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ i.isLt) h he.symm

/-- Every normalized class has a word representative of length at most s-1. -/
theorem short_representatives_card (M : RationalMachine A ι) :
    let S := Set.range (normWord M.M)
    letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
    ∀ w : Word A, ∃ p : Word A, p.length≤Fintype.card S-1 ∧ normWord M.M p=normWord M.M w := by
  classical
  dsimp only
  let S := Set.range (normWord M.M)
  letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
  intro w
  have hex : ∃ n : ℕ, ∃ p : Word A, p.length=n ∧ normWord M.M p=normWord M.M w :=
    ⟨w.length,w,rfl,rfl⟩
  obtain ⟨p,hp,hclass⟩ := Nat.find_spec hex
  have hmin : ∀ q : Word A, normWord M.M q=normWord M.M p → p.length≤q.length := by
    intro q hq
    rw [hp]
    exact Nat.find_min' hex ⟨q,rfl,hq.trans hclass⟩
  let f : Fin (p.length+1) → S := fun i => ⟨normWord M.M (p.take i.val),⟨_,rfl⟩⟩
  have hinj : Function.Injective f := by
    intro i j he
    exact minimal_rep_prefix_injective M p hmin (congrArg Subtype.val he)
  have hn := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at hn
  refine ⟨p,?_,hclass⟩
  change p.length≤Fintype.card S-1
  omega

/-- Finite criterion: it suffices to test all contexts of the chosen order and
only representative prefixes of length at most s-1. -/
theorem suffixAdd_iff_bounded_test (M : RationalMachine A ι) (m : ℕ) :
    let S := Set.range (normWord M.M)
    letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
    SuffixAdd M.period.phi m ↔
      ∀ p x y : Word A, p.length=m → x.length≤Fintype.card S-1 →
        y.length≤Fintype.card S-1 → defect M.period (x++p) (y++p)=0 := by
  classical
  dsimp only
  let S := Set.range (normWord M.M)
  letI : Fintype S := (finite_normWord_range M.M M.q M.q_pos M.R M.T M.col M.row M.grid).fintype
  constructor
  · intro h p x y hp _ _
    unfold defect
    rw [h p hp _ _ (endsIn_append p x) (endsIn_append p y)]
    ring
  · intro h
    apply suffixAdd_of_no_bad M
    intro p hp hb
    obtain ⟨x,y,hne⟩ := hb
    obtain ⟨x',hx',hx⟩ := short_representatives_card M x
    obtain ⟨y',hy',hy⟩ := short_representatives_card M y
    have hd := defect_descends M (x'++p) (y'++p) (x++p) (y++p)
      (normWord_append_congr M.M _ _ _ _ hx rfl) (normWord_append_congr M.M _ _ _ _ hy rfl)
    rw [h p x' y' hp hx' hy'] at hd
    exact hne hd.symm

#print axioms short_representatives_card
#print axioms suffixAdd_iff_bounded_test
end A1