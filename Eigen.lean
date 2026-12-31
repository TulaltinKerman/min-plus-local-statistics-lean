import Evaluation

namespace A1
variable {A ι : Type} [Fintype ι] [Nonempty ι]

noncomputable def colMin (X : Mat ι) (j : ι) : ℚ := minOver (fun i => X i j)

noncomputable def endVector (M : A → Mat ι) (w : Word A) (j : ι) : ℚ :=
  match wordMat M w with
  | none => 0
  | some X => colMin X j

theorem colMin_mul (X Y : Mat ι) (j : ι) :
    colMin (mpMul X Y) j=minOver (fun k => colMin X k+Y k j) := by
  apply le_antisymm
  · obtain ⟨k,hk⟩ := minOver_attained (fun k => colMin X k+Y k j)
    obtain ⟨i,hi⟩ := minOver_attained (fun i => X i k)
    have hx := minOver_le (fun i => mpMul X Y i j) i
    change colMin (mpMul X Y) j≤mpMul X Y i j at hx
    change colMin X k=X i k at hi
    rw [hk,hi]
    exact le_trans hx (mpMul_le X Y i j k)
  · apply le_minOver
    intro i
    obtain ⟨k,hk⟩ := mpMul_attained X Y i j
    rw [hk]
    have hh := minOver_le (fun k => colMin X k+Y k j) k
    have hi := minOver_le (fun i => X i k) i
    change colMin X k≤X i k at hi
    linarith

theorem endVector_append (M : A → Mat ι) (u t : Word A) (X : Mat ι)
    (ht : wordMat M t=some X) (j : ι) :
    endVector M (u++t) j=minOver (fun i => endVector M u i+X i j) := by
  cases hu : wordMat M u with
  | none => simp [endVector,wordMat_append,hu,ht,optMul,colMin]
  | some Y => simpa [endVector,wordMat_append,hu,ht,optMul] using colMin_mul Y X j

theorem colMin_shift (X : Mat ι) (a : ℚ) (j : ι) :
    colMin (shiftMat X a) j=colMin X j+a := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := minOver_attained (fun i => X i j)
    change colMin X j=X i j at hi
    rw [hi]
    exact minOver_le (fun i => shiftMat X a i j) i
  · apply le_minOver
    intro i
    have h := minOver_le (fun i => X i j) i
    change colMin X j≤X i j at h
    change colMin X j+a≤X i j+a
    linarith

theorem sameClass_vector_diff (M : A → Mat ι) (u v : Word A)
    (h : normWord M u=normWord M v) (j : ι) :
    endVector M u j-endVector M v j=wordCost M u-wordCost M v := by
  cases hu : wordMat M u with
  | none =>
    cases hv : wordMat M v with
    | none => simp [endVector,wordCost,hu,hv]
    | some Y => simp [normWord,hu,hv] at h
  | some X =>
    cases hv : wordMat M v with
    | none => simp [normWord,hu,hv] at h
    | some Y =>
      have he : normalize X=normalize Y := by simpa [normWord,hu,hv] using h
      have hz := congrArg (fun Z => colMin Z j) he
      simp only [normalize,colMin_shift] at hz
      simp [endVector,wordCost,hu,hv]
      linarith

noncomputable def orbitValue (M : RationalMachine A ι) (t : Word A) (n : ℕ) (j : ι) : ℚ :=
  endVector M.M (powWord t n) j-(n:ℚ)*M.period.phi t

theorem orbitValue_step (M : RationalMachine A ι) (t : Word A) (X : Mat ι)
    (ht : wordMat M.M t=some X) (n : ℕ) (j : ι) :
    orbitValue M t (n+1) j=minOver (fun i => orbitValue M t n i+X i j-M.period.phi t) := by
  unfold orbitValue
  rw [powWord_succ,endVector_append M.M _ _ _ ht]
  have h : (n+1:ℕ) = n+1 := rfl
  push_cast
  apply le_antisymm
  · apply le_minOver
    intro i
    have h := minOver_le (fun i => endVector M.M (powWord t n) i+X i j) i
    linarith
  · obtain ⟨i,hi⟩ := minOver_attained (fun i => endVector M.M (powWord t n) i+X i j)
    rw [hi]
    have h := minOver_le (fun i => endVector M.M (powWord t n) i-(n:ℚ)*M.period.phi t+X i j-M.period.phi t) i
    linarith

theorem orbitValue_repeat (M : RationalMachine A ι) (t : Word A)
    (a b : ℕ) (h : normWord M.M (powWord t a)=normWord M.M (powWord t b)) (j : ι) :
    orbitValue M t a j=orbitValue M t b j := by
  have h1 := sameClass_vector_diff M.M _ _ h j
  have h2 := sameClass_period_diff M _ _ h
  rw [M.period.homogeneous t a,M.period.homogeneous t b] at h2
  change (a:ℚ)*M.period.phi t-(b:ℚ)*M.period.phi t =
    wordCost M.M (powWord t a)-wordCost M.M (powWord t b) at h2
  unfold orbitValue
  linarith

#print axioms orbitValue_step
#print axioms orbitValue_repeat

/-- The coordinatewise minimum over one exact additive orbit cycle is a
min-plus eigenvector. -/
theorem eigen_of_periodic_orbit (X : Mat ι) (lam : ℚ) (v : ℕ → ι → ℚ)
    (p : ℕ) (hp : 0<p) (hrep : ∀ j, v p j=v 0 j)
    (hstep : ∀ n j, v (n+1) j=minOver (fun i => v n i+X i j-lam)) :
    ∃ V : ι → ℚ, ∀ j, V j=minOver (fun i => V i+X i j-lam) := by
  letI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  let V : ι → ℚ := fun j => minOver (fun r : Fin p => v r.val j)
  refine ⟨V,?_⟩
  intro j
  apply le_antisymm
  · apply le_minOver
    intro i
    obtain ⟨r,hr⟩ := minOver_attained (fun r : Fin p => v r.val i)
    change V i=v r.val i at hr
    have hnext : V j≤v (r.val+1) j := by
      by_cases h : r.val+1<p
      · exact minOver_le (fun r : Fin p => v r.val j) ⟨r.val+1,h⟩
      · have he : r.val+1=p := by have := r.isLt; omega
        rw [he,hrep]
        exact minOver_le (fun r : Fin p => v r.val j) ⟨0,hp⟩
    have hbound := minOver_le (fun i => v r.val i+X i j-lam) i
    rw [← hstep] at hbound
    linarith
  · obtain ⟨r,hr⟩ := minOver_attained (fun r : Fin p => v r.val j)
    change V j=v r.val j at hr
    have hprev : ∃ k : Fin p, v (k.val+1) j=v r.val j := by
      by_cases hz : r.val=0
      · refine ⟨⟨p-1,by omega⟩,?_⟩
        change v (p-1+1) j=v r.val j
        rw [hz,show p-1+1=p by omega,hrep]
      · refine ⟨⟨r.val-1,by have := r.isLt; omega⟩,?_⟩
        change v (r.val-1+1) j=v r.val j
        congr 1
        omega
    obtain ⟨k,hk⟩ := hprev
    obtain ⟨i,hi⟩ := minOver_attained (fun i => v k.val i+X i j-lam)
    have hV := minOver_le (fun r : Fin p => v r.val i) k
    change V i≤v k.val i at hV
    have hle := minOver_le (fun i => V i+X i j-lam) i
    rw [hstep,hi] at hk
    linarith

theorem periodic_eigenvector (M : RationalMachine A ι) (t : Word A) (X : Mat ι)
    (ht : wordMat M.M t=some X) :
    ∃ V : ι → ℚ, ∀ j, V j=minOver (fun i => V i+X i j-M.period.phi t) := by
  obtain ⟨a,b,hab,_,he⟩ := bounded_period_repeat M t
  let v : ℕ → ι → ℚ := fun n j => orbitValue M t (a+n) j
  have hp : 0<b-a := by omega
  apply eigen_of_periodic_orbit X (M.period.phi t) v (b-a) hp
  · intro j
    dsimp [v]
    rw [show a+(b-a)=b by omega]
    exact (orbitValue_repeat M t a b he j).symm
  · intro n j
    dsimp [v]
    rw [← Nat.add_assoc]
    exact orbitValue_step M t X ht (a+n) j

#print axioms periodic_eigenvector

end A1