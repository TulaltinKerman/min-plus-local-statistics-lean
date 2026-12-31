import Windows

namespace A1
variable {A : Type*}

def contextAfter (p : Word A) : Word A → Word A
  | [] => p
  | a :: as => contextAfter (advance p a) as

theorem contextAfter_length (p xs : Word A) :
    (contextAfter p xs).length = p.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons a as ih => simp only [contextAfter, ih, advance_length]

theorem contextAfter_append (p u v : Word A) :
    contextAfter p (u++v) = contextAfter (contextAfter p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, contextAfter, ih]

theorem windowsFrom_append (p u v : Word A) :
    windowsFrom p (u++v) =
      windowsFrom p u ++ windowsFrom (contextAfter p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, windowsFrom, contextAfter, ih]

theorem contextAfter_endsIn (p P xs : Word A) (h : EndsIn p P) :
    EndsIn (contextAfter p xs) (P++xs) := by
  induction xs generalizing p P with
  | nil => simpa [contextAfter] using h
  | cons a as ih =>
    simpa [contextAfter, List.append_assoc] using ih (advance p a) (P++[a]) (endsIn_advance p P a h)

theorem endsIn_unique {p q P : Word A} (hp : EndsIn p P) (hq : EndsIn q P)
    (hlen : p.length=q.length) : p=q := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hq
  exact List.append_inj_right' (hx.symm.trans hy) hlen

theorem endsIn_trans {p q w : Word A} (hp : EndsIn p q) (hq : EndsIn q w) :
    EndsIn p w := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hq
  exact ⟨y++x, by simp [hy,hx,List.append_assoc]⟩

theorem contextAfter_loop (p w : Word A) (h : EndsIn p w) :
    contextAfter p w = p := by
  apply endsIn_unique (contextAfter_endsIn p p w ⟨[],by simp⟩)
  · obtain ⟨x,hx⟩ := h
    exact ⟨p++x,by simp [hx,List.append_assoc]⟩
  · exact contextAfter_length p w

theorem contextAfter_pow_loop (p t : Word A) (h : contextAfter p t=p) (n : ℕ) :
    contextAfter p (powWord t n)=p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powWord_succ,contextAfter_append,ih,h]

theorem windowsFrom_pow_loop (p t : Word A) (h : contextAfter p t=p) (n : ℕ) :
    windowsFrom p (powWord t n) = powWord (windowsFrom p t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [powWord_succ,windowsFrom_append,contextAfter_pow_loop p t h n,ih,powWord_succ]

theorem count_powWord {J : Type*} [BEq J] [LawfulBEq J] (z : J) (t : List J) (n : ℕ) :
    (powWord t n).count z = n * t.count z := by
  induction n with
  | zero => simp
  | succ n ih => simp [powWord_succ,List.count_append,ih,Nat.succ_mul]

theorem equal_loop_counts [DecidableEq A] (p t u : Word A)
    (ht : contextAfter p t=p) (hu : contextAfter p u=p) (r : ℕ) (z : Word A) :
    (windowsFrom p (powWord (t++u) r)).count z =
      (windowsFrom p (powWord t r++powWord u r)).count z := by
  have htu : contextAfter p (t++u)=p := by rw [contextAfter_append,ht,hu]
  rw [windowsFrom_pow_loop p (t++u) htu r, windowsFrom_append p t u, ht,
    windowsFrom_append p (powWord t r) (powWord u r), contextAfter_pow_loop p t ht r,
    windowsFrom_pow_loop p t ht r, windowsFrom_pow_loop p u hu r]
  simp [count_powWord, List.count_append, Nat.mul_add]

theorem windowList_append_prefix (m : ℕ) (P w : Word A) (h : m ≤ P.length) :
    windowList m (P++w) =
      windowList m P ++ windowsFrom (contextAfter (P.take m) (P.drop m)) w := by
  unfold windowList
  rw [List.take_append_of_le_length h,List.drop_append_of_le_length h, windowsFrom_append]

/-- Equal counts at every order j≤k for the two loop words of A1 equation (6).
The common prefix supplies the full initial context, including short loops. -/
theorem kAbelian_witness [DecidableEq A] (p t u : Word A)
    (ht : EndsIn p t) (hu : EndsIn p u) (r m : ℕ) (hm : m ≤ p.length) (z : Word A) :
    (windowList m (p++powWord (t++u) r)).count z =
      (windowList m (p++(powWord t r++powWord u r))).count z := by
  let p' := contextAfter (p.take m) (p.drop m)
  have hp' : EndsIn p' p := by
    have h := contextAfter_endsIn (p.take m) (p.take m) (p.drop m) ⟨[],by simp⟩
    rwa [List.take_append_drop] at h
  have h1 : contextAfter p' t = p' := contextAfter_loop p' t (endsIn_trans hp' ht)
  have h2 : contextAfter p' u = p' := contextAfter_loop p' u (endsIn_trans hp' hu)
  rw [windowList_append_prefix m p _ hm,windowList_append_prefix m p _ hm]
  simp only [List.count_append]
  exact congrArg (fun n => (windowList m p).count z+n) (equal_loop_counts p' t u h1 h2 r z)

#print axioms equal_loop_counts
#print axioms kAbelian_witness
end A1
