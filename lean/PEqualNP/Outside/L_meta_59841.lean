import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_59841
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (_d : Bool) (a b : ℕ) : Prop := R a = 0 ∨ R b = 0
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := Or.symm h
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Steps (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {S : Set ℕ} : T ∈ S → Steps m T 0 0 S
  | un {q u : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Steps m T q u (insert (a ^^^ m) S) → Steps m T (q + 1) (u + 1) S
  | bi {q u : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Steps m T q u (insert (op d a b) S) → Steps m T (q + 1) u S
lemma Steps.widen {m T q u : ℕ} {S : Set ℕ} (h : Steps m T q u S) :
    ∀ {S' : Set ℕ}, S ⊆ S' → Steps m T q u S' := by
  induction h with
  | done h => intro _ hs; exact .done (hs h)
  | un ha _ ih => intro _ hs; exact .un (hs ha) (ih (Set.insert_subset_insert hs))
  | bi ha hb _ ih => intro _ hs; exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))
lemma Steps.signCount {m T q u : ℕ} {S : Set ℕ} (h : Steps m T q u S) : u ≤ q := by
  induction h <;> omega
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.steps {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Steps m T k t (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.widen ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (ih.widen ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Steps.liveCount {m T q u : ℕ} {S : Set ℕ} (h : Steps m T q u S) :
    ∃ k t, ∃ S0 : Finset ℕ, k ≤ q ∧ t ≤ u ∧ u + k ≤ q + t ∧ (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k t S0 := by
  induction h with
  | @done S h => exact ⟨0, 0, {T}, le_rfl, le_rfl, le_rfl, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k, t, S1, hk, ht, hc, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, t + 1, insert a (S1.erase (a ^^^ m)), by omega, by omega, by omega, ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, t, S1, by omega, by omega, by omega, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q u S d a b ha hb _ ih =>
    obtain ⟨k, t, S1, hk, ht, hc, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, t, S1, by omega, by omega, by omega, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, t, insert a (insert b (S1.erase (op d a b))), by omega, by omega, by omega, ?_, .bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, t, S1, by omega, by omega, by omega, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def MinB (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop :=
  Live R m T k t S ∧ ∀ q < k, ∀ u ≤ t, ¬ Steps m T q u (C m (S : Set ℕ))
lemma Un.steps {m T a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Steps m T q u (C m (S' : Set ℕ))) :
    Steps m T (q + 1) (u + 1) (C m (S : Set ℕ)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.widen ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.steps {m T a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Steps m T q u (C m (S' : Set ℕ))) :
    Steps m T (q + 1) u (C m (S : Set ℕ)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (hs.widen ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t + 1, ¬ Steps m T q u (C m (S : Set ℕ))) : MinB R m T k t S' :=
  ⟨hl, fun q hq u hu hs => hm (q + 1) (by omega) (u + 1) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t, ¬ Steps m T q u (C m (S : Set ℕ))) : MinB R m T k t S' :=
  ⟨hl, fun q hq u hu hs => hm (q + 1) (by omega) u hu (h.steps hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t + 1, ¬ Steps m T q u (C m (S : Set ℕ))) : a ^^^ m ∉ C m (S : Set ℕ) := by
  intro hg
  apply hm k (by omega) t (by omega)
  refine hl.steps.widen fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t, ¬ Steps m T q u (C m (S : Set ℕ))) : op d a b ∉ C m (S : Set ℕ) := by
  intro hg
  apply hm k (by omega) t le_rfl
  refine hl.steps.widen fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma MinB.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, MinB R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
inductive LiveI (A : ℕ → ℕ → Prop) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : LiveI A m T 0 0 {T}
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} :
      a ≠ b → A a b → LiveI A m T k t (insert (op d a b) U) →
      LiveI A m T (k + 1) t (insert a (insert b U))
  | biUn {k : ℕ} {d : Bool} {a b : ℕ} {U V : Finset ℕ} :
      a ≠ b → A a b → Un m (op d a b) (insert (op d a b) U) V →
      LiveI A m T k 0 V → LiveI A m T (k + 2) 1 (insert a (insert b U))
def AT : ℕ → ℕ → Prop := fun _ _ => True
def AR (R : ℕ → ℕ) : ℕ → ℕ → Prop := fun a b => R a = 0 ∨ R b = 0
lemma LiveI.toLive0 {A : ℕ → ℕ → Prop} {m T k t : ℕ} {S : Finset ℕ} (h : LiveI A m T k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
  | biUn hab _ hu _ ih => exact .bi hab (al0 _ _ _) (hu.live ih)
lemma LiveI.toLiveR {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : LiveI (AR R) m T k t S) : Live R m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab hal ih
  | biUn hab hal hu _ ih => exact .bi hab hal (hu.live ih)
lemma LiveI.mono {A A' : ℕ → ℕ → Prop} {m T k t : ℕ} {S : Finset ℕ}
    (hA : ∀ a b, a ≠ b → A a b → A' a b) (h : LiveI A m T k t S) : LiveI A' m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab (hA _ _ hab hal) ih
  | biUn hab hal hu _ ih => exact .biUn hab (hA _ _ hab hal) hu ih
lemma Live.toLiveI0 {m T k : ℕ} {S : Finset ℕ} (h : Live Z0 m T k 0 S) : LiveI AT m T k 0 S := by
  generalize ht : 0 = t at h
  induction h with
  | stop => exact .stop
  | un => omega
  | bi hab _ _ ih => subst ht; exact .bi hab trivial (ih rfl)
lemma bi_un_swap {m x y a : ℕ} {d : Bool} {U S2 : Finset ℕ} (hxy : x ≠ y) (hoU : op d x y ∉ U)
    (hu : Un m a (insert (op d x y) U) S2) (hao : a ≠ op d x y) :
    ∃ S1', Un m a (insert x (insert y U)) S1' ∧ Bi Z0 d x y S1' S2 := by
  set o := op d x y
  obtain ⟨V, h1, rfl⟩ := hu
  have hoV : o ∈ V := by
    have : o ∈ insert a V := by rw [← h1]; simp
    exact (Finset.mem_insert.1 this).resolve_left (Ne.symm hao)
  have hU : U = insert a (V.erase o) := by
    ext z
    by_cases hz : z = o
    · subst hz; simp [hoU, Ne.symm hao]
    · have : z ∈ insert o U ↔ z ∈ insert a V := by rw [h1]
      simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
      exact this
  refine ⟨insert (a ^^^ m) (insert x (insert y (V.erase o))), ⟨insert x (insert y (V.erase o)), ?_, rfl⟩,
    hxy, insert (a ^^^ m) (V.erase o), ?_, ?_, al0 _ _ _⟩
  · rw [hU]; ext z; simp only [Finset.mem_insert]; tauto
  · ext z; simp only [Finset.mem_insert]; tauto
  · rw [Finset.insert_comm, Finset.insert_erase hoV]
lemma Live.toImm {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, t ≤ 1 →
    MinB Z0 m T k t S →
    LiveI AT m T k t S ∨ (t = 1 ∧ ∃ k0 a S1, k = k0 + 1 ∧ Un m a S S1 ∧ LiveI AT m T k0 0 S1) := by
  intro k t S ht ⟨hl, hmin⟩
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl _ =>
    have ht0 : t = 0 := by omega
    subst ht0
    exact Or.inr ⟨rfl, k, a, insert (a ^^^ m) U, rfl, ⟨U, rfl, rfl⟩, hl.toLiveI0⟩
  | @bi k t d x y U hxy hal hl ih =>
    have hu : Bi Z0 d x y (insert x (insert y U)) (insert (op d x y) U) := ⟨hxy, U, rfl, rfl, hal⟩
    have hoU : op d x y ∉ U := fun h => hu.fresh hl hmin (sub_C _ _ (by simp [h]))
    rcases ih ht (hu.min hl hmin).2 with hI | ⟨rfl, k1, a, S2, rfl, hu2, hI2⟩
    · exact Or.inl (.bi hxy trivial hI)
    · by_cases hao : a = op d x y
      · subst hao; exact Or.inl (.biUn hxy trivial hu2 hI2)
      · obtain ⟨S1', hu', hxy', W, e1, e2, _⟩ := bi_un_swap hxy hoU hu2 hao
        exact Or.inr ⟨rfl, k1 + 1, a, S1', rfl, hu', by rw [e1]; exact .bi hxy' trivial (e2 ▸ hI2)⟩
lemma bi_bi_swap {d0 d : Bool} {a b x y : ℕ} {U S2 : Finset ℕ} (hab : a ≠ b) (hoU : op d0 a b ∉ U)
    (hbi : Bi Z0 d x y (insert (op d0 a b) U) S2) (nx : x ≠ op d0 a b) (ny : y ≠ op d0 a b) :
    ∃ W, insert a (insert b U) = insert x (insert y (insert a (insert b W))) ∧
      Bi Z0 d x y (insert a (insert b U)) (insert a (insert b (insert (op d x y) W))) ∧
      Bi Z0 d0 a b (insert a (insert b (insert (op d x y) W))) S2 := by
  set o := op d0 a b
  obtain ⟨hxy, V, e1, rfl, _⟩ := hbi
  have hoV : o ∈ V := by
    have : o ∈ insert x (insert y V) := by rw [← e1]; simp
    simp only [Finset.mem_insert] at this
    rcases this with h | h | h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
  have hU : U = insert x (insert y (V.erase o)) := by
    ext z
    by_cases hz : z = o
    · subst hz; simp [hoU, Ne.symm nx, Ne.symm ny]
    · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
      simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
      exact this
  refine ⟨V.erase o, ?_, ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, al0 _ _ _⟩,
    ⟨hab, insert (op d x y) (V.erase o), rfl, ?_, al0 _ _ _⟩⟩
  · rw [hU]; ext z; simp only [Finset.mem_insert]; tauto
  · rw [hU]; ext z; simp only [Finset.mem_insert]; tauto
  · ext z; simp only [Finset.mem_insert]; tauto
  · rw [Finset.insert_comm, Finset.insert_erase hoV]
lemma bi_biUn_swap {m : ℕ} {d0 d : Bool} {a b x y : ℕ} {U S2 S3 : Finset ℕ} (hab : a ≠ b) (hoU : op d0 a b ∉ U)
    (hbi : Bi Z0 d x y (insert (op d0 a b) U) S2) (hu : Un m (op d x y) S2 S3)
    (nx : x ≠ op d0 a b) (ny : y ≠ op d0 a b) (np : op d x y ≠ op d0 a b) :
    ∃ S1' S2', Bi Z0 d x y (insert a (insert b U)) S1' ∧ Un m (op d x y) S1' S2' ∧ Bi Z0 d0 a b S2' S3 := by
  set o := op d0 a b
  set p := op d x y
  obtain ⟨hxy, V, e1, rfl, _⟩ := hbi
  obtain ⟨W, eW, rfl⟩ := hu
  have hoV : o ∈ V := by
    have : o ∈ insert x (insert y V) := by rw [← e1]; simp
    simp only [Finset.mem_insert] at this
    rcases this with h | h | h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
  have hoW : o ∈ W := by
    have : o ∈ insert p W := by rw [← eW]; simp [hoV]
    exact (Finset.mem_insert.1 this).resolve_left (Ne.symm np)
  have hU : U = insert x (insert y (V.erase o)) := by
    ext z
    by_cases hz : z = o
    · subst hz; simp [hoU, Ne.symm nx, Ne.symm ny]
    · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
      simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
      exact this
  have hVW : insert p (V.erase o) = insert p (W.erase o) := by
    ext z
    by_cases hz : z = o
    · subst hz; simp [Ne.symm np]
    · have : z ∈ insert p V ↔ z ∈ insert p W := by rw [eW]
      simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, hz, not_false_eq_true, true_and] at this ⊢
      exact this
  refine ⟨insert p (insert a (insert b (V.erase o))), insert (p ^^^ m) (insert a (insert b (W.erase o))),
    ⟨hxy, insert a (insert b (V.erase o)), ?_, rfl, al0 _ _ _⟩,
    ⟨insert a (insert b (W.erase o)), ?_, rfl⟩,
    ⟨hab, insert (p ^^^ m) (W.erase o), ?_, ?_, al0 _ _ _⟩⟩
  · rw [hU]; ext z; simp only [Finset.mem_insert]; tauto
  · have : ∀ X : Finset ℕ, insert p (insert a (insert b X)) = insert a (insert b (insert p X)) := fun X => by
      ext z; simp only [Finset.mem_insert]; tauto
    rw [this, this, hVW]
  · ext z; simp only [Finset.mem_insert]; tauto
  · rw [Finset.insert_comm, Finset.insert_erase hoW]
lemma biUn_bi_swap {m : ℕ} {d0 d : Bool} {a b x y : ℕ} {U S1 S2 : Finset ℕ} (hab : a ≠ b)
    (hoU : op d0 a b ∉ U) (honU : op d0 a b ^^^ m ∉ U) (hone : op d0 a b ^^^ m ≠ op d0 a b)
    (hu : Un m (op d0 a b) (insert (op d0 a b) U) S1) (hbi : Bi Z0 d x y S1 S2)
    (nx : x ≠ op d0 a b) (ny : y ≠ op d0 a b) (nx' : x ≠ op d0 a b ^^^ m) (ny' : y ≠ op d0 a b ^^^ m) :
    ∃ U' S1', Bi Z0 d x y (insert a (insert b U)) (insert a (insert b U')) ∧
      Bi Z0 d0 a b (insert a (insert b U')) S1' ∧ Un m (op d0 a b) S1' S2 := by
  set o := op d0 a b
  obtain ⟨W, eW, rfl⟩ := hu
  obtain ⟨hxy, V, eV, rfl, _⟩ := hbi
  have honW : o ^^^ m ∉ W := by
    intro h
    have : o ^^^ m ∈ insert o U := by rw [eW]; simp [h]
    rcases Finset.mem_insert.1 this with h1 | h1
    · exact hone h1
    · exact honU h1
  have honV : o ^^^ m ∈ V := by
    have : o ^^^ m ∈ insert x (insert y V) := by rw [← eV]; simp
    simp only [Finset.mem_insert] at this
    rcases this with h | h | h
    · exact absurd h.symm nx'
    · exact absurd h.symm ny'
    · exact h
  have hW : W = insert x (insert y (V.erase (o ^^^ m))) := by
    ext z
    by_cases hz : z = o ^^^ m
    · subst hz; simp [honW, Ne.symm nx', Ne.symm ny']
    · have : z ∈ insert (o ^^^ m) W ↔ z ∈ insert x (insert y V) := by rw [eV]
      simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
      exact this
  by_cases hoW : o ∈ W
  · have hoV1 : o ∈ V.erase (o ^^^ m) := by
      rw [hW] at hoW; simp only [Finset.mem_insert] at hoW
      rcases hoW with h | h | h
      · exact absurd h.symm nx
      · exact absurd h.symm ny
      · exact h
    set V2 := (V.erase (o ^^^ m)).erase o
    have hV1 : V.erase (o ^^^ m) = insert o V2 := (Finset.insert_erase hoV1).symm
    have hU : U = insert x (insert y V2) := by
      ext z
      by_cases hz : z = o
      · subst hz; simp [hoU, Ne.symm nx, Ne.symm ny, V2]
      · have : z ∈ insert o U ↔ z ∈ insert o W := by rw [eW]
        rw [hW, hV1] at this
        simp only [Finset.mem_insert, hz, false_or] at this ⊢
        tauto
    refine ⟨insert (op d x y) V2, insert o (insert (op d x y) V2),
      ⟨hxy, insert a (insert b V2), ?_, ?_, al0 _ _ _⟩,
      ⟨hab, insert (op d x y) V2, rfl, rfl, al0 _ _ _⟩,
      ⟨insert o (insert (op d x y) V2), by simp, ?_⟩⟩
    · rw [hU]; ext z; simp only [Finset.mem_insert]; tauto
    · ext z; simp only [Finset.mem_insert]; tauto
    · have : insert (o ^^^ m) (insert o (insert (op d x y) V2)) = insert (op d x y) (insert (o ^^^ m) (insert o V2)) := by
        ext z; simp only [Finset.mem_insert]; tauto
      rw [this, ← hV1, Finset.insert_erase honV]
  · have hU : U = insert x (insert y (V.erase (o ^^^ m))) := by
      ext z
      by_cases hz : z = o
      · subst hz; rw [hW] at hoW; simp [hoU, hoW]
      · have : z ∈ insert o U ↔ z ∈ insert o W := by rw [eW]
        rw [hW] at this
        simp only [Finset.mem_insert, hz, false_or] at this ⊢
        exact this
    refine ⟨insert (op d x y) (V.erase (o ^^^ m)), insert o (insert (op d x y) (V.erase (o ^^^ m))),
      ⟨hxy, insert a (insert b (V.erase (o ^^^ m))), ?_, ?_, al0 _ _ _⟩,
      ⟨hab, insert (op d x y) (V.erase (o ^^^ m)), rfl, rfl, al0 _ _ _⟩,
      ⟨insert (op d x y) (V.erase (o ^^^ m)), rfl, ?_⟩⟩
    · rw [hU]; ext z; simp only [Finset.mem_insert]; tauto
    · ext z; simp only [Finset.mem_insert]; tauto
    · rw [Finset.insert_comm, Finset.insert_erase honV]
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section countProjection
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.stepIm {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q + 1) (u + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q + 1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.stepKill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma MinB.projectCount (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : MinB R m T k t S) :
    ∃ q u, u ≤ t ∧ q + (S.filter (Cst n)).card + t ≤ k + u ∧ Steps n (T &&& n) q u (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, 0, le_rfl, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, u, hu', hq, hs⟩ := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, u, by omega, ?_, hu.stepKill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left ((Cst_neg hn).2 hc), Finset.card_insert_of_notMem (by simp [hf])] at hq
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, u + 1, by omega, ?_, hu.stepIm hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, u, hu', hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, u, hu', ?_, hu.stepKill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, u, hu', ?_, hu.stepKill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, u, hu', ?_, hu.stepIm hs⟩
        rw [ite_eq_right hcb]; omega
end countProjection
lemma MinB.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : MinB R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, u, hu, hq, hs⟩ := h.projectCount (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) u hu hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb]; cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb]; cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ∀ u ≤ t, ¬ Steps m T q u (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ MinB R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ∀ u ≤ t + 1, ¬ Steps m T q u (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ MinB R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ∀ u ≤ 0, ¬ Steps m T q u (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl hm
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih (by simpa using hc') rfl hmin.2 ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ∀ u ≤ t, ¬ Steps m T q u (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ∀ u ≤ t, ¬ Steps m T q u (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, ite_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ∀ u ≤ t, ¬ Steps m T q u (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, ite_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, ite_true, ite_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, ite_true, ite_false]; omega
          · simp only [q1, q2, ite_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, ite_true, ite_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, ite_true, ite_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q2, q3, q4, ite_true, ite_false]; rw [ite_eq_right (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q3, q4, ite_true, ite_false]; rw [ite_eq_right (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, ite_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, ite_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, ite_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, ite_true, ite_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, ite_true, ite_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, ite_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, ite_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, ite_true, ite_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, ite_true, ite_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, ite_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 712
def AA : Nat := 0x7fffff7fffff7dfffffdf7fffff7fffff7bfffffbfffffbdfffffdefffffdffffbef7fffef7bfffed6aaafffdafffdaaafffafffdfff6ab57ffebfff55fff5fffbffed6d5fffab7ffdbfff6d5afffb7ffd6d7ffefff8000000
def HX : Nat := 0x12955500025000255500050002000954a80014000aa000a0004001292a000548002400092a5000480029280010000000000
def HY : Nat := 0x8000008000008200000208000008000008400000400000420000021000002000041080001084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def FPM : Nat := 0x3ffffff
def FULL : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def TG : Nat := 0x7fffff7fffff7dfffffdf7fffff7fffff7bfffffbfffffbdfffffdefffffdffffbef7fffef7bfffed6aaafffdafffdaaafffafffdfff6ab57ffebfff55fff5fffbffed6d5fffab7ffdbfff6d5afffb7ffd6d7ffefff9bbee56
def MM : Nat := 183
def FF : Nat := 0x7fffffffffffffffffffffffffffffffffffffffffffff
def rawP : List Nat := [0x7fffff0000000000000000000000fffffc00003e07fffe0780000000020428004280220442045008e00100214010a44088408a011c004410523042182140042084104390504280870000000021085009085040842141020885430ea5001040a8104068408205422494b400003e014aba078210a000820000000000a200020001fff0030000000004400040003ffe00c40002300018000014200037ffd0d0000fff8082113, 0x3fffff800000000fffffdffff8007fffef0000000000000b8201380280162017802c0001009c004e5002c402f005802000272800b0805e04580263013121013c02600000000421120121120810844820411120410320820851128a7500104228428a59852ad80018cecf004224002000000200002280002fffc000008100000000500005fff80000600000280001bfff0c5800030001617ffe0000104225, 0x1fffffc0fffffdffffbef0000000000000000000700007082a00f000e001800000038802c5401e001c003000100162900780038204a00f000616c00b00140000000084228024228102108a040822280820c810410a4041098086295b0030c6d063373ef0000000084500080000000000182afff8000000002000000800055fff0000000010100002b7ffc0000605afff800016c00000000208449, 0x7fffff00000000000000000000003fffff80000001fffffde000000000000000000000000002008414184241a80428042808500004212090b000850085010a0401085800214010a06900448022404822c045800000001004436b84430002110c8004443004303210a3398021218043193de01081c04418200110e108088606008000180001a800000000000008040000bfff0000000000000c015fff80000000006d00000000016d7ffefff841088e, 0x7fffff00000003fffffbfffffbc00000000000000000000000000000000000200980a0b800000b000b00160200505c002c000160016002c0d68026000098004c04d1017020b80000b00160000000020880c0c080c20442031051878c10840c018c23e18c23e3c8401c004200e08806041220300111018100200001afffc0000000000000060057ffe00000000000000000d6c000000000000006d5afffb7ffc00000000008210f0, 0x1fffffc07fffff7fffff78000000000000000000000000000000000000000000000400221e0001c000001c001c003806ab016000b000058005800b0094c4780021e010f00000038001c00001c0038000000004100703000704187c1c006107f06107f07a003c02003c001001e008800f010078082401c020200e0c002afffc00000000000000000006ab0000000000000000000000d6d5fffab7ffdbfff0000000000000000000001041f00, 0x7fffff00000001fffffdf00000000000000000000000000000000000000000000000000000000000d4a80900009000000900090012004aa058002c000160016002c00000140000500028000000a0005000005000a0000000007e0f80400f800107fe01f01f80001f800000fc0000fc001007e001003f0000f8010403e004201f00d6a80000000000000000000000006ab57ffebfff55fff5fffbffe00000000000000000000000000000000000000207e000, 0x7fffff7fffff7c00000000000000000000000000000000000000000000000000000000000000000096a88e0010e001280e000e001c000000600030000180018003000000180000600030000000c0006000006000c0000000007ff0007ff0007df8000007e00007e000043f00003f000021f800000fc0001f0002087c000843e000d6aaafffdafffdaaafffafffdfff0000000000000000000000000000000000000000000000000000000000000003f80000]
def segsX : List (Nat × Nat) := [(26, 40), (40, 55), (55, 57), (57, 60), (60, 63), (63, 65), (65, 79), (79, 82), (82, 96), (96, 98), (98, 101), (101, 103), (103, 105), (105, 108), (108, 111), (111, 126), (126, 129), (129, 143), (143, 146), (146, 148), (148, 150), (150, 165), (165, 167), (167, 169), (169, 172), (172, 175), (175, 177), (177, 180), (180, 194), (194, 209), (209, 211), (211, 225), (225, 227), (227, 229), (229, 231), (231, 246), (246, 248), (248, 263), (263, 265), (265, 267), (267, 270), (270, 272), (272, 274), (274, 276), (276, 279), (279, 293), (293, 308), (308, 310), (310, 324), (324, 326), (326, 328), (328, 330), (330, 332), (332, 334), (334, 337), (337, 352), (352, 354), (354, 357), (357, 372), (372, 374), (374, 376), (376, 378), (378, 380), (380, 382), (382, 384), (384, 387), (387, 389), (389, 392)]
def segsY : List (Nat × Nat) := [(392, 410), (410, 415), (415, 420), (420, 439), (439, 444), (444, 450), (450, 469), (469, 492), (492, 497), (497, 521), (521, 526), (526, 550), (550, 574), (574, 579), (579, 603), (603, 627), (627, 633), (633, 657), (657, 663), (663, 687), (687, 711)]
def sigV (i : Nat) : Nat := ([2, 1, 0, 5, 4, 3, 7, 6] : List Nat).getD i 0
def sigMapLo : List Nat := [0, 10, 9, 8, 6, 5, 4, 12, 3, 2, 1, 11, 7, 21, 20, 19, 24, 23, 22, 15, 14, 13, 18, 17, 16, 25, 26, 130, 131, 132, 133, 137, 138, 135, 139, 134, 136, 141, 140, 142, 40, 112, 113, 115, 114, 116, 120, 121, 118, 122, 117, 119, 124, 123, 125, 55, 147, 57, 144, 145, 60, 127, 128, 63, 149, 65, 83, 84, 85, 86, 91, 88, 89, 92, 87, 90, 94, 93, 95, 79, 99, 100, 82, 66, 67, 68, 69, 74, 71, 72, 75, 70, 73, 77, 76, 78, 96, 97, 98, 80, 81, 101, 102, 103, 176, 105, 173, 174, 108, 170, 171, 111, 41, 42, 44, 43, 45, 50, 48, 51, 46, 47, 49, 53, 52, 54, 126, 61, 62, 129, 27, 28, 29, 30, 35, 33, 36, 31, 32, 34, 38, 37, 39, 143, 58, 59, 146, 56, 148, 64, 150, 151, 153, 152, 154, 159, 160, 157, 161, 155, 156, 158, 163, 162, 164, 165, 168, 167, 166, 169, 109, 110, 172, 106, 107, 175, 104, 177, 179, 178, 180, 311, 312, 313, 314, 318, 316, 319, 315, 317, 321, 322, 320, 323, 194, 294, 295, 297, 296, 298, 302, 300, 303, 299, 301, 305, 306, 304, 307, 209, 327, 211, 280, 281, 282, 283, 287, 285, 288, 284, 286, 290, 291, 289, 292, 225, 325, 227, 309, 229, 329, 231, 358, 360, 359, 361, 365, 366, 363, 367, 362, 364, 369, 370, 368, 371, 246, 373, 248, 338, 340, 339, 341, 346, 343, 344, 347, 342, 345, 349, 350, 348, 351, 263, 353, 265, 377, 267, 335, 336, 270, 333, 272, 331, 274, 375, 276, 355, 356, 279, 212, 213, 214, 215, 219, 217, 220, 216, 218, 223, 221, 222, 224, 293, 195, 196, 198, 197, 199, 203, 201, 204, 200, 202, 207, 205, 206, 208, 308, 228, 310, 181, 182, 183, 184, 188, 186, 189, 185, 187, 192, 190, 191, 193, 324, 226, 326, 210, 328, 230, 330, 273, 332, 271, 334, 268, 269, 337, 249, 251, 250, 252, 257, 254, 255, 258, 253, 256, 261, 259, 260, 262, 352, 264, 354, 277, 278, 357, 232, 234, 233, 235, 240, 238, 241, 236, 237, 239, 244, 242, 243, 245, 372, 247, 374, 275, 376, 266, 378, 383, 380, 381, 382, 379, 384, 390, 391, 387, 388, 389, 385, 386, 392, 398, 397, 396, 395, 394, 393, 399, 407, 406, 405, 409, 408, 402, 401, 400, 404, 403, 410, 441, 440, 443, 442, 415, 417, 416, 419, 418, 420, 456, 455, 457, 453, 454, 451, 452, 458, 465, 464, 466, 468, 467, 460, 459, 461, 463, 462, 439, 412, 411, 414, 413, 444, 447, 446, 445, 449, 448, 450, 426, 427, 424, 425, 422, 421, 423, 428, 435, 434, 436, 438, 437, 430, 429, 431, 433, 432, 469, 477, 476, 478, 474, 473, 475, 471, 470, 472, 479, 488, 487, 486, 489, 491, 490, 482, 481, 480, 483, 485, 484, 492, 576, 575, 577, 578, 497, 586, 584, 587, 585, 583, 582, 590, 581, 580, 588, 589, 599, 598, 597, 601, 602, 600, 593, 592, 591, 596, 595, 594, 521, 523, 522, 525, 524, 526, 535, 534, 531, 532, 529, 530, 537, 528, 527, 536, 533, 546, 545, 544, 549, 547, 548, 540, 539, 538, 542, 543, 541, 550, 609, 608, 607, 606, 613, 612, 611, 605, 604, 610, 614, 623, 622, 621, 625, 624, 626, 617, 616, 615, 619, 620, 618, 574, 494, 493, 495, 496, 579, 506, 505, 503, 502, 499, 501, 498, 500, 507, 508, 504, 517, 516, 515, 520, 519, 518, 511, 510, 509, 514, 512, 513, 603, 559, 558, 554, 553, 552, 551, 560, 557, 556, 555, 561, 570, 569, 568, 573, 571, 572, 564, 563, 562, 566, 565, 567, 627, 660, 659, 658, 662, 661, 633, 669, 668, 667, 666, 665, 664, 670, 678, 677, 676, 684, 682, 681, 680, 679, 685, 683, 673, 672, 671, 675, 674, 686, 657, 630, 629, 628, 632, 631, 663, 639, 638, 637, 636, 635, 634, 640, 653, 652, 651, 655, 654, 643, 642, 641, 648, 647, 646, 645, 650, 644, 649, 656, 687, 693, 692, 691, 690, 689, 688, 694, 702, 701, 700, 704, 703, 697, 696, 695, 699, 698, 707, 706, 705, 710, 709, 708, 711]
def tau0V (i : Nat) : Nat := ([0, 2, 1, 4, 3, 7, 6, 5] : List Nat).getD i 0
def tau0MapLo : List Nat := [0, 1, 6, 5, 4, 3, 2, 7, 8, 21, 20, 23, 22, 13, 15, 14, 17, 16, 25, 19, 10, 9, 12, 11, 24, 18, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 83, 84, 43, 85, 45, 88, 89, 87, 90, 50, 94, 95, 92, 93, 55, 56, 57, 58, 59, 60, 99, 100, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 41, 42, 44, 86, 48, 46, 47, 49, 91, 53, 54, 51, 52, 96, 97, 98, 61, 62, 101, 102, 103, 104, 105, 109, 110, 108, 106, 107, 111, 311, 312, 114, 313, 116, 316, 315, 317, 321, 121, 322, 323, 319, 320, 126, 127, 128, 129, 294, 295, 297, 133, 300, 299, 301, 305, 138, 306, 307, 303, 304, 143, 144, 145, 146, 327, 148, 149, 150, 338, 152, 340, 154, 343, 344, 342, 345, 349, 160, 350, 351, 347, 348, 165, 166, 167, 353, 169, 170, 171, 172, 335, 336, 175, 333, 177, 355, 356, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 212, 213, 197, 214, 199, 217, 216, 218, 203, 223, 221, 224, 220, 222, 209, 210, 211, 195, 196, 198, 215, 201, 200, 202, 219, 207, 205, 208, 204, 206, 225, 226, 227, 228, 229, 230, 231, 249, 233, 251, 235, 254, 255, 253, 256, 240, 261, 259, 262, 258, 260, 246, 264, 248, 232, 250, 234, 252, 238, 236, 237, 239, 257, 244, 242, 245, 241, 243, 263, 247, 265, 266, 267, 268, 269, 270, 383, 272, 381, 274, 388, 276, 385, 386, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 130, 131, 296, 132, 298, 135, 134, 136, 302, 141, 142, 137, 139, 140, 308, 309, 310, 112, 113, 115, 314, 118, 117, 119, 318, 124, 125, 120, 122, 123, 324, 325, 326, 147, 328, 329, 330, 331, 332, 176, 334, 173, 174, 337, 151, 339, 153, 341, 157, 155, 156, 158, 346, 163, 164, 159, 161, 162, 352, 168, 354, 178, 179, 357, 358, 359, 360, 361, 363, 362, 364, 369, 366, 370, 371, 365, 367, 368, 372, 373, 374, 377, 376, 375, 378, 379, 380, 273, 382, 271, 384, 277, 278, 387, 275, 389, 391, 390, 392, 393, 396, 395, 394, 407, 406, 408, 400, 402, 401, 404, 403, 405, 398, 397, 399, 409, 410, 411, 412, 413, 414, 415, 440, 443, 442, 441, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 416, 419, 418, 417, 444, 445, 446, 447, 448, 449, 450, 453, 454, 451, 452, 465, 464, 466, 467, 460, 459, 461, 463, 462, 456, 455, 457, 458, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 523, 525, 524, 497, 498, 531, 500, 532, 502, 528, 533, 546, 545, 547, 548, 509, 540, 539, 542, 543, 541, 515, 535, 534, 537, 536, 549, 521, 522, 494, 496, 495, 526, 527, 503, 529, 530, 499, 501, 504, 517, 516, 519, 518, 538, 511, 510, 514, 512, 513, 544, 506, 505, 507, 508, 520, 550, 551, 554, 553, 552, 555, 557, 556, 570, 569, 571, 572, 562, 564, 563, 566, 565, 567, 568, 559, 558, 560, 561, 573, 574, 660, 659, 661, 662, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 667, 606, 665, 678, 677, 682, 611, 681, 680, 683, 615, 673, 672, 675, 674, 686, 621, 669, 668, 670, 684, 685, 627, 628, 630, 629, 632, 631, 633, 634, 691, 636, 689, 702, 701, 703, 641, 697, 696, 699, 698, 646, 707, 706, 709, 708, 651, 693, 692, 694, 704, 710, 657, 658, 576, 575, 577, 578, 663, 664, 607, 666, 605, 623, 622, 624, 671, 617, 616, 619, 618, 676, 609, 608, 679, 613, 612, 610, 614, 625, 626, 620, 687, 688, 637, 690, 635, 653, 652, 654, 695, 643, 642, 645, 644, 700, 639, 638, 640, 655, 705, 648, 647, 650, 649, 656, 711]
def rowTbl : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 1, 3, 1, 2, 1, 5, 4, 5, 4, 6, 4, 6, 4, 7, 1, 2, 1, 6, 1, 2, 1, 8, 8, 9, 9, 10, 10, 9, 9, 11, 1, 2, 1, 10, 1, 2, 1, 12, 4, 9, 4, 6, 4, 6, 4, 11, 1, 2, 1, 6, 1, 2, 1, 18, 13, 14, 13, 15, 13, 14, 13, 16, 1, 2, 1, 15, 1, 2, 1, 17, 4, 14, 4, 6, 4, 6, 4, 16, 1, 2, 1, 6, 1, 2, 1, 18, 13, 9, 9, 10, 10, 9, 9, 11, 1, 2, 1, 10, 1, 2, 1, 17, 4, 9, 4, 6, 4, 6, 4, 11, 1, 2, 1, 6, 1, 2, 1, 22, 19, 20, 19, 21, 19, 20, 19, 22, 1, 2, 1, 21, 1, 2, 1, 23, 4, 20, 4, 6, 4, 6, 4, 23, 1, 2, 1, 6, 1, 2, 1, 24, 19, 9, 9, 10, 10, 9, 9, 11, 1, 2, 1, 10, 1, 2, 1, 23, 4, 9, 4, 6, 4, 6, 4, 11, 1, 2, 1, 6, 1, 2, 1, 25, 13, 14, 13, 15, 13, 14, 13, 16, 1, 2, 1, 15, 1, 2, 1, 17, 4, 14, 4, 6, 4, 6, 4, 16, 1, 2, 1, 6, 1, 2, 1, 24, 13, 9, 9, 10, 10, 9, 9, 11, 1, 2, 1, 10, 1, 2, 1, 17, 4, 9, 4, 6, 4, 6, 4, 11, 1, 2, 1, 6, 1, 2, 1]
def kz (Z : Nat) : Nat := (List.range 8).foldr (fun i x =>
  let a := rawP.getD i 0
  let b := Nat.shiftRight a NN
  let z0 := if Z.testBit i then Nat.land (Nat.lor a b) FULL else 0
  let z1 := if Z.testBit (i + 8) then Nat.lor (Nat.land (Nat.xor a FULL) FULL) (Nat.land (Nat.xor b FULL) AA) else 0
  Nat.lor x (Nat.lor z0 z1)) 0
def lz (Z : Nat) : Nat := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : Nat) : Nat := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : Nat) : Nat := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : Nat) : Nat := Nat.land TG (mz Z)
def sigZ (Z : Nat) : Nat := (List.range 8).foldr (fun i acc =>
  let a := if Z.testBit i then 2 ^ sigV i else 0
  let b := if Z.testBit (i + 8) then 2 ^ (sigV i + 8) else 0
  acc ||| a ||| b) 0
def withSig (L : List (Nat × Nat)) : List (Nat × Nat) :=
  L ++ (L.filter (fun e => !Nat.beq (sigZ e.1) e.1)).map (fun e => (sigZ e.1, e.2))
def prM (T : List (Nat × Nat)) (Z : Nat) : List (Nat × Nat) :=
  T.filter (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) && !Nat.beq e.1 Z)
def pOk (Z : Nat) (Q : List (Nat × Nat)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def hbr (H r : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight H r) 1) 1
noncomputable section core
def modSum (r1 r2 : Nat) : Nat :=
  (fun s => Bool.rec (motive := fun _ => Nat) s (Nat.sub s MM) (Nat.ble MM s)) (Nat.add (Nat.pred r1) (Nat.pred r2))
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def wstAux (d : Bool) (l : Nat) (v : List W) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ tw => Nat.xor l tw)
    (fun w _ ih seen tw => (fun p => ih (Nat.lor seen p) (Nat.lor tw (Nat.land seen p))) (sp d l w.s)) v
def wst (d : Bool) (l : Nat) (v : List W) : Nat := wstAux d l v 0 0
def hit (f e : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0))
    false (Nat.beq (Nat.land (Nat.land f e) HX) 0)
def hits (f : Nat) (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun e _ ih => Bool.rec (motive := fun _ => Bool) ih true (hit f e)) m
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) true (hits (flag d l o w) m)) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def col3Aux (m : List Nat) : List Nat → List Nat → List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Bool) (fun _ _ _ => true)
    (fun f _ ih r g b =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (List.rec (motive := fun _ => Bool) false
            (fun _ _ _ => Bool.rec (motive := fun _ => Bool) (ih r g (f :: b)) false (hits f b)) g)
          true
          (Bool.rec (motive := fun _ => Bool) (ih r (f :: g) b) false (hits f g)))
        true
        (Bool.rec (motive := fun _ => Bool) (ih (f :: r) g b) false (hits f r))) m
def col3 (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun f t _ => col3Aux t [f] [] []) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def childW (f : Nat → W → List W → Bool) (g : Nat) (mk : (W → List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  st s (fun s => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (st x (fun x1 => st y (fun y1 => st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h)))) false (Nat.beq s m)) false (Nat.beq s 0))
def putW (m s x y : Nat) (v : List W) (h : W → List W → Bool) : Bool :=
  st s (fun s => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (st x (fun x1 => st y (fun y1 => st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v (h ⟨s, x1, y1, w, 0⟩))))) false (Nat.beq s m)) false (Nat.beq s 0))
def kidsW (c : ((W → List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (W → List W → Bool) → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e)) true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun o r => rm a a r (h o))) (Nat.sub z y)) oa) true (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun o r => rm c' c' r (h o))) (Nat.sub z x)) oc)) (Nat.ble (Nat.succ n) e))) true (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun o r => rm a c' r (h o))) z) oc) oa)
def cv0 (l : Nat) (f : Nat → List W → Bool) (z : Nat) (r : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (f z r) (Nat.beq (cov false l r) l)
def immWrap (F : Nat → Nat → Nat → List W → Bool) (l m g ck : Nat) (z : Nat) (o : W) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (st (Nat.xor o.s m) fun sn =>
          Bool.rec (motive := fun _ => Bool) false
            (ins ⟨sn, o.b, o.a, o.c, 0⟩ v fun v2 =>
              Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) false (child (F (Nat.pred ck) 0) g (fun h => h v2) (Nat.sub z o.c)) (Nat.ble (Nat.succ v.length) ck))
                true
                (child (cv0 l (F (Nat.pred ck) 0)) g (rm o.s o.s v2) z))
            (Nat.beq (Nat.lor (cov false l v) (sp false l sn)) l))
        (Nat.ble v.length ck))
      (Nat.ble 1 ck))
    true
    (F ck 1 z v)
def mid0 (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (oa oc : Bool) (s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) fun z1 =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false (child f g (put m s x y v) (Nat.sub (Nat.sub z1 a.c) c.c)) (Nat.ble (Nat.succ (Nat.succ n)) e))
          true
          (Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) false (child f g (fun h => put m s x y v (fun r => rm a.s a.s r h)) (Nat.sub z1 c.c)) oa)
              true
              (Bool.rec (motive := fun _ => Bool) false (child f g (fun h => put m s x y v (fun r => rm c.s c.s r h)) (Nat.sub z1 a.c)) oc))
            (Nat.ble (Nat.succ n) e)))
        true
        (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (put m s x y v (fun r => rm a.s c.s r (f z1))) oc) oa))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)
def mid1 (F : Nat → Nat → Nat → List W → Bool) (l m g ck e n z : Nat) (v : List W) (a c : W) (oa oc : Bool) (s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) fun z1 =>
      kidsW (childW (immWrap F l m g ck) g) e n z1 a.c c.c a.s c.s oa oc (putW m s x y v))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)
def f0 (h : W → W → Bool → Bool → Nat → Nat → Nat → Bool) (a c : W) (oa oc : Bool) (s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (h a c true true s x y) oc) oa
def f1 (h : W → W → Bool → Bool → Nat → Nat → Nat → Bool) (a c : W) (oa oc : Bool) (s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (h a c false true s x y) oc) (h a c true oc s x y) oa
def f2 (h : W → W → Bool → Bool → Nat → Nat → Nat → Bool) (a c : W) (oa oc : Bool) (s x y : Nat) : Bool := h a c oa oc s x y
def pair (h : W → W → Bool → Bool → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => Bool.rec (motive := fun _ => Bool) (h a c (Nat.beq (Nat.land u q') 0) (Nat.beq (Nat.land u' q) 0) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) true (h a c (Nat.beq (Nat.land u s') u) (Nat.beq (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := List.rec (motive := fun _ => Bool) false (fun c _ jh => Bool.rec (motive := fun _ => Bool) jh true (p c)) xs
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true (scan (h a) r)) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def headN (ts : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun t _ _ => t) ts
def nextTailAux (r : Nat) (ts : List Nat) : Nat → List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun prev => [prev])
    (fun t2 rest ih prev => Bool.rec (motive := fun _ => List Nat) (prev :: t2 :: rest) (ih t2) (hbr t2 r)) ts
def nextTail (r : Nat) (ts : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun t rest _ => nextTailAux r rest t) ts
def pairsT (ts : List Nat) (h : List Nat → X → X → Bool) (xs : List X) : Bool :=
  st (headN ts) fun H => List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => st (modSum a.w.r x.w.r) fun rm => Bool.rec (motive := fun _ => Bool) false (h (nextTail rm ts) a x) (hbr H rm)) r)) xs
def pairsC (H : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hbr H (modSum a.w.r x.w.r))) r)) xs
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def node (h : W → W → Bool → Bool → Nat → Nat → Nat → Bool) (d : Bool) (l e n : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v)
def nodeT (h : List Nat → W → W → Bool → Bool → Nat → Nat → Nat → Bool) (d : Bool) (l e n : Nat) (v : List W) (ts : List Nat) : Bool :=
  (fun xs => Bool.rec (motive := fun _ => Bool) (pairsT ts (fun ts' => pair (f0 (h ts'))) xs)
    (Bool.rec (motive := fun _ => Bool) (pairsT ts (fun ts' => pair (f1 (h ts'))) xs) (pairsT ts (fun ts' => pair (f2 (h ts'))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (fs (mkX d l (wst d l v) v))
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    ((fun n => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (F 0)
          (Bool.rec (motive := fun _ => Bool) false (F 0) (flk l (wst d l v) v col3))
          (Nat.beq (Nat.succ (Nat.succ n)) e))
        (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
        (Nat.beq (Nat.succ n) e))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length)
    (Bool.rec (motive := fun _ => Bool) true (Nat.beq (cov true l v) l) d)
def midSel (F : Nat → Nat → Nat → List W → Bool) (l m g ck t e n z : Nat) (v : List W) : W → W → Bool → Bool → Nat → Nat → Nat → Bool :=
  Bool.rec (motive := fun _ => W → W → Bool → Bool → Nat → Nat → Nat → Bool)
    (mid0 (F ck 0) m g e n z v)
    (mid1 F l m g ck e n z v)
    (pos t)
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool)
      (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
        node (midSel ih l m g (Nat.sub k 1) t (Nat.sub (Nat.sub k t) y) (Nat.pred v.length) z v)
          (pos t) l (Nat.sub (Nat.sub k t) y) v.length v pairsN))
      true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : List Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => List Nat → Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih ts k t z v => Bool.rec (motive := fun _ => Bool)
      (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
        Bool.rec (motive := fun _ => Bool)
          (node (midSel (look l m g K) l m g (Nat.sub k 1) t (Nat.sub (Nat.sub k t) y) (Nat.pred v.length) z v)
            (pos t) l (Nat.sub (Nat.sub k t) y) v.length v pairsN)
          true
          (nodeT (fun ts' => midSel (ih ts') l m g (Nat.sub k 1) t (Nat.sub (Nat.sub k t) y) (Nat.pred v.length) z v)
            (pos t) l (Nat.sub (Nat.sub k t) y) v.length v ts)))
      true (Nat.ble v.length 1)) fuel
def step0Nots (l m g K nH : Nat) (tsAll : List Nat) (k eNot z c0 : Nat) (v r : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => Bool.rec (motive := fun _ => Bool) ih true
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (st (Nat.xor a.s m) fun sn =>
          Bool.rec (motive := fun _ => Bool) false
            (ins ⟨sn, a.b, a.a, a.c, 0⟩ v fun v2 =>
              Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) false (child (look1 l m g K K tsAll (Nat.sub k 1) 0) g (fun h => h v2) (Nat.sub z a.c)) (Nat.ble (Nat.succ v.length) eNot))
                true
                (child (cv0 l (look1 l m g K K tsAll (Nat.sub k 1) 0)) g (rm a.s a.s v2) z))
            (Nat.beq (Nat.lor c0 (sp false l sn)) l))
        (Nat.ble v.length eNot))
      (hbr nH (Nat.pred a.r)))) r
def topC (l m g K H nH : Nat) (ts tsAll : List Nat) (k t z : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool)
            (st (cov false l v) fun c0 => step0Nots l m g K nH tsAll k (Nat.sub k y) z c0 v v)
            false (Nat.beq nH 0))
          (Nat.beq t 1))
        true
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (node (midSel (look1 l m g K K ts) l m g (Nat.sub k 1) t (Nat.sub (Nat.sub k t) y) (Nat.pred v.length) z v)
              (pos t) l (Nat.sub (Nat.sub k t) y) v.length v (fun h xs => pairsC H h (fs xs)))
            (nodeT (fun ts' => midSel (look1 l m g K K ts') l m g (Nat.sub k 1) t (Nat.sub (Nat.sub k t) y) (Nat.pred v.length) z v)
              (pos t) l (Nat.sub (Nat.sub k t) y) v.length v tsAll)
            (Nat.beq H FF))
          false (Nat.beq H 0))))
    true (Nat.ble v.length 1)
def pL (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
def sumc (v : List W) : Nat := List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.add w.c ih) v
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => st w.r fun r => ih fun rs => h (⟨s, a, b, c, r⟩ :: rs)) v
def anySub (d : Bool) (l : Nat) (v : List W) : Nat → (List W → Bool) → Bool := List.rec (motive := fun _ => Nat → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def startv (l m g B K t H nH : Nat) (ts tsAll : List Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H nH ts tsAll K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))
def bit01 (b : Bool) : Nat := bif b then 1 else 0
def mkW (P : List Nat) (s : Nat) : W :=
  let a := pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))
  let b := pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))
  ⟨s, a, b, Nat.lor a b, Nat.succ (Nat.mod s MM)⟩
def avl (P : List Nat) (m : Nat) (L : List Nat) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def PZ (Q : List (Nat × Nat)) : List Nat := Q.map (fun e => mz e.1)
def chk (Q : List (Nat × Nat)) (Z K t H nH : Nat) (ts tsAll : List Nat) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B =>
    frc (avl P m rawP) (fun v => st l fun l => st m fun m => st g fun g => st B fun B =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t H nH ts tsAll r)))
    (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
def ok0 (T : List (Nat × Nat)) (e : Nat × Nat) : Bool :=
  let Q := prM T e.1
  pOk e.1 Q && Nat.ble (e.2 - 1) 15 && (Nat.beq e.2 0 || !chk Q e.1 (e.2 - 1) 0 FF 0 [FF] [FF])
def ok1 (T : List (Nat × Nat)) (e : Nat × Nat) : Bool :=
  let Q := prM T e.1
  pOk e.1 Q && Nat.ble (e.2 - 1) 15 && (Nat.beq e.2 0 || !chk Q e.1 e.2 1 FF FF [FF] [FF])
def ok1T (T : List (Nat × Nat)) (tsAll : List Nat) (e : Nat × Nat) : Bool :=
  let Q := prM T e.1
  pOk e.1 Q && Nat.ble (e.2 - 1) 15 && (Nat.beq e.2 0 || !chk Q e.1 e.2 1 FF FF tsAll tsAll)
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma nsl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [ih]
def twice (d : Bool) (l : ℕ) : List W → ℕ
  | [] => 0
  | w :: t => (sp d l w.s &&& cov d l t) ||| twice d l t
lemma wstAux_bit (d : Bool) (l : ℕ) (v : List W) : ∀ seen tw i,
    (wstAux d l v seen tw).testBit i =
      xor (l.testBit i) (tw.testBit i || (seen.testBit i && (cov d l v).testBit i) || (twice d l v).testBit i) := by
  induction v with
  | nil =>
    intro seen tw i
    simp [wstAux, cov, twice]
  | cons w t ih =>
    intro seen tw i
    change (wstAux d l t (Nat.lor seen (sp d l w.s)) (Nat.lor tw (Nat.land seen (sp d l w.s)))).testBit i = _
    rw [ih]
    have hcov : (cov d l (w :: t)).testBit i = ((sp d l w.s).testBit i || (cov d l t).testBit i) := by
      change (Nat.lor (sp d l w.s) (cov d l t)).testBit i = _; simp
    have htw : (twice d l (w :: t)).testBit i = (((sp d l w.s).testBit i && (cov d l t).testBit i) || (twice d l t).testBit i) := by
      simp [twice]
    rw [hcov, htw]
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and]
    cases l.testBit i <;> cases seen.testBit i <;> cases tw.testBit i <;>
      cases (sp d l w.s).testBit i <;> cases (cov d l t).testBit i <;> cases (twice d l t).testBit i <;> rfl
lemma wst_eq (d : Bool) (l : ℕ) (v : List W) : wst d l v = l ^^^ twice d l v := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold wst; rw [wstAux_bit]; simp
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    simp only [twice, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  rw [wst_eq] at hu
  simp only [nl, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  have : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_comm (f e : ℕ) : hit f e = hit e f := by
  simp only [hit, nl, Nat.and_comm f e]
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [Bool.cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [Bool.cond_true, Bool.cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < P.length, ∀ q u, u ≤ t → q + b j + t < k + u →
    ¬ Steps (P.getD j 0) (T &&& P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : MinB R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, u, hu, hq, hs⟩ := hm.projectCount p1 p2 p3
  have hqb : ¬ q + b j + t < k + u := fun h => hc j hj q u hu h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : MinB R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k t z r S) (hm : MinB R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, st_eq, guard_ok X hr hm hk, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, ite_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (_hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : MinB R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) u hu ?_ (hb.stepIm hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : MinB R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k t z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, Bool.cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [Bool.cond_true, Bool.cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [Bool.cond_true, Bool.cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [Bool.cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, ite_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [Bool.cond_false]; exact ih hn.2 bt
      | true =>
        rw [Bool.cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma col3Aux_true {F : W → ℕ} :
    ∀ (v : List W) (r g b : List ℕ) (col : ℕ → ℕ),
    (g = [] → b = []) →
    (∀ w ∈ v, col w.s ≤ 2) →
    v.Pairwise (fun a c => hit (F c) (F a) = true → col c.s ≠ col a.s) →
    (∀ w ∈ v, ∀ e ∈ r, hit (F w) e = true → col w.s ≠ 0) →
    (∀ w ∈ v, ∀ e ∈ g, hit (F w) e = true → col w.s ≠ 1) →
    (∀ w ∈ v, ∀ e ∈ b, hit (F w) e = true → col w.s ≠ 2) →
    col3Aux (v.map F) r g b = true := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w t ih =>
    intro r g b col hgb hcol hpw hr hg hb
    rw [List.pairwise_cons] at hpw
    have hw : col w.s ≤ 2 := hcol w (by simp)
    have hct : ∀ x ∈ t, col x.s ≤ 2 := fun x hx => hcol x (by simp [hx])
    have e : col3Aux ((w :: t).map F) r g b =
        bif (bif hits (F w) r then false else col3Aux (t.map F) (F w :: r) g b) then true
        else bif (bif hits (F w) g then false else col3Aux (t.map F) r (F w :: g) b) then true
        else match g with | [] => false | _ :: _ => bif hits (F w) b then false else col3Aux (t.map F) r g (F w :: b) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (List.rec (motive := fun _ => Bool) false
            (fun _ _ _ => Bool.rec (motive := fun _ => Bool) (col3Aux (t.map F) r g (F w :: b)) false (hits (F w) b)) g)
          true
          (Bool.rec (motive := fun _ => Bool) (col3Aux (t.map F) r (F w :: g) b) false (hits (F w) g)))
        true
        (Bool.rec (motive := fun _ => Bool) (col3Aux (t.map F) (F w :: r) g b) false (hits (F w) r)) : Bool) = _
      cases g <;> simp only [bR]
    rw [e]
    have h0 : col w.s = 0 → hits (F w) r = false := fun hc => hits_false fun x hx => by
      by_contra h1; rw [Bool.not_eq_false] at h1; exact hr w (by simp) x hx h1 hc
    have h1 : col w.s = 1 → hits (F w) g = false := fun hc => hits_false fun x hx => by
      by_contra h1; rw [Bool.not_eq_false] at h1; exact hg w (by simp) x hx h1 hc
    have h2 : col w.s = 2 → hits (F w) b = false := fun hc => hits_false fun x hx => by
      by_contra h1; rw [Bool.not_eq_false] at h1; exact hb w (by simp) x hx h1 hc
    have ht0 : col w.s = 0 → col3Aux (t.map F) (F w :: r) g b = true := fun hc =>
      ih (F w :: r) g b col hgb hct hpw.2 (fun x hx x' hx' hh => by
        simp only [List.mem_cons] at hx'
        rcases hx' with rfl | hx'
        · exact fun e0 => hpw.1 x hx hh (by omega)
        · exact hr x (by simp [hx]) x' hx' hh)
        (fun x hx => hg x (by simp [hx])) (fun x hx => hb x (by simp [hx]))
    have ht1 : col w.s = 1 → col3Aux (t.map F) r (F w :: g) b = true := fun hc =>
      ih r (F w :: g) b col (by simp) hct hpw.2
        (fun x hx => hr x (by simp [hx]))
        (fun x hx x' hx' hh => by
          simp only [List.mem_cons] at hx'
          rcases hx' with rfl | hx'
          · exact fun e1 => hpw.1 x hx hh (by omega)
          · exact hg x (by simp [hx]) x' hx' hh)
        (fun x hx => hb x (by simp [hx]))
    have ht2 : col w.s = 2 → g ≠ [] → col3Aux (t.map F) r g (F w :: b) = true := fun hc hgne =>
      ih r g (F w :: b) col (fun h => absurd h hgne) hct hpw.2
        (fun x hx => hr x (by simp [hx])) (fun x hx => hg x (by simp [hx]))
        (fun x hx x' hx' hh => by
          simp only [List.mem_cons] at hx'
          rcases hx' with rfl | hx'
          · exact fun e2 => hpw.1 x hx hh (by omega)
          · exact hb x (by simp [hx]) x' hx' hh)
    interval_cases col w.s
    · rw [h0 rfl, ht0 rfl]; rfl
    · rw [h1 rfl, ht1 rfl]; cases (bif hits (F w) r then false else col3Aux (t.map F) (F w :: r) g b) <;> rfl
    · cases g with
      | nil =>
        have hb' : b = [] := hgb rfl
        let col' : ℕ → ℕ := fun x => if col x = 1 then 2 else if col x = 2 then 1 else col x
        have hres : col3Aux (t.map F) r [F w] b = true := by
          refine ih r [F w] b col' (by simp) (fun x hx => ?_) (hpw.2.imp fun {a c} h hh => ?_)
            (fun x hx e he hh => ?_) (fun x hx e he hh => ?_) (fun x hx e he => by simp [hb'] at he)
          · have := hct x hx; dsimp only [col']; split_ifs <;> omega
          · have := h hh; dsimp only [col']; split_ifs <;> omega
          · have := hr x (by simp [hx]) e he hh; dsimp only [col']; split_ifs <;> omega
          · simp only [List.mem_singleton] at he; subst he
            have := hpw.1 x hx hh; dsimp only [col']; split_ifs <;> omega
        have hgw : hits (F w) [] = false := rfl
        rw [hgw, hres]; cases (bif hits (F w) r then false else col3Aux (t.map F) (F w :: r) [] b) <;> rfl
      | cons g0 gs =>
        rw [h2 rfl, ht2 rfl (by simp)]
        cases (bif hits (F w) r then false else col3Aux (t.map F) (F w :: r) (g0 :: gs) b) <;>
          cases (bif hits (F w) (g0 :: gs) then false else col3Aux (t.map F) r (F w :: g0 :: gs) b) <;> rfl
lemma col3_true {F : W → ℕ} {v : List W} {col : ℕ → ℕ}
    (hcol : ∀ w ∈ v, col w.s ≤ 2)
    (hpw : v.Pairwise (fun a c => hit (F c) (F a) = true → col c.s ≠ col a.s)) :
    col3 (v.map F) = true := by
  cases v with
  | nil => rfl
  | cons w t =>
    rw [List.pairwise_cons] at hpw
    have hw : col w.s ≤ 2 := hcol w (by simp)
    let c0 := col w.s
    let col' : ℕ → ℕ := fun x => if col x = c0 then 0 else if col x = 0 then c0 else col x
    change col3Aux (t.map F) [F w] [] [] = true
    refine col3Aux_true t [F w] [] [] col' (fun _ => rfl) (fun x hx => ?_) (hpw.2.imp fun {a c} h hh => ?_)
      (fun x hx e he hh => ?_) (fun _ _ _ he => by simp at he) (fun _ _ _ he => by simp at he)
    · have := hcol x (by simp [hx]); dsimp only [col']; split_ifs <;> omega
    · have := h hh; dsimp only [col']; split_ifs <;> omega
    · simp only [List.mem_singleton] at he; subst he
      have := hpw.1 x hx hh; dsimp only [col', c0] at *; split_ifs <;> omega
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : MinB R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, ite_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : MinB R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := b
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    by_cases hkill : a.c.testBit (5 * j) = true
    · exact hcl j hj q u (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
    · exact hcl j hj (q + 1) (u + 1) (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepIm (X.hP j hj).1 hsol)
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    rw [pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; omega
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : L_meta_59841.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, Bool.cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : MinB R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : MinB R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  cases a <;> simp_all
lemma hbr_eq (H r : ℕ) : hbr H r = H.testBit r := by
  change Nat.beq ((H >>> r) &&& 1) 1 = H.testBit r
  cases h : H.testBit r
  · have : ((H >>> r) &&& 1) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      cases i with
      | zero => simp [h]
      | succ i =>
        rw [Nat.testBit_and, Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]; simp
    rw [this]; rfl
  · have : ((H >>> r) &&& 1) = 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      cases i with
      | zero => simp [h]
      | succ i =>
        rw [Nat.testBit_and, Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]; simp
    rw [this]; rfl
lemma modSum_eq (a b : ℕ) : modSum (a % MM + 1) (b % MM + 1) = (a + b) % MM := by
  have ha : a % MM < MM := Nat.mod_lt a (by decide)
  have hb : b % MM < MM := Nat.mod_lt b (by decide)
  change (Bool.rec (motive := fun _ => ℕ) (a % MM + b % MM) (a % MM + b % MM - MM) (Nat.ble MM (a % MM + b % MM))) = (a + b) % MM
  cases h : Nat.ble MM (a % MM + b % MM) with
  | true =>
    have hle := Nat.le_of_ble_eq_true h
    change a % MM + b % MM - MM = (a + b) % MM
    unfold MM at *; omega
  | false =>
    have hlt : a % MM + b % MM < MM := by
      by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h; simp at h
    change a % MM + b % MM = (a + b) % MM
    rw [Nat.add_mod a b MM, Nat.mod_eq_of_lt hlt]
def Nested : List ℕ → Prop
  | [] => True
  | [_] => True
  | H1 :: H2 :: rest => (∀ r, H2.testBit r = true → H1.testBit r = true) ∧ Nested (H2 :: rest)
def nestedB : List ℕ → Bool
  | [] => true
  | [_] => true
  | H1 :: H2 :: rest => Nat.beq (Nat.land H2 H1) H2 && nestedB (H2 :: rest)
lemma nestedB_ok : ∀ {ts : List ℕ}, nestedB ts = true → Nested ts
  | [], _ => trivial
  | [_], _ => trivial
  | H1 :: H2 :: rest, h => by
    simp only [nestedB, Bool.and_eq_true, Nat.beq_eq] at h
    refine ⟨fun r hr => ?_, nestedB_ok h.2⟩
    have := congrArg (fun x => x.testBit r) h.1
    simp only [nl, Nat.testBit_and, hr, Bool.true_and] at this
    exact this
lemma nested_tail {H : ℕ} {rest : List ℕ} (h : Nested (H :: rest)) : Nested rest := by
  cases rest with
  | nil => trivial
  | cons _ _ => exact h.2
lemma nested_drop {ts : List ℕ} (h : Nested ts) : ∀ j, Nested (ts.drop j) := by
  induction ts with
  | nil => intro j; simp [Nested]
  | cons H rest ih =>
    intro j
    cases j with
    | zero => exact h
    | succ j => exact ih (nested_tail h) j
lemma nested_head_sub {ts : List ℕ} (h : Nested ts) : ∀ {i j r}, i ≤ j →
    (headN (ts.drop j)).testBit r = true → (headN (ts.drop i)).testBit r = true := by
  induction ts with
  | nil => intro i j r _ hr; simp [headN] at hr
  | cons H rest ih =>
    intro i j r hij hr
    cases i with
    | zero =>
      cases j with
      | zero => exact hr
      | succ j =>
        cases rest with
        | nil => simp [headN] at hr
        | cons H2 rest' => exact h.1 r (ih h.2 (Nat.zero_le j) hr)
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact ih (nested_tail h) (by omega) hr
def sc (ts : List ℕ) (r : ℕ) : ℕ := (ts.filter (fun H => H.testBit r)).length
lemma nested_sc_zero {ts : List ℕ} (h : Nested ts) {r : ℕ} (h0 : (headN ts).testBit r = false) : sc ts r = 0 := by
  induction ts with
  | nil => rfl
  | cons H rest ih =>
    have hH : H.testBit r = false := h0
    have hr : ∀ x ∈ rest, x.testBit r = false := by
      cases rest with
      | nil => simp
      | cons H2 rest' =>
        have h2 : H2.testBit r = false := by
          by_contra hc; have := h.1 r (by simpa using hc); rw [hH] at this; simp at this
        have hzero := ih h.2 h2
        simp only [sc, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hzero
        intro x hx; simpa using hzero x hx
    simp only [sc, List.filter_cons, hH, Bool.false_eq_true, ite_false, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx; simp [hr x hx]
lemma nextTail_eq_drop {ts : List ℕ} (h : Nested ts) {r : ℕ} (h0 : (headN ts).testBit r = true) :
    nextTail r ts = ts.drop (sc ts r - 1) := by
  induction ts with
  | nil => simp [headN] at h0
  | cons H rest ih =>
    cases rest with
    | nil =>
      have hH : H.testBit r = true := h0
      simp [nextTail, nextTailAux, sc, hH]
    | cons H2 rest' =>
      have hH : H.testBit r = true := h0
      change (Bool.rec (motive := fun _ => List ℕ) (H :: H2 :: rest') (nextTailAux r rest' H2) (hbr H2 r)) = _
      rw [hbr_eq]
      cases h2 : H2.testBit r with
      | false =>
        have hz := nested_sc_zero h.2 h2
        simp only [sc, List.filter_cons, hH, ite_true, List.length_cons] at hz ⊢
        rw [hz]; rfl
      | true =>
        have ih2 := ih h.2 h2
        have hpos : 0 < sc (H2 :: rest') r := by
          simp only [sc, List.filter_cons, h2, ite_true, List.length_cons]; omega
        have hsc : sc (H :: H2 :: rest') r = sc (H2 :: rest') r + 1 := by
          simp only [sc, List.filter_cons, hH, ite_true, List.length_cons]
        rw [hsc, show sc (H2 :: rest') r + 1 - 1 = (sc (H2 :: rest') r - 1) + 1 by omega, List.drop_succ_cons]
        exact ih2
lemma headN_drop_iff {ts : List ℕ} (h : Nested ts) {r : ℕ} : ∀ j,
    (headN (ts.drop j)).testBit r = true ↔ j < sc ts r := by
  induction ts with
  | nil => intro j; simp [headN, sc]
  | cons H rest ih =>
    intro j
    cases hH : H.testBit r with
    | false =>
      have hz := nested_sc_zero h hH
      rw [hz]
      constructor
      · intro hj
        have := nested_head_sub h (Nat.zero_le j) hj
        simp [headN, hH] at this
      · intro hc; omega
    | true =>
      have hsc : sc (H :: rest) r = sc rest r + 1 := by
        simp only [sc, List.filter_cons, hH, ite_true, List.length_cons]
      rw [hsc]
      cases j with
      | zero => simp [headN, hH]
      | succ j =>
        rw [List.drop_succ_cons, ih (nested_tail h)]; omega
lemma nested_nextTail {ts : List ℕ} (h : Nested ts) {r : ℕ} (h0 : (headN ts).testBit r = true) :
    Nested (nextTail r ts) := by
  rw [nextTail_eq_drop h h0]; exact nested_drop h _
lemma headN_nextTail_sub {ts : List ℕ} (h : Nested ts) {j r : ℕ} (hj : (headN (ts.drop j)).testBit r = true) :
    ∀ r', (headN (nextTail r ts)).testBit r' = true → (headN (ts.drop j)).testBit r' = true := by
  have h0 : (headN ts).testBit r = true := nested_head_sub h (Nat.zero_le j) hj
  have hlt : j < sc ts r := (headN_drop_iff h j).1 hj
  rw [nextTail_eq_drop h h0]
  intro r' hr'
  exact nested_head_sub h (by omega) hr'
lemma sc_nextTail_mem {ts : List ℕ} (h : Nested ts) {r1 r2 : ℕ} (h1 : (headN ts).testBit r1 = true)
    (hle : sc ts r1 ≤ sc ts r2) : (headN (nextTail r1 ts)).testBit r2 = true := by
  have hp : 0 < sc ts r1 := (headN_drop_iff h 0).1 h1
  rw [nextTail_eq_drop h h1, headN_drop_iff h]; omega
lemma sc_nextTail_sub {ts : List ℕ} (h : Nested ts) {r1 r2 : ℕ} (h1 : (headN ts).testBit r1 = true)
    (h2 : (headN ts).testBit r2 = true) (hle : sc ts r1 ≤ sc ts r2) :
    ∀ r', (headN (nextTail r2 ts)).testBit r' = true → (headN (nextTail r1 ts)).testBit r' = true := by
  rw [nextTail_eq_drop h h1, nextTail_eq_drop h h2]
  intro r' hr'
  exact nested_head_sub h (by omega) hr'
def Allow (R : ℕ → ℕ) (H : ℕ) : ℕ → ℕ → Prop :=
  fun a b => R a = 0 ∨ R b = 0 ∨ H.testBit ((a + b) % MM) = true
lemma frontI {R : ℕ → ℕ} {m T : ℕ} {ts : List ℕ} (hN : Nested ts) :
    ∀ {k t : ℕ} {S : Finset ℕ}, t ≤ 1 →
    LiveI (Allow R (headN ts)) m T k t S →
    (∀ q < k, ∀ u ≤ t, ¬ Steps m T q u (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) →
    LiveI (AR R) m T k t S ∨
    (∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ (headN ts).testBit ((a + b) % MM) = true ∧
      Bi Z0 d a b S S1 ∧ LiveI (Allow R (headN (nextTail ((a + b) % MM) ts))) m T k0 t S1) ∨
    (t = 1 ∧ ∃ k0 d a b S1 S2, k = k0 + 2 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ (headN ts).testBit ((a + b) % MM) = true ∧
      Bi Z0 d a b S S1 ∧ Un m (op d a b) S1 S2 ∧ LiveI (Allow R (headN (nextTail ((a + b) % MM) ts))) m T k0 0 S2) := by
  intro k t S ht hl hm
  induction hl with
  | stop => exact Or.inl .stop
  | @bi k t d0 a b U hab hal hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0}
    set o := op d0 a b
    have hfr : o ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega) t le_rfl
      refine hl.toLive0.steps.widen fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hoU : o ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hoR : R o = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ∀ u ≤ t, ¬ Steps m T q u (C m (Q ∪ ((insert o U : Finset ℕ) : Set ℕ))) := by
      intro q hq u hu hs
      refine hm (q + 1) (by omega) u hu (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    have hweak : ∀ H', LiveI (AR R) m T k t (insert o U) → LiveI (Allow R H') m T k t (insert o U) := fun H' h =>
      h.mono fun _ _ _ h1 => h1.imp id Or.inl
    rcases ih ht hm' with h0 | ⟨k0, d, x, y, S2, rfl, hx, hy, hxyH, hbi, hl2⟩ | ⟨rfl, k0, d, x, y, S2, S3, rfl, hx, hy, hxyH, hbi, hu, hl2⟩
    · by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have habH : (headN ts).testBit ((a + b) % MM) = true := by
          rcases hal with h | h | h
          · exact absurd h hW.1
          · exact absurd h hW.2
          · exact h
        exact Or.inr (Or.inl ⟨k, d0, a, b, insert o U, rfl, hW.1, hW.2, habH, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, hweak _ h0⟩)
      · have hAR : AR R a b := by
          by_cases ha0 : R a = 0; · exact Or.inl ha0
          right; by_contra hb0; exact hW ⟨ha0, hb0⟩
        exact Or.inl (.bi hab hAR h0)
    · have nx : x ≠ o := fun e => hx (e ▸ hoR)
      have ny : y ≠ o := fun e => hy (e ▸ hoR)
      by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have habH : (headN ts).testBit ((a + b) % MM) = true := by
          rcases hal with h | h | h
          · exact absurd h hW.1
          · exact absurd h hW.2
          · exact h
        by_cases hle : sc ts ((a + b) % MM) ≤ sc ts ((x + y) % MM)
        · have hsub := sc_nextTail_sub hN habH hxyH hle
          have hmem := sc_nextTail_mem hN habH hle
          obtain ⟨hxy, V, e1, rfl, _⟩ := hbi
          have htail : LiveI (Allow R (headN (nextTail ((a + b) % MM) ts))) m T (k0 + 1) t (insert o U) := by
            rw [e1]
            exact .bi hxy (Or.inr (Or.inr hmem)) (hl2.mono fun _ _ _ h1 => h1.imp id (fun h2 => h2.imp id (hsub _)))
          exact Or.inr (Or.inl ⟨k0 + 1, d0, a, b, insert o U, rfl, hW.1, hW.2, habH, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, htail⟩)
        · have hmem := sc_nextTail_mem (r2 := (a + b) % MM) hN hxyH (by omega)
          obtain ⟨W, _, hbi1, hbi2⟩ := bi_bi_swap hab hoU hbi nx ny
          obtain ⟨_, W', e1, e2, _⟩ := hbi2
          have htail : LiveI (Allow R (headN (nextTail ((x + y) % MM) ts))) m T (k0 + 1) t (insert a (insert b (insert (op d x y) W))) := by
            rw [e1]; exact .bi hab (Or.inr (Or.inr hmem)) (e2 ▸ hl2)
          exact Or.inr (Or.inl ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) W)), rfl, hx, hy, hxyH, hbi1, htail⟩)
      · have hAR : AR R a b := by
          by_cases ha0 : R a = 0; · exact Or.inl ha0
          right; by_contra hb0; exact hW ⟨ha0, hb0⟩
        obtain ⟨W, _, hbi1, hbi2⟩ := bi_bi_swap hab hoU hbi nx ny
        obtain ⟨_, W', e1, e2, _⟩ := hbi2
        have htail : LiveI (Allow R (headN (nextTail ((x + y) % MM) ts))) m T (k0 + 1) t (insert a (insert b (insert (op d x y) W))) := by
          rw [e1]; exact .bi hab (hAR.imp id Or.inl) (e2 ▸ hl2)
        exact Or.inr (Or.inl ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) W)), rfl, hx, hy, hxyH, hbi1, htail⟩)
    · have nx : x ≠ o := fun e => hx (e ▸ hoR)
      have ny : y ≠ o := fun e => hy (e ▸ hoR)
      have np : op d x y ≠ o := fun e => hbi.fresh (hu.live hl2.toLive0)
        (fun q hq u hu' hs => hm' q hq u hu' (hs.widen (C_mono Set.subset_union_right)))
        (sub_C _ _ (by rw [e]; simp))
      by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have habH : (headN ts).testBit ((a + b) % MM) = true := by
          rcases hal with h | h | h
          · exact absurd h hW.1
          · exact absurd h hW.2
          · exact h
        by_cases hle : sc ts ((a + b) % MM) ≤ sc ts ((x + y) % MM)
        · have hsub := sc_nextTail_sub hN habH hxyH hle
          have hmem := sc_nextTail_mem hN habH hle
          obtain ⟨hxy, V, e1, rfl, _⟩ := hbi
          have htail : LiveI (Allow R (headN (nextTail ((a + b) % MM) ts))) m T (k0 + 2) 1 (insert o U) := by
            rw [e1]
            exact .biUn hxy (Or.inr (Or.inr hmem)) hu (hl2.mono fun _ _ _ h1 => h1.imp id (fun h2 => h2.imp id (hsub _)))
          exact Or.inr (Or.inl ⟨k0 + 2, d0, a, b, insert o U, rfl, hW.1, hW.2, habH, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, htail⟩)
        · have hmem := sc_nextTail_mem (r2 := (a + b) % MM) hN hxyH (by omega)
          obtain ⟨S1', S2', hbi1, hu1, hbi2⟩ := bi_biUn_swap hab hoU hbi hu nx ny np
          obtain ⟨_, W', e1, e2, _⟩ := hbi2
          have htail : LiveI (Allow R (headN (nextTail ((x + y) % MM) ts))) m T (k0 + 1) 0 S2' := by
            rw [e1]; exact .bi hab (Or.inr (Or.inr hmem)) (e2 ▸ hl2)
          exact Or.inr (Or.inr ⟨rfl, k0 + 1, d, x, y, S1', S2', rfl, hx, hy, hxyH, hbi1, hu1, htail⟩)
      · have hAR : AR R a b := by
          by_cases ha0 : R a = 0; · exact Or.inl ha0
          right; by_contra hb0; exact hW ⟨ha0, hb0⟩
        obtain ⟨S1', S2', hbi1, hu1, hbi2⟩ := bi_biUn_swap hab hoU hbi hu nx ny np
        obtain ⟨_, W', e1, e2, _⟩ := hbi2
        have htail : LiveI (Allow R (headN (nextTail ((x + y) % MM) ts))) m T (k0 + 1) 0 S2' := by
          rw [e1]; exact .bi hab (hAR.imp id Or.inl) (e2 ▸ hl2)
        exact Or.inr (Or.inr ⟨rfl, k0 + 1, d, x, y, S1', S2', rfl, hx, hy, hxyH, hbi1, hu1, htail⟩)
  | @biUn k d0 a b U V hab hal hu hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0}
    set o := op d0 a b
    have hfr1 : o ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm (k + 1) (by omega) 1 le_rfl
      refine .un (a := o) hg (hl.toLive0.steps.widen fun x hx => ?_)
      have hx' := hu.sub.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr hg
      · exact Or.inr (Or.inl (Or.inr (by simp [hx'])))
    have hfr2 : o ^^^ m ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm (k + 1) (by omega) 0 (by omega)
      refine .bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hl.toLive0.steps.widen fun x hx => ?_)
      have hx' := hu.sub.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | rfl | hx'
      · exact Or.inr hg
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr (by simp [hx'])))
    have hoU : o ∉ U := fun h => hfr1 (Or.inl (Or.inr (by simp [h])))
    have hoR : R o = 0 := by by_contra h; exact hfr1 (Or.inl (Or.inl h))
    have honU : o ^^^ m ∉ U := fun h => hfr2 (Or.inl (Or.inr (by simp [h])))
    have honR : R (o ^^^ m) = 0 := by by_contra h; exact hfr2 (Or.inl (Or.inl h))
    have hone : o ^^^ m ≠ o := by
      intro e
      apply hm (k + 1) (by omega) 0 (by omega)
      refine .bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hl.toLive0.steps.widen fun x hx => ?_)
      have hx' := hu.sub.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | rfl | hx'
      · rw [e]; exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr (by simp [hx'])))
    have hm' : ∀ q < k, ∀ u ≤ 0, ¬ Steps m T q u (C m (Q ∪ (V : Set ℕ))) := by
      intro q hq u hu' hs
      refine hm (q + 2) (by omega) (u + 1) (by omega)
        (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp)))
          (.un (a := o) (Or.inl rfl) (hs.widen ?_)))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inr (Or.inl (Or.inl hx)))
      · have hx' := hu.sub.2 hx; simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (Or.inr (by simp [hx']))))
      · exact Or.inr (Or.inr (Or.inr hx))
    have hweak : ∀ H', LiveI (AR R) m T k 0 V → LiveI (Allow R H') m T k 0 V := fun H' h =>
      h.mono fun _ _ _ h1 => h1.imp id Or.inl
    rcases ih (Nat.zero_le 1) hm' with h0 | ⟨k0, d, x, y, S2, rfl, hx, hy, hxyH, hbi, hl2⟩ | ⟨hc, _⟩
    · by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have habH : (headN ts).testBit ((a + b) % MM) = true := by
          rcases hal with h | h | h
          · exact absurd h hW.1
          · exact absurd h hW.2
          · exact h
        exact Or.inr (Or.inr ⟨rfl, k, d0, a, b, insert o U, V, rfl, hW.1, hW.2, habH, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, hu, hweak _ h0⟩)
      · have hAR : AR R a b := by
          by_cases ha0 : R a = 0; · exact Or.inl ha0
          right; by_contra hb0; exact hW ⟨ha0, hb0⟩
        exact Or.inl (.biUn hab hAR hu h0)
    · have nx : x ≠ o := fun e => hx (e ▸ hoR)
      have ny : y ≠ o := fun e => hy (e ▸ hoR)
      have nx' : x ≠ o ^^^ m := fun e => hx (e ▸ honR)
      have ny' : y ≠ o ^^^ m := fun e => hy (e ▸ honR)
      by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have habH : (headN ts).testBit ((a + b) % MM) = true := by
          rcases hal with h | h | h
          · exact absurd h hW.1
          · exact absurd h hW.2
          · exact h
        by_cases hle : sc ts ((a + b) % MM) ≤ sc ts ((x + y) % MM)
        · have hsub := sc_nextTail_sub hN habH hxyH hle
          have hmem := sc_nextTail_mem hN habH hle
          obtain ⟨hxy, W, e1, rfl, _⟩ := hbi
          have htail : LiveI (Allow R (headN (nextTail ((a + b) % MM) ts))) m T (k0 + 1) 0 V := by
            rw [e1]
            exact .bi hxy (Or.inr (Or.inr hmem)) (hl2.mono fun _ _ _ h1 => h1.imp id (fun h2 => h2.imp id (hsub _)))
          exact Or.inr (Or.inr ⟨rfl, k0 + 1, d0, a, b, insert o U, V, rfl, hW.1, hW.2, habH, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, hu, htail⟩)
        · have hmem := sc_nextTail_mem (r2 := (a + b) % MM) hN hxyH (by omega)
          obtain ⟨U', S1', hbi1, hbi2, hu2⟩ := biUn_bi_swap hab hoU honU hone hu hbi nx ny nx' ny'
          obtain ⟨_, W', e1, e2, _⟩ := hbi2
          have htail : LiveI (Allow R (headN (nextTail ((x + y) % MM) ts))) m T (k0 + 2) 1 (insert a (insert b U')) := by
            rw [e1]; exact .biUn hab (Or.inr (Or.inr hmem)) (e2 ▸ hu2) hl2
          exact Or.inr (Or.inl ⟨k0 + 2, d, x, y, insert a (insert b U'), rfl, hx, hy, hxyH, hbi1, htail⟩)
      · have hAR : AR R a b := by
          by_cases ha0 : R a = 0; · exact Or.inl ha0
          right; by_contra hb0; exact hW ⟨ha0, hb0⟩
        obtain ⟨U', S1', hbi1, hbi2, hu2⟩ := biUn_bi_swap hab hoU honU hone hu hbi nx ny nx' ny'
        obtain ⟨_, W', e1, e2, _⟩ := hbi2
        have htail : LiveI (Allow R (headN (nextTail ((x + y) % MM) ts))) m T (k0 + 2) 1 (insert a (insert b U')) := by
          rw [e1]; exact .biUn hab (hAR.imp id Or.inl) (e2 ▸ hu2) hl2
        exact Or.inr (Or.inl ⟨k0 + 2, d, x, y, insert a (insert b U'), rfl, hx, hy, hxyH, hbi1, htail⟩)
    · omega
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (d : Bool) (l e n : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node h d l e n v go = go (pair (modeF n e h)) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma nodeT_eq (h : List ℕ → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (d : Bool) (l e n : ℕ) (v : List W) (ts : List ℕ) :
    nodeT h d l e n v ts = pairsT ts (fun ts' => pair (modeF n e (h ts'))) (fs (v.map (mkx d l (wst d l v)))) := by
  rw [← mkX_eq]; unfold nodeT modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {a c : W} {oa oc : Bool} {s x y : ℕ}
    (hf : modeF n e h a c oa oc s x y = false) (h0 : ¬ n ≤ e → oa = true ∧ oc = true) (h1 : ¬ n + 1 ≤ e → oa = true ∨ oc = true) :
    h a c oa oc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, bR] at hf
      rcases this with rfl | rfl
      · simpa using hf
      · cases oa <;> simpa using hf
    | true => rw [b1, b2] at hf; exact hf
def dfcB (d d' : Bool) (l o : ℕ) (a c : W) : Bool :=
  bif d' then Nat.beq (Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)) 0
  else Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfcB d d' l o a c) (dfcB d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma putW_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : W → List W → Bool) :
    putW m o.s o.a o.b v h = ins o v (h o) := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [putW, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma kidsW_false {ch : ((W → List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (W → List W → Bool) → Bool}
    (h : kidsW ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun o r => rm a c r (h o))) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun o r => rm c c r (h o))) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun o r => rm a a r (h o))) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kidsW, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun o r => rm a c r (h o))) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun o r => rm c c r (h o))) (Nat.sub z x) = false
    cases ch (fun h => mk (fun o r => rm c c r (h o))) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun o r => rm a a r (h o))) (Nat.sub z y) = false
    cases ch (fun h => mk (fun o r => rm a a r (h o))) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma mid0_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {oa oc : Bool} {d' : Bool}
    (h : mid0 f m g e n z v a c oa oc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    let z1 := z + (a.c &&& c.c) - (opW d' a c).c
    let mk := put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v
    (oa = true → oc = true → mk (fun r => rm a.s c.s r (f z1)) = false) ∧
    (oc = true → n + 1 ≤ e → child f g (fun h => mk (fun r => rm c.s c.s r h)) (z1 - a.c) = false) ∧
    (oa = true → n + 1 ≤ e → child f g (fun h => mk (fun r => rm a.s a.s r h)) (z1 - c.c) = false) ∧
    (n + 2 ≤ e → child f g mk (z1 - a.c - c.c) = false) := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid0, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  simp only [bR] at h
  set z1 := z + (a.c &&& c.c) - (opW d' a c).c
  set mk := put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]
    change _ → mk (fun r => rm a.s c.s r (f z1)) = false
    cases mk (fun r => rm a.s c.s r (f z1)) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → child f g (fun h => mk (fun r => rm c.s c.s r h)) (Nat.sub z1 a.c) = false
    cases child f g (fun h => mk (fun r => rm c.s c.s r h)) (Nat.sub z1 a.c) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → child f g (fun h => mk (fun r => rm a.s a.s r h)) (Nat.sub z1 c.c) = false
    cases child f g (fun h => mk (fun r => rm a.s a.s r h)) (Nat.sub z1 c.c) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → child f g mk (Nat.sub (Nat.sub z1 a.c) c.c) = false
    cases child f g mk (Nat.sub (Nat.sub z1 a.c) c.c) <;> simp
lemma mid1_false {F : ℕ → ℕ → ℕ → List W → Bool} {l m g ck e n z : ℕ} {v : List W} {a c : W} {oa oc : Bool} {d' : Bool}
    (h : mid1 F l m g ck e n z v a c oa oc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kidsW (childW (immWrap F l m g ck) g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s oa oc
      (putW m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid1, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
section sound_extra
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cov_eq_l {t k k' z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S) :
    cov (pos' t) l v = l := by
  apply Nat.eq_of_testBit_eq; intro i
  cases hli : l.testBit i with
  | false =>
    by_contra hc
    obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
    rw [sp_bit, hli] at hw; simp at hw
  | true =>
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
    obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
omit X in
lemma cov_or_not_eq_l {a : W} {v r0 r1 : List W} (hperm : r0.Perm (notW m a :: v))
    (hsub : ∀ w ∈ r1, w ∈ r0) (hcov : cov false l r1 = l) :
    Nat.lor (cov false l v) (sp false l (a.s ^^^ m)) = l := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [no, Nat.testBit_or]
  cases hli : l.testBit i with
  | false =>
    by_contra hc
    rw [Bool.not_eq_false, Bool.or_eq_true] at hc
    rcases hc with h | h
    · obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 h
      rw [sp_bit, hli] at hw; simp at hw
    · rw [sp_bit, hli] at h; simp at h
  | true =>
    have hc1 : (cov false l r1).testBit i = true := by rw [hcov]; exact hli
    obtain ⟨w, hw, hsp⟩ := (cov_bit _ _ _ _).1 hc1
    have hw0 : w ∈ notW m a :: v := hperm.subset (hsub w hw)
    simp only [List.mem_cons] at hw0
    rcases hw0 with rfl | hwv
    · rw [Bool.or_eq_true]; exact Or.inr hsp
    · rw [Bool.or_eq_true]; exact Or.inl ((cov_bit false l i v).2 ⟨w, hwv, hsp⟩)
lemma cv0_ok {k k' z : ℕ} {v : List W} {S : Finset ℕ} {f : ℕ → List W → Bool}
    (hs : StOk P T l k 0 z v S) (hl : Live R m T k' 0 S) (h : cv0 l f z v = false) : f z v = false := by
  have hc : cov false l v = l := cov_eq_l X hs hl
  simp only [cv0, hc, Nat.beq_refl] at h
  exact h
lemma childW_sound {f : ℕ → W → List W → Bool} {z t k k' : ℕ} {o : W} {r : List W} {S : Finset ℕ}
    {mk : (W → List W → Bool) → Bool} (hmk : ∀ h, mk h = h o r)
    (hr : StOk P T l k t z r S) (hm : MinB R m T k' t S) (hk : k' ≤ k) (h : childW f g mk z = false) : f z o r = false := by
  simp only [childW, st_eq, guard_ok X hr hm hk, hmk] at h
  exact h
end sound_extra
section sound_tst
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : MinB R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have hcov_outer : (Bool.rec (motive := fun _ => Bool) true (Nat.beq (cov true l v) l) (pos' t)) = true := by
    cases hp : pos' t with
    | false => rfl
    | true =>
      have hc := cov_eq_l X hs hm.1
      rw [hp] at hc
      simp only [hc, Nat.beq_refl]
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F =
      bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0)
      else bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1))
      else bif Nat.beq (v.length + 2) (k + 1 - t) then (bif flk l (wst (pos' t) l v) v col3 then F 0 else false)
      else F 0 := by
    intro F
    unfold tst
    rw [hcov_outer]
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (F 0)
          (Bool.rec (motive := fun _ => Bool) false (F 0) (flk l (wst (pos' t) l v) v col3))
          (Nat.beq (v.length + 2) (k + 1 - t)))
        (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
          (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
    | false =>
      cases h3 : Nat.beq (v.length + 2) (k + 1 - t) with
      | false => exact ⟨0, fun F => by rw [e, h1, h2, h3]; rfl, Or.inl rfl⟩
      | true =>
        have h3' := Nat.eq_of_beq_eq_true h3
        have hcol3 : flk l (wst (pos' t) l v) v col3 = true := by
          rw [flk_eq]
          obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
            rcases Nat.eq_zero_or_pos t with h | h
            · exact Or.inr h
            · exact Or.inl (by simp [pos', h]))
          refine col3_true (col := f) ?_ ?_
          · intro w hw
            have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
          · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
            refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
            exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
        exact ⟨0, fun F => by rw [e, h1, h2, h3, hcol3]; rfl, Or.inl rfl⟩
lemma gate_sound0 {f : ℕ → List W → Bool} {e n z k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) 0 z v S) (hm : MinB R m T (k' + 1) 0 S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' 0 S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid0 f m g e (Nat.pred n) z v)) (mkx false l (wst false l v) a) (mkx false l (wst false l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k 0 z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfcB false d' l (wst false l v) a c = oa at hp
  generalize hoc : dfcB false d' l (wst false l v) c a = oc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp false l x.s) (wst false l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfcB false d' l (wst false l v) x y = true := by
    intro x y hu
    unfold dfcB
    generalize Nat.land (sp false l x.s) (wst false l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, Nat.beq_eq] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr, Nat.beq_eq] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → oa = true := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → oc = true := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k 0 (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k 0 z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k 0 z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid0_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 (hmid.2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid0_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 (hmid.2.1 (fc q2) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid0_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 (hmid.2.2.1 (fa q1) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid0_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    have hcall := hmid.1 (fa q1) (fc q2)
    rw [hput, rm_eq] at hcall
    exact ⟨_, _, hcall, by simpa using c3, c4⟩
lemma gate_sound1 {F : ℕ → ℕ → ℕ → List W → Bool} {e n z k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) 1 z v S) (hm : MinB R m T (k' + 1) 1 S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' 1 S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid1 F l m g k e (Nat.pred n) z v)) (mkx true l (wst true l v) a) (mkx true l (wst true l v) c) = false) :
    ∃ z' r, immWrap F l m g k z' (opW d' a c) r = false ∧ StOk P T l k 1 z' r S' ∧ opW d' a c ∈ r ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfcB true d' l (wst true l v) a c = oa at hp
  generalize hoc : dfcB true d' l (wst true l v) c a = oc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp true l x.s) (wst true l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfcB true d' l (wst true l v) x y = true := by
    intro x y hu
    unfold dfcB
    generalize Nat.land (sp true l x.s) (wst true l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, Nat.beq_eq] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr, Nat.beq_eq] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → oa = true := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → oc = true := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have hputW : ∀ h, putW m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h (opW d' a c) r0 := fun h => by
    rw [putW_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have ho_mem : ∀ {r : List W}, Rep r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) → opW d' a c ∈ r := by
    intro r hr hsub
    obtain ⟨_, U, _, rfl, _⟩ := hb
    obtain ⟨w, hw, hws⟩ := hr.mem.1 (Finset.mem_insert_self (op d' a.s c.s) U)
    rcases hsub w hw with rfl | hwv
    · exact hw
    · exact absurd (hws.trans (opW_s d' a c).symm) (hosS w hwv)
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k 1 (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      opW d' a c ∈ r ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have st := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨st.rep.card.symm, st, ho_mem st.rep (fun w hw => h3.mem hw), fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (W → List W → Bool) → Bool}, (∀ h, mk h = h (opW d' a c) r) →
      StOk P T l k 1 z' r S' → opW d' a c ∈ r → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      childW (immWrap F l m g k) g mk z' = false →
      ∃ z' r, immWrap F l m g k z' (opW d' a c) r = false ∧ StOk P T l k 1 z' r S' ∧ opW d' a c ∈ r ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 h5 => ⟨z', r, childW_sound X h1 h2 hmin hk h5, h2, h3, h4⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4, c5⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid1_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hputW c3 c4 c5 ((kidsW_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4, c5⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid1_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hputW, rm_eq]) (by simpa using c3) c4 c5 ((kidsW_false hmid).2.1 (fc q2) (by omega))
  · obtain ⟨c1, c3, c4, c5⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid1_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hputW, rm_eq]) (by simpa using c3) c4 c5 ((kidsW_false hmid).2.2.1 (fa q1) (by omega))
  · obtain ⟨c1, c3, c4, c5⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid1_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hputW, rm_eq]) (by simpa using c3) c4 c5 ((kidsW_false hmid).1 (fa q1) (fc q2))
omit X in
lemma immWrap_keep {F : ℕ → ℕ → ℕ → List W → Bool} {ck z : ℕ} {o : W} {v : List W}
    (h : immWrap F l m g ck z o v = false) : F ck 1 z v = false := by
  unfold immWrap at h
  cases hf : F ck 1 z v with
  | false => rfl
  | true => rw [hf] at h; simp at h
lemma immWrap_un {F : ℕ → ℕ → ℕ → List W → Bool} {ck k1 z : ℕ} {o : W} {v : List W} {S1 S2 : Finset ℕ}
    (hs : StOk P T l ck 1 z v S1) (hm : MinB R m T (k1 + 1) 1 S1) (hk : k1 + 1 ≤ ck)
    (hu : Un m o.s S1 S2) (hl2 : Live R m T k1 0 S2) (ho : o ∈ v)
    (h : immWrap F l m g ck z o v = false) :
    ∃ z2 r2, F (ck - 1) 0 z2 r2 = false ∧ StOk P T l (ck - 1) 0 z2 r2 S2 ∧ ∀ w ∈ r2, w = notW m o ∨ w ∈ v := by
  obtain ⟨ck', rfl⟩ : ∃ j, ck = j + 1 := ⟨ck - 1, by omega⟩
  have hm2 := hu.min hl2 hm.2
  have hfr := hu.fresh hl2 hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m o).s := fun w hw e => hfr (by
    have : w.s = o.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m o) v hosS
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have hor : o ∈ r0 := hr0.symm.subset (by simp [ho])
  have hmem : ∀ w ∈ r0, w = notW m o ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  have hsz2 := hm2.size.1
  have h1ck : Nat.ble 1 (ck' + 1) = true := Nat.ble_eq_true_of_le (by omega)
  unfold immWrap at h
  have h2 := (or_false' h).2
  rw [h1ck] at h2
  change (Bool.rec (motive := fun _ => Bool) false
    (st (Nat.xor o.s m) fun sn =>
      Bool.rec (motive := fun _ => Bool) false
        (ins (notW m o) v fun v2 =>
          Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) false (child (F ck' 0) g (fun h => h v2) (Nat.sub z o.c)) (Nat.ble (Nat.succ v.length) (ck' + 1)))
            true
            (child (cv0 l (F ck' 0)) g (rm o.s o.s v2) z))
        (Nat.beq (Nat.lor (cov false l v) (sp false l sn)) l))
    (Nat.ble v.length (ck' + 1))) = false at h2
  by_cases q1 : o.s ∈ S2
  · have hst := un_st X hs hm (by omega) hu hl2 ho (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
    have hble1 : Nat.ble v.length (ck' + 1) = true := Nat.ble_eq_true_of_le (by omega)
    have hble2 : Nat.ble (Nat.succ v.length) (ck' + 1) = true := Nat.ble_eq_true_of_le (by omega)
    have hcov : Nat.lor (cov false l v) (sp false l (Nat.xor o.s m)) = l :=
      cov_or_not_eq_l hr0 (fun w hw => hw) (cov_eq_l X hst hl2)
    rw [hble1, st_eq, hcov, Nat.beq_refl, hins] at h2
    have h3 := (or_false' h2).2
    rw [hble2] at h3
    exact ⟨_, _, child_sound X (fun _ => rfl) hst hm2 (by omega) h3, hst, hmem⟩
  · have hperm : (o :: r0.filter (fun w => !(Nat.beq w.s o.s || Nat.beq w.s o.s))).Perm (notW m o :: v) := by
      rw [filter1]; exact (filter_perm hnd hor).trans hr0
    have hst := un_st X hs hm (by omega) hu hl2 ho (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hble1 : Nat.ble v.length (ck' + 1) = true := Nat.ble_eq_true_of_le (by omega)
    have hcov : Nat.lor (cov false l v) (sp false l (Nat.xor o.s m)) = l :=
      cov_or_not_eq_l hr0 (fun w hw => List.mem_of_mem_filter hw) (cov_eq_l X hst hl2)
    rw [hble1, st_eq, hcov, Nat.beq_refl, hins] at h2
    have h3 := (or_false' h2).1
    have h4 := child_sound X (rm_eq _ _ _) hst hm2 (by omega) h3
    exact ⟨_, _, cv0_ok X hst hl2 h4, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
lemma midSel_bi {F : ℕ → ℕ → ℕ → List W → Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (ht1 : t ≤ 1) (hs : StOk P T l (k + 1) t z v S) (hm : MinB R m T (k' + 1) t S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (midSel F l m g k t e (Nat.pred n) z v)) (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false) :
    ∃ z' r, F k t z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' a.s c.s ∧ w.r = 0) ∨ w ∈ v := by
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound0 X hs hm hk hn hSe hb hl ha hc hp
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · have ht : t = 1 := by omega
    subst ht
    obtain ⟨z', r, hf, hst, _, hmem⟩ := gate_sound1 X hs hm hk hn hSe hb hl ha hc hp
    exact ⟨z', r, immWrap_keep hf, hst, fun w hw => (hmem w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
lemma midSel_biUn {F : ℕ → ℕ → ℕ → List W → Bool} {e n z k k1 : ℕ} {v : List W} {S S1 S2 : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) 1 z v S) (hm : MinB R m T (k1 + 2) 1 S) (hk : k1 + 1 ≤ k) (hn : n = v.length)
    (hSe : S1.card ≤ e) (hb : Bi R d' a.s c.s S S1) (hu : Un m (op d' a.s c.s) S1 S2) (hl2 : Live R m T k1 0 S2)
    (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (midSel F l m g k 1 e (Nat.pred n) z v)) (mkx true l (wst true l v) a) (mkx true l (wst true l v) c) = false) :
    ∃ z' r, F (k - 1) 0 z' r = false ∧ StOk P T l (k - 1) 0 z' r S2 ∧
      ∀ w ∈ r, ((w.s = op d' a.s c.s ∨ w.s = op d' a.s c.s ^^^ m) ∧ w.r = 0) ∨ w ∈ v := by
  have hl1 : Live R m T (k1 + 1) 1 S1 := hu.live hl2
  obtain ⟨z1, r1, hf1, hst1, ho1, hmem1⟩ := gate_sound1 X hs hm hk hn hSe hb hl1 ha hc hp
  have hu' : Un m (opW d' a c).s S1 S2 := by rwa [opW_s]
  obtain ⟨z2, r2, hf2, hst2, hmem2⟩ := immWrap_un X hst1 (hb.min hl1 hm.2) hk hu' hl2 ho1 hf1
  refine ⟨z2, r2, hf2, hst2, fun w hw => ?_⟩
  rcases hmem2 w hw with rfl | hw1
  · exact Or.inl ⟨Or.inr (by simp [notW, opW_s]), rfl⟩
  · rcases hmem1 w hw1 with rfl | hwv
    · exact Or.inl ⟨Or.inl (opW_s d' a c), opW_r d' a c⟩
    · exact Or.inr hwv
end sound_tst
lemma pairsT_false {ts : List ℕ} {h : List ℕ → X → X → Bool} {xs : List X} (hp : pairsT ts h xs = false) :
    xs.Pairwise (fun a c => hbr (headN ts) (modSum a.w.r c.w.r) = true → h (nextTail (modSum a.w.r c.w.r) ts) a c = false) := by
  simp only [pairsT, st_eq] at hp
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false
      (fun a' r' ih' => Bool.rec (motive := fun _ => Bool) ih' true
        (scan (fun x => st (modSum a'.w.r x.w.r) fun rm => Bool.rec (motive := fun _ => Bool) false (h (nextTail rm ts) a' x) (hbr (headN ts) rm)) r')) r) true
      (scan (fun x => st (modSum a.w.r x.w.r) fun rm => Bool.rec (motive := fun _ => Bool) false (h (nextTail rm ts) a x) (hbr (headN ts) rm)) r) : Bool) = false at hp
    obtain ⟨h1, h2⟩ := or_false' hp
    rw [List.pairwise_cons]
    refine ⟨fun c hc hrm => ?_, ih h2⟩
    have h3 := scan_false h1 c hc
    simp only [st_eq, bR, hrm, Bool.cond_true] at h3
    exact h3
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a c => hbr H (modSum a.w.r c.w.r) = true → h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hbr H (modSum a.w.r x.w.r))) r) : Bool) = false at hp
    obtain ⟨h1, h2⟩ := or_false' hp
    rw [List.pairwise_cons]
    refine ⟨fun c hc hrm => ?_, ih h2⟩
    have h3 := scan_false h1 c hc
    rw [hrm] at h3
    exact h3
lemma modSum_comm (r1 r2 : ℕ) : modSum r1 r2 = modSum r2 r1 := by
  change (fun s => Bool.rec (motive := fun _ => ℕ) s (Nat.sub s MM) (Nat.ble MM s)) (r1.pred + r2.pred) = _
  rw [Nat.add_comm]; rfl
section sound_search
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
theorem look_sound : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), t ≤ 1 → look l m g fuel k t z v = false →
    StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, LiveI (AR R) m T k' t S →
    (∀ q < k', ∀ u ≤ t, ¬ Steps m T q u (C m (S : Set ℕ))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S _ h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S ht1 h hs hcod k' hk hlI hlow
    have hmin : MinB R m T k' t S := ⟨hlI.toLiveR, hlow⟩
    change (Bool.rec (motive := fun _ => Bool)
      (tst (pos t) l (k + 1 - t) v (fun y =>
        node (midSel (look l m g fuel) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)
          (pos t) l (k - t - y) v.length v pairsN)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, Bool.cond_false] at h
      have hlen : 2 ≤ v.length := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      rw [node_eq] at hy
      have codUp : ∀ {r : List W} {o : ℕ}, (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
        intro r o hr w hw; rcases hr w hw with ⟨_, h⟩ | h; exact Or.inl h; exact hcod w h
      have codUp2 : ∀ {r : List W} {o1 o2 : ℕ}, (∀ w ∈ r, ((w.s = o1 ∨ w.s = o2) ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
        intro r o1 o2 hr w hw; rcases hr w hw with ⟨_, h⟩ | h; exact Or.inl h; exact hcod w h
      cases hlI with
      | stop => have := hs.rep.card; simp at this; omega
      | @bi k0 t d a b U hab hal hl1 =>
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hb : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
        obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
        obtain ⟨wc, hwc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
        have hzero : wa.r = 0 ∨ wc.r = 0 := by
          rcases hal with ha0 | hc0
          · left; rcases hcod wa hwa with h | h; exact h; rw [h, ha0]
          · right; rcases hcod wc hwc with h | h; exact h; rw [h, hc0]
        have hpair := pairsN_false hy (List.mem_map_of_mem hwa) (List.mem_map_of_mem hwc)
          (fun e => hab (congrArg L_meta_59841.X.s e)) hzero
        rcases hpair with hp | hp
        · obtain ⟨z', r, hf, hst, hmem⟩ := midSel_bi X ht1 hs hmin (by omega) rfl (NK.sizeB hs.rep.card hmin hk hb hl1.toLiveR hyk) hb hl1.toLiveR hwa hwc hp
          exact ih _ _ _ _ _ ht1 hf hst (codUp hmem) k0 (by omega) hl1 (hb.min hl1.toLiveR hlow).2
        · obtain ⟨z', r, hf, hst, hmem⟩ := midSel_bi X ht1 hs hmin (by omega) rfl (NK.sizeB hs.rep.card hmin hk hb.symm hl1.toLiveR hyk) hb.symm hl1.toLiveR hwc hwa hp
          exact ih _ _ _ _ _ ht1 hf hst (codUp hmem) k0 (by omega) hl1 (hb.min hl1.toLiveR hlow).2
      | @biUn k1 d a b U V hab hal hu hl2 =>
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hb : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
        have hl1 : Live R m T (k1 + 1) 1 (insert (op d a b) U) := hu.live hl2.toLiveR
        obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
        obtain ⟨wc, hwc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
        have hzero : wa.r = 0 ∨ wc.r = 0 := by
          rcases hal with ha0 | hc0
          · left; rcases hcod wa hwa with h | h; exact h; rw [h, ha0]
          · right; rcases hcod wc hwc with h | h; exact h; rw [h, hc0]
        have hpair := pairsN_false hy (List.mem_map_of_mem hwa) (List.mem_map_of_mem hwc)
          (fun e => hab (congrArg L_meta_59841.X.s e)) hzero
        have hm2 := (hu.min hl2.toLiveR (hb.min hl1 hlow).2).2
        rcases hpair with hp | hp
        · obtain ⟨z', r, hf, hst, hmem⟩ := midSel_biUn X hs hmin (by omega) rfl (NK.sizeB hs.rep.card hmin hk hb hl1 hyk) hb hu hl2.toLiveR hwa hwc hp
          exact ih _ _ _ _ _ (Nat.zero_le 1) hf hst (codUp2 hmem) k1 (by omega) hl2 hm2
        · have hu' : Un m (op d wc.s wa.s) (insert (op d wa.s wc.s) U) V := by rwa [op_comm]
          obtain ⟨z', r, hf, hst, hmem⟩ := midSel_biUn X hs hmin (by omega) rfl (NK.sizeB hs.rep.card hmin hk hb.symm hl1 hyk) hb.symm hu' hl2.toLiveR hwc hwa hp
          exact ih _ _ _ _ _ (Nat.zero_le 1) hf hst (codUp2 hmem) k1 (by omega) hl2 hm2
theorem look1_sound {K : ℕ} (hRval : ∀ x, R x ≠ 0 → R x = x % MM + 1) :
    ∀ (fuel : ℕ) (ts : List ℕ) (k t z : ℕ) (v : List W) (S : Finset ℕ),
    t ≤ 1 → Nested ts → look1 l m g K fuel ts k t z v = false →
    StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
    ∀ k' ≤ k, LiveI (Allow R (headN ts)) m T k' t S →
    (∀ q < k', ∀ u ≤ t, ¬ Steps m T q u (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro ts k t z v S _ _ h; simp [look1] at h
  | succ fuel ih =>
    intro ts k t z v S ht1 hN h hs hcod k' hk hlI hmW
    have hlow : ∀ q < k', ∀ u ≤ t, ¬ Steps m T q u (C m (S : Set ℕ)) :=
      fun q hq u hu hst => hmW q hq u hu (hst.widen (C_mono Set.subset_union_right))
    have hmin0 : MinB Z0 m T k' t S := ⟨hlI.toLive0, hlow⟩
    change (Bool.rec (motive := fun _ => Bool)
      (tst (pos t) l (k + 1 - t) v (fun y =>
        Bool.rec (motive := fun _ => Bool)
          (node (midSel (look l m g K) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)
            (pos t) l (k - t - y) v.length v pairsN)
          true
          (nodeT (fun ts' => midSel (look1 l m g K fuel ts') l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)
            (pos t) l (k - t - y) v.length v ts)))
      true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, Bool.cond_false] at h
      have hlen : 2 ≤ v.length := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin0 hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hT, hN0⟩ := or_false' hy
      rcases frontI hN ht1 hlI hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', habH, hbi, hl1⟩ | ⟨rfl, k0, d, a, b, S1, S2, rfl, ha, hb', habH, hbi, hu, hl2⟩
      · have hminR : MinB R m T k' t S := ⟨hlR.toLiveR, hlow⟩
        have hykR : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S) := hyk.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩
        rw [node_eq] at hN0
        have codUp : ∀ {r : List W} {o : ℕ}, (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
          intro r o hr w hw; rcases hr w hw with ⟨_, h⟩ | h; exact Or.inl h; exact Or.inr (hcod w h)
        have codUp2 : ∀ {r : List W} {o1 o2 : ℕ}, (∀ w ∈ r, ((w.s = o1 ∨ w.s = o2) ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
          intro r o1 o2 hr w hw; rcases hr w hw with ⟨_, h⟩ | h; exact Or.inl h; exact Or.inr (hcod w h)
        cases hlR with
        | stop => have := hs.rep.card; simp at this; omega
        | @bi k0 t d a b U hab hal hl1 =>
          obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          have hb : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
          obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
          obtain ⟨wc, hwc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
          have hzero : wa.r = 0 ∨ wc.r = 0 := by
            rcases hal with ha0 | hc0
            · left; rw [hcod wa hwa, ha0]
            · right; rw [hcod wc hwc, hc0]
          have hpair := pairsN_false hN0 (List.mem_map_of_mem hwa) (List.mem_map_of_mem hwc)
            (fun e => hab (congrArg L_meta_59841.X.s e)) hzero
          rcases hpair with hp | hp
          · obtain ⟨z', r, hf, hst, hmem⟩ := midSel_bi X ht1 hs hminR (by omega) rfl (NK.sizeB hs.rep.card hminR hk hb hl1.toLiveR hykR) hb hl1.toLiveR hwa hwc hp
            exact look_sound X K _ _ _ _ _ ht1 hf hst (codUp hmem) k0 (by omega) hl1 (hb.min hl1.toLiveR hlow).2
          · obtain ⟨z', r, hf, hst, hmem⟩ := midSel_bi X ht1 hs hminR (by omega) rfl (NK.sizeB hs.rep.card hminR hk hb.symm hl1.toLiveR hykR) hb.symm hl1.toLiveR hwc hwa hp
            exact look_sound X K _ _ _ _ _ ht1 hf hst (codUp hmem) k0 (by omega) hl1 (hb.min hl1.toLiveR hlow).2
        | @biUn k1 d a b U V hab hal hu hl2 =>
          obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          have hb : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
          have hl1 : Live R m T (k1 + 1) 1 (insert (op d a b) U) := hu.live hl2.toLiveR
          obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
          obtain ⟨wc, hwc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
          have hzero : wa.r = 0 ∨ wc.r = 0 := by
            rcases hal with ha0 | hc0
            · left; rw [hcod wa hwa, ha0]
            · right; rw [hcod wc hwc, hc0]
          have hpair := pairsN_false hN0 (List.mem_map_of_mem hwa) (List.mem_map_of_mem hwc)
            (fun e => hab (congrArg L_meta_59841.X.s e)) hzero
          have hm2 := (hu.min hl2.toLiveR (hb.min hl1 hlow).2).2
          rcases hpair with hp | hp
          · obtain ⟨z', r, hf, hst, hmem⟩ := midSel_biUn X hs hminR (by omega) rfl (NK.sizeB hs.rep.card hminR hk hb hl1 hykR) hb hu hl2.toLiveR hwa hwc hp
            exact look_sound X K _ _ _ _ _ (Nat.zero_le 1) hf hst (codUp2 hmem) k1 (by omega) hl2 hm2
          · have hu' : Un m (op d wc.s wa.s) (insert (op d wa.s wc.s) U) V := by rwa [op_comm]
            obtain ⟨z', r, hf, hst, hmem⟩ := midSel_biUn X hs hminR (by omega) rfl (NK.sizeB hs.rep.card hminR hk hb.symm hl1 hykR) hb.symm hu' hl2.toLiveR hwc hwa hp
            exact look_sound X K _ _ _ _ _ (Nat.zero_le 1) hf hst (codUp2 hmem) k1 (by omega) hl2 hm2
      · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hbi.sub.1
        obtain ⟨wc, hwc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
        have hwar : wa.r ≠ 0 := by rw [hcod wa hwa]; exact ha
        have hwcr : wc.r ≠ 0 := by rw [hcod wc hwc]; exact hb'
        have hms : modSum wa.r wc.r = (wa.s + wc.s) % MM := by
          rw [hcod wa hwa, hcod wc hwc, hRval _ ha, hRval _ hb', modSum_eq]
        rw [nodeT_eq] at hT
        have hpw := pairsT_false hT
        have hsym : Std.Symm (fun x1 x2 : L_meta_59841.X =>
            hbr (headN ts) (modSum x1.w.r x2.w.r) = true →
            pair (modeF v.length (k + 1 - t - y) (midSel (look1 l m g K fuel (nextTail (modSum x1.w.r x2.w.r) ts)) l m g k t (k + 1 - t - y) (Nat.pred v.length) z v)) x1 x2 = false ∨
            pair (modeF v.length (k + 1 - t - y) (midSel (look1 l m g K fuel (nextTail (modSum x2.w.r x1.w.r) ts)) l m g k t (k + 1 - t - y) (Nat.pred v.length) z v)) x2 x1 = false) :=
          ⟨fun _ _ h e => by rw [modSum_comm] at e; exact (h e).symm⟩
        have hpair := (hpw.imp (S := fun x1 x2 => hbr (headN ts) (modSum x1.w.r x2.w.r) = true →
            pair (modeF v.length (k + 1 - t - y) (midSel (look1 l m g K fuel (nextTail (modSum x1.w.r x2.w.r) ts)) l m g k t (k + 1 - t - y) (Nat.pred v.length) z v)) x1 x2 = false ∨
            pair (modeF v.length (k + 1 - t - y) (midSel (look1 l m g K fuel (nextTail (modSum x2.w.r x1.w.r) ts)) l m g k t (k + 1 - t - y) (Nat.pred v.length) z v)) x2 x1 = false)
            fun h e => Or.inl (h e)).forall
          (fs_mem (List.mem_map_of_mem hwa) hwar) (fs_mem (List.mem_map_of_mem hwc) hwcr)
          (fun e => hbi.1 (congrArg L_meta_59841.X.s e)) (by change hbr (headN ts) (modSum wa.r wc.r) = true; rw [hms, hbr_eq]; exact habH)
        have hfr : R (op d wa.s wc.s) = 0 := by
          by_contra hne
          refine hmW k0 (by omega) t le_rfl (hl1.toLive0.steps.widen fun x hx => ?_)
          have hx' := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'
          · exact Or.inl (Or.inl hne)
          · exact Or.inl (Or.inr hx')
        have hmW1 : ∀ q < k0, ∀ u ≤ t, ¬ Steps m T q u (C m ({x | R x ≠ 0} ∪ (S1 : Set ℕ))) := by
          intro q hq u hu hs'
          refine hmW (q + 1) (by omega) u hu (.bi (d := d) (a := wa.s) (b := wc.s) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1)) (hs'.widen ?_))
          rintro x ((hx | hx) | hx)
          · exact Or.inr (Or.inl (Or.inl hx))
          · have hx' := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
            rcases hx' with rfl | hx'
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Or.inr hx'))
          · exact Or.inr (Or.inr hx)
        have hN' : Nested (nextTail ((wa.s + wc.s) % MM) ts) := nested_nextTail hN habH
        rcases hpair with hp | hp
        · change pair (modeF v.length (k + 1 - t - y) (midSel (look1 l m g K fuel (nextTail (modSum wa.r wc.r) ts)) l m g k t (k + 1 - t - y) (Nat.pred v.length) z v)) _ _ = false at hp
          rw [hms] at hp
          obtain ⟨z', r, hf, hst, hmem⟩ := midSel_bi X ht1 hs hmin0 (by omega) rfl (NK.sizeB hs.rep.card hmin0 hk hbi hl1.toLive0 hyk) hbi hl1.toLive0 hwa hwc hp
          refine ih _ _ _ _ _ _ ht1 hN' hf hst (fun w hw => ?_) k0 (by omega) hl1 hmW1
          rcases hmem w hw with ⟨e1, e2⟩ | h; rw [e1, e2, hfr]; exact hcod w h
        · change pair (modeF v.length (k + 1 - t - y) (midSel (look1 l m g K fuel (nextTail (modSum wc.r wa.r) ts)) l m g k t (k + 1 - t - y) (Nat.pred v.length) z v)) _ _ = false at hp
          rw [modSum_comm, hms] at hp
          obtain ⟨z', r, hf, hst, hmem⟩ := midSel_bi X ht1 hs hmin0 (by omega) rfl (NK.sizeB hs.rep.card hmin0 hk hbi.symm hl1.toLive0 hyk) hbi.symm hl1.toLive0 hwc hwa hp
          refine ih _ _ _ _ _ _ ht1 hN' hf hst (fun w hw => ?_) k0 (by omega) hl1 hmW1
          rcases hmem w hw with ⟨e1, e2⟩ | h; rw [e1, op_comm, e2, hfr]; exact hcod w h
      · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hbi.sub.1
        obtain ⟨wc, hwc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
        have hwar : wa.r ≠ 0 := by rw [hcod wa hwa]; exact ha
        have hwcr : wc.r ≠ 0 := by rw [hcod wc hwc]; exact hb'
        have hms : modSum wa.r wc.r = (wa.s + wc.s) % MM := by
          rw [hcod wa hwa, hcod wc hwc, hRval _ ha, hRval _ hb', modSum_eq]
        rw [nodeT_eq] at hT
        have hpw := pairsT_false hT
        have hsym : Std.Symm (fun x1 x2 : L_meta_59841.X =>
            hbr (headN ts) (modSum x1.w.r x2.w.r) = true →
            pair (modeF v.length (k - y) (midSel (look1 l m g K fuel (nextTail (modSum x1.w.r x2.w.r) ts)) l m g k 1 (k - y) (Nat.pred v.length) z v)) x1 x2 = false ∨
            pair (modeF v.length (k - y) (midSel (look1 l m g K fuel (nextTail (modSum x2.w.r x1.w.r) ts)) l m g k 1 (k - y) (Nat.pred v.length) z v)) x2 x1 = false) :=
          ⟨fun _ _ h e => by rw [modSum_comm] at e; exact (h e).symm⟩
        have hpair := (hpw.imp (S := fun x1 x2 => hbr (headN ts) (modSum x1.w.r x2.w.r) = true →
            pair (modeF v.length (k - y) (midSel (look1 l m g K fuel (nextTail (modSum x1.w.r x2.w.r) ts)) l m g k 1 (k - y) (Nat.pred v.length) z v)) x1 x2 = false ∨
            pair (modeF v.length (k - y) (midSel (look1 l m g K fuel (nextTail (modSum x2.w.r x1.w.r) ts)) l m g k 1 (k - y) (Nat.pred v.length) z v)) x2 x1 = false)
            fun h e => Or.inl (h e)).forall
          (fs_mem (List.mem_map_of_mem hwa) hwar) (fs_mem (List.mem_map_of_mem hwc) hwcr)
          (fun e => hbi.1 (congrArg L_meta_59841.X.s e)) (by change hbr (headN ts) (modSum wa.r wc.r) = true; rw [hms, hbr_eq]; exact habH)
        have hfr1 : R (op d wa.s wc.s) = 0 := by
          by_contra hne
          refine hmW (k0 + 1) (by omega) 1 le_rfl (.un (a := op d wa.s wc.s) (Or.inl (Or.inl hne)) (hl2.toLive0.steps.widen fun x hx => ?_))
          have hx' := hu.sub.2 hx; simp only [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'
          · exact Or.inl rfl
          · have hx'' := hbi.sub.2.2 hx'; simp only [Finset.mem_insert] at hx''
            rcases hx'' with rfl | hx''
            · exact Or.inr (Or.inl (Or.inl hne))
            · exact Or.inr (Or.inl (Or.inr hx''))
        have hfr2 : R (op d wa.s wc.s ^^^ m) = 0 := by
          by_contra hne
          refine hmW (k0 + 1) (by omega) 0 (by omega) (.bi (d := d) (a := wa.s) (b := wc.s) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1)) (hl2.toLive0.steps.widen fun x hx => ?_))
          have hx' := hu.sub.2 hx; simp only [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'
          · exact Or.inr (Or.inl (Or.inl hne))
          · have hx'' := hbi.sub.2.2 hx'; simp only [Finset.mem_insert] at hx''
            rcases hx'' with rfl | hx''
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Or.inr hx''))
        have hmW2 : ∀ q < k0, ∀ u ≤ 0, ¬ Steps m T q u (C m ({x | R x ≠ 0} ∪ (S2 : Set ℕ))) := by
          intro q hq u hu' hs'
          refine hmW (q + 2) (by omega) (u + 1) (by omega)
            (.bi (d := d) (a := wa.s) (b := wc.s) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1))
              (.un (a := op d wa.s wc.s) (Or.inl rfl) (hs'.widen ?_)))
          rintro x ((hx | hx) | hx)
          · exact Or.inr (Or.inr (Or.inl (Or.inl hx)))
          · have hx' := hu.sub.2 hx; simp only [Finset.mem_insert] at hx'
            rcases hx' with rfl | hx'
            · exact Or.inl rfl
            · have hx'' := hbi.sub.2.2 hx'; simp only [Finset.mem_insert] at hx''
              rcases hx'' with rfl | hx''
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl (Or.inr hx'')))
          · exact Or.inr (Or.inr (Or.inr hx))
        have hN' : Nested (nextTail ((wa.s + wc.s) % MM) ts) := nested_nextTail hN habH
        have hl1 : Live Z0 m T (k0 + 1) 1 S1 := hu.live hl2.toLive0
        rcases hpair with hp | hp
        · change pair (modeF v.length (k - y) (midSel (look1 l m g K fuel (nextTail (modSum wa.r wc.r) ts)) l m g k 1 (k - y) (Nat.pred v.length) z v)) _ _ = false at hp
          rw [hms] at hp
          obtain ⟨z', r, hf, hst, hmem⟩ := midSel_biUn X hs hmin0 (by omega) rfl (NK.sizeB hs.rep.card hmin0 hk hbi hl1 hyk) hbi hu hl2.toLive0 hwa hwc hp
          refine ih _ _ _ _ _ _ (Nat.zero_le 1) hN' hf hst (fun w hw => ?_) k0 (by omega) hl2 hmW2
          rcases hmem w hw with ⟨e1 | e1, e2⟩ | h
          · rw [e1, e2, hfr1]
          · rw [e1, e2, hfr2]
          · exact hcod w h
        · change pair (modeF v.length (k - y) (midSel (look1 l m g K fuel (nextTail (modSum wc.r wa.r) ts)) l m g k 1 (k - y) (Nat.pred v.length) z v)) _ _ = false at hp
          rw [modSum_comm, hms] at hp
          have hu' : Un m (op d wc.s wa.s) S1 S2 := by rwa [op_comm]
          obtain ⟨z', r, hf, hst, hmem⟩ := midSel_biUn X hs hmin0 (by omega) rfl (NK.sizeB hs.rep.card hmin0 hk hbi.symm hl1 hyk) hbi.symm hu' hl2.toLive0 hwc hwa hp
          refine ih _ _ _ _ _ _ (Nat.zero_le 1) hN' hf hst (fun w hw => ?_) k0 (by omega) hl2 hmW2
          rcases hmem w hw with ⟨e1 | e1, e2⟩ | h
          · rw [e1, op_comm, e2, hfr1]
          · rw [e1, op_comm, e2, hfr2]
          · exact hcod w h
omit X in
lemma step0Nots_false {K nH k eNot z c0 : ℕ} {tsAll : List ℕ} {v r : List W}
    (h : step0Nots l m g K nH tsAll k eNot z c0 v r = false) {a : W} (ha : a ∈ r) (hn : hbr nH (Nat.pred a.r) = true) :
    (Bool.rec (motive := fun _ => Bool) false
      (st (Nat.xor a.s m) fun sn =>
        Bool.rec (motive := fun _ => Bool) false
          (ins (notW m a) v fun v2 =>
            Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) false (child (look1 l m g K K tsAll (Nat.sub k 1) 0) g (fun h => h v2) (Nat.sub z a.c)) (Nat.ble (Nat.succ v.length) eNot))
              true
              (child (cv0 l (look1 l m g K K tsAll (Nat.sub k 1) 0)) g (rm a.s a.s v2) z))
          (Nat.beq (Nat.lor c0 (sp false l sn)) l))
      (Nat.ble v.length eNot)) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (step0Nots l m g K nH tsAll k eNot z c0 v r) true
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.xor w.s m) fun sn =>
            Bool.rec (motive := fun _ => Bool) false
              (ins (notW m w) v fun v2 =>
                Bool.rec (motive := fun _ => Bool)
                  (Bool.rec (motive := fun _ => Bool) false (child (look1 l m g K K tsAll (Nat.sub k 1) 0) g (fun h => h v2) (Nat.sub z w.c)) (Nat.ble (Nat.succ v.length) eNot))
                  true
                  (child (cv0 l (look1 l m g K K tsAll (Nat.sub k 1) 0)) g (rm w.s w.s v2) z))
              (Nat.beq (Nat.lor c0 (sp false l sn)) l))
          (Nat.ble v.length eNot))
        (hbr nH (Nat.pred w.r))) : Bool) = false at h
    obtain ⟨h1, h2⟩ := or_false' h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [hn] at h1; exact h1
    · exact ih h2 ha
lemma topC_not0 {K k z H nH : ℕ} {ts tsAll : List ℕ} {v : List W} {S S1 : Finset ℕ} {k0 a : ℕ}
    (hRval : ∀ x, R x ≠ 0 → R x = x % MM + 1) (hN : Nested tsAll)
    (hn0 : nH ≠ 0) (hnH : nH.testBit (a % MM) = true)
    (h : topC l m g K H nH ts tsAll k 1 z v = false) (hs : StOk P T l k 1 z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    (haR : R a ≠ 0) (hk : k0 + 1 ≤ k) (hu : Un m a S S1) (hl1 : LiveI (Allow R (headN tsAll)) m T k0 0 S1)
    (hmW : ∀ q < k0 + 1, ∀ u ≤ 1, ¬ Steps m T q u (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  have hlow : ∀ q < k0 + 1, ∀ u ≤ 1, ¬ Steps m T q u (C m (S : Set ℕ)) :=
    fun q hq u hu' hst => hmW q hq u hu' (hst.widen (C_mono Set.subset_union_right))
  have hl : Live Z0 m T (k0 + 1) 1 S := hu.live hl1.toLive0
  have hmin : MinB Z0 m T (k0 + 1) 1 S := ⟨hl, hlow⟩
  unfold topC at h
  rw [bR] at h
  cases h0 : Nat.ble v.length 1 with
  | true => rw [h0] at h; simp at h
  | false =>
    rw [h0, Bool.cond_false] at h
    obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
    have hy := (hFy _).symm.trans h
    beta_reduce at hy
    have hnot := (or_false' hy).2
    have hnb : Nat.beq nH 0 = false := beq_f hn0
    simp only [Nat.beq_refl, hnb, st_eq] at hnot
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have hpre : Nat.pred wa.r = wa.s % MM := by rw [hcod wa hwa, hRval _ haR]; rfl
    have hbrt : hbr nH (Nat.pred wa.r) = true := by rw [hpre, hbr_eq]; exact hnH
    have hst0 := step0Nots_false hnot hwa hbrt
    obtain ⟨k', rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hm1 := hu.min hl1.toLive0 hlow
    have hfr := hu.fresh hl1.toLive0 hlow
    have hosS : ∀ w ∈ v, w.s ≠ (notW m wa).s := fun w hw e => hfr (by
      have : w.s = wa.s ^^^ m := e; rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
    obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m wa) v hosS
    have hnd : (r0.map W.s).Nodup := by
      refine (hr0.map W.s).nodup_iff.2 ?_
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
      exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
    have har : wa ∈ r0 := hr0.symm.subset (by simp [hwa])
    have hmem : ∀ w ∈ r0, w = notW m wa ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
    have hszU := NK.sizeU hs.rep.card hmin hk hu hl1.toLive0 hyk
    have hfrR : R (wa.s ^^^ m) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) 0 (by omega) (hl1.toLive0.steps.widen fun x hx => ?_)
      have hx' := hu.sub.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    have hmW1 : ∀ q < k0, ∀ u ≤ 0, ¬ Steps m T q u (C m ({x | R x ≠ 0} ∪ (S1 : Set ℕ))) := by
      intro q hq u hu' hs'
      refine hmW (q + 1) (by omega) (u + 1) (by omega) (.un (a := wa.s) (Or.inl (Or.inr hu.sub.1)) (hs'.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hu.sub.2 hx; simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
    by_cases q1 : wa.s ∈ S1
    · have hst := un_st X hs hmin (by omega) hu hl1.toLive0 hwa (ka := true) (by simp [q1]) hr0
      have hc := hst.rep.card
      have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
      have hble1 : Nat.ble v.length (Nat.sub (k' + 1) y) = true := Nat.ble_eq_true_of_le (by change _ ≤ k' + 1 - y; omega)
      have hble2 : Nat.ble (Nat.succ v.length) (Nat.sub (k' + 1) y) = true := Nat.ble_eq_true_of_le (by change _ ≤ k' + 1 - y; omega)
      have hcov : Nat.lor (cov false l v) (sp false l (Nat.xor wa.s m)) = l :=
        cov_or_not_eq_l hr0 (fun w hw => hw) (cov_eq_l X hst hl1.toLive0)
      rw [hble1, st_eq, hcov, Nat.beq_refl, hins] at hst0
      have h3 := (or_false' hst0).2
      rw [hble2] at h3
      have hf := child_sound X (fun _ => rfl) hst hm1 (by omega) h3
      refine look1_sound X hRval K tsAll k' 0 _ _ S1 (Nat.zero_le 1) hN hf hst (fun w hw => ?_) k0 (by omega) hl1 hmW1
      rcases hmem w hw with rfl | hwv; exact hfrR.symm; exact hcod w hwv
    · have hperm : (wa :: r0.filter (fun w => !(Nat.beq w.s wa.s || Nat.beq w.s wa.s))).Perm (notW m wa :: v) := by
        rw [filter1]; exact (filter_perm hnd har).trans hr0
      have hst := un_st X hs hmin (by omega) hu hl1.toLive0 hwa (ka := false) (by simp [q1]) hperm
      simp only [Bool.cond_false, Nat.sub_zero] at hst
      have hc := hst.rep.card
      have hlen := hperm.length_eq
      simp only [List.length_cons] at hlen
      have hble1 : Nat.ble v.length (Nat.sub (k' + 1) y) = true := Nat.ble_eq_true_of_le (by change _ ≤ k' + 1 - y; omega)
      have hcov : Nat.lor (cov false l v) (sp false l (Nat.xor wa.s m)) = l :=
        cov_or_not_eq_l hr0 (fun w hw => List.mem_of_mem_filter hw) (cov_eq_l X hst hl1.toLive0)
      rw [hble1, st_eq, hcov, Nat.beq_refl, hins] at hst0
      have h3 := (or_false' hst0).1
      have hf := cv0_ok X hst hl1.toLive0 (child_sound X (rm_eq _ _ _) hst hm1 (by omega) h3)
      refine look1_sound X hRval K tsAll k' 0 _ _ S1 (Nat.zero_le 1) hN hf hst (fun w hw => ?_) k0 (by omega) hl1 hmW1
      rcases hmem w (List.mem_of_mem_filter hw) with rfl | hwv; exact hfrR.symm; exact hcod w hwv
lemma topC_pair_core {K k t z k' : ℕ} {ts_next : List ℕ} {v : List W} {S : Finset ℕ}
    (hRval : ∀ x, R x ≠ 0 → R x = x % MM + 1) (ht1 : t ≤ 1) (hN' : Nested ts_next)
    (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hk : k' ≤ k)
    (hlow : ∀ q < k', ∀ u ≤ t, ¬ Steps m T q u (C m (S : Set ℕ)))
    (hmW : ∀ q < k', ∀ u ≤ t, ¬ Steps m T q u (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    {a b : ℕ} (ha : R a ≠ 0) (hb' : R b ≠ 0)
    (hstep :
      (∃ k0 d S1, k' = k0 + 1 ∧ Bi Z0 d a b S S1 ∧ LiveI (Allow R (headN ts_next)) m T k0 t S1) ∨
      (t = 1 ∧ ∃ k0 d S1 S2, k' = k0 + 2 ∧ Bi Z0 d a b S S1 ∧ Un m (op d a b) S1 S2 ∧ LiveI (Allow R (headN ts_next)) m T k0 0 S2))
    {y : ℕ} (hyk : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (hpair : ∀ wa wc, wa ∈ v → wc ∈ v → wa.s = a → wc.s = b →
      pair (modeF v.length (k - t - y) (midSel (look1 l m g K K ts_next) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v))
        (mkx (pos' t) l (wst (pos' t) l v) wa) (mkx (pos' t) l (wst (pos' t) l v) wc) = false ∨
      pair (modeF v.length (k - t - y) (midSel (look1 l m g K K ts_next) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v))
        (mkx (pos' t) l (wst (pos' t) l v) wc) (mkx (pos' t) l (wst (pos' t) l v) wa) = false) : False := by
  rcases hstep with ⟨k0, d, S1, rfl, hbi, hl1⟩ | ⟨rfl, k0, d, S1, S2, rfl, hbi, hu, hl2⟩
  · have hmin : MinB Z0 m T (k0 + 1) t S := ⟨hbi.live hl1.toLive0, hlow⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hbi.sub.1
    obtain ⟨wc, hwc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
    have hfr : R (op d wa.s wc.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) t le_rfl (hl1.toLive0.steps.widen fun x hx => ?_)
      have hx' := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'; exact Or.inl (Or.inl hne); exact Or.inl (Or.inr hx')
    have hmW1 : ∀ q < k0, ∀ u ≤ t, ¬ Steps m T q u (C m ({x | R x ≠ 0} ∪ (S1 : Set ℕ))) := by
      intro q hq u hu hs'
      refine hmW (q + 1) (by omega) u hu (.bi (d := d) (a := wa.s) (b := wc.s) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1)) (hs'.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'; exact Or.inl rfl; exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
    rcases hpair wa wc hwa hwc rfl rfl with hp | hp
    · obtain ⟨z', r, hf, hst, hmem⟩ := midSel_bi X ht1 hs hmin (by omega) rfl (NK.sizeB hs.rep.card hmin hk hbi hl1.toLive0 hyk) hbi hl1.toLive0 hwa hwc hp
      refine look1_sound X hRval K ts_next k t z' r S1 ht1 hN' hf hst (fun w hw => ?_) k0 (by omega) hl1 hmW1
      rcases hmem w hw with ⟨e1, e2⟩ | h; rw [e1, e2, hfr]; exact hcod w h
    · obtain ⟨z', r, hf, hst, hmem⟩ := midSel_bi X ht1 hs hmin (by omega) rfl (NK.sizeB hs.rep.card hmin hk hbi.symm hl1.toLive0 hyk) hbi.symm hl1.toLive0 hwc hwa hp
      refine look1_sound X hRval K ts_next k t z' r S1 ht1 hN' hf hst (fun w hw => ?_) k0 (by omega) hl1 hmW1
      rcases hmem w hw with ⟨e1, e2⟩ | h; rw [e1, op_comm, e2, hfr]; exact hcod w h
  · have hl1 : Live Z0 m T (k0 + 1) 1 S1 := hu.live hl2.toLive0
    have hmin : MinB Z0 m T (k0 + 2) 1 S := ⟨hbi.live hl1, hlow⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hbi.sub.1
    obtain ⟨wc, hwc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
    have hfr1 : R (op d wa.s wc.s) = 0 := by
      by_contra hne
      refine hmW (k0 + 1) (by omega) 1 le_rfl (.un (a := op d wa.s wc.s) (Or.inl (Or.inl hne)) (hl2.toLive0.steps.widen fun x hx => ?_))
      have hx' := hu.sub.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl rfl
      · have hx'' := hbi.sub.2.2 hx'; simp only [Finset.mem_insert] at hx''
        rcases hx'' with rfl | hx''; exact Or.inr (Or.inl (Or.inl hne)); exact Or.inr (Or.inl (Or.inr hx''))
    have hfr2 : R (op d wa.s wc.s ^^^ m) = 0 := by
      by_contra hne
      refine hmW (k0 + 1) (by omega) 0 (by omega) (.bi (d := d) (a := wa.s) (b := wc.s) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1)) (hl2.toLive0.steps.widen fun x hx => ?_))
      have hx' := hu.sub.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inr (Or.inl (Or.inl hne))
      · have hx'' := hbi.sub.2.2 hx'; simp only [Finset.mem_insert] at hx''
        rcases hx'' with rfl | hx''; exact Or.inl rfl; exact Or.inr (Or.inl (Or.inr hx''))
    have hmW2 : ∀ q < k0, ∀ u ≤ 0, ¬ Steps m T q u (C m ({x | R x ≠ 0} ∪ (S2 : Set ℕ))) := by
      intro q hq u hu' hs'
      refine hmW (q + 2) (by omega) (u + 1) (by omega)
        (.bi (d := d) (a := wa.s) (b := wc.s) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1))
          (.un (a := op d wa.s wc.s) (Or.inl rfl) (hs'.widen ?_)))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inr (Or.inl (Or.inl hx)))
      · have hx' := hu.sub.2 hx; simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · have hx'' := hbi.sub.2.2 hx'; simp only [Finset.mem_insert] at hx''
          rcases hx'' with rfl | hx''; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl (Or.inr hx'')))
      · exact Or.inr (Or.inr (Or.inr hx))
    rcases hpair wa wc hwa hwc rfl rfl with hp | hp
    · obtain ⟨z', r, hf, hst, hmem⟩ := midSel_biUn X hs hmin (by omega) rfl (NK.sizeB hs.rep.card hmin hk hbi hl1 hyk) hbi hu hl2.toLive0 hwa hwc hp
      refine look1_sound X hRval K ts_next (k - 1) 0 z' r S2 (Nat.zero_le 1) hN' hf hst (fun w hw => ?_) k0 (by omega) hl2 hmW2
      rcases hmem w hw with ⟨e1 | e1, e2⟩ | h
      · rw [e1, e2, hfr1]
      · rw [e1, e2, hfr2]
      · exact hcod w h
    · have hu' : Un m (op d wc.s wa.s) S1 S2 := by rwa [op_comm]
      obtain ⟨z', r, hf, hst, hmem⟩ := midSel_biUn X hs hmin (by omega) rfl (NK.sizeB hs.rep.card hmin hk hbi.symm hl1 hyk) hbi.symm hu' hl2.toLive0 hwc hwa hp
      refine look1_sound X hRval K ts_next (k - 1) 0 z' r S2 (Nat.zero_le 1) hN' hf hst (fun w hw => ?_) k0 (by omega) hl2 hmW2
      rcases hmem w hw with ⟨e1 | e1, e2⟩ | h
      · rw [e1, op_comm, e2, hfr1]
      · rw [e1, op_comm, e2, hfr2]
      · exact hcod w h
lemma topC_FF_pair {K k t z k' nH : ℕ} {ts tsAll : List ℕ} {v : List W} {S : Finset ℕ} {a b : ℕ}
    (hRval : ∀ x, R x ≠ 0 → R x = x % MM + 1) (ht1 : t ≤ 1) (hN : Nested tsAll)
    (h : topC l m g K FF nH ts tsAll k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    (hk : k' ≤ k) (ha : R a ≠ 0) (hb' : R b ≠ 0) (habH : (headN tsAll).testBit ((a + b) % MM) = true) (hab : a ≠ b)
    (hstep :
      (∃ k0 d S1, k' = k0 + 1 ∧ Bi Z0 d a b S S1 ∧ LiveI (Allow R (headN (nextTail ((a + b) % MM) tsAll))) m T k0 t S1) ∨
      (t = 1 ∧ ∃ k0 d S1 S2, k' = k0 + 2 ∧ Bi Z0 d a b S S1 ∧ Un m (op d a b) S1 S2 ∧ LiveI (Allow R (headN (nextTail ((a + b) % MM) tsAll))) m T k0 0 S2))
    (hmW : ∀ q < k', ∀ u ≤ t, ¬ Steps m T q u (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  have hlow : ∀ q < k', ∀ u ≤ t, ¬ Steps m T q u (C m (S : Set ℕ)) :=
    fun q hq u hu' hst => hmW q hq u hu' (hst.widen (C_mono Set.subset_union_right))
  have hl0 : Live Z0 m T k' t S := by
    rcases hstep with ⟨k0, d, S1, rfl, hbi, hl1⟩ | ⟨rfl, k0, d, S1, S2, rfl, hbi, hu, hl2⟩
    · exact hbi.live hl1.toLive0
    · exact hbi.live (hu.live hl2.toLive0)
  have hmin : MinB Z0 m T k' t S := ⟨hl0, hlow⟩
  unfold topC at h
  rw [bR, pos_eq] at h
  cases h0 : Nat.ble v.length 1 with
  | true => rw [h0] at h; simp at h
  | false =>
    rw [h0, Bool.cond_false] at h
    obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
    have hy := (hFy _).symm.trans h
    beta_reduce at hy
    have hP := (or_false' hy).1
    have hFF0 : Nat.beq FF 0 = false := by decide
    rw [hFF0, Nat.beq_refl] at hP
    change nodeT (fun ts' => midSel (look1 l m g K K ts') l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)
      (pos' t) l (k - t - y) v.length v tsAll = false at hP
    rw [nodeT_eq] at hP
    have hpw := pairsT_false hP
    refine topC_pair_core (K := K) X hRval ht1 (nested_nextTail hN habH) hs hcod hk hlow hmW ha hb' hstep hyk ?_
    intro wa wc hwa hwc heqa heqc
    subst heqa heqc
    have hwar : wa.r ≠ 0 := by rw [hcod wa hwa]; exact ha
    have hwcr : wc.r ≠ 0 := by rw [hcod wc hwc]; exact hb'
    have hms : modSum wa.r wc.r = (wa.s + wc.s) % MM := by
      rw [hcod wa hwa, hcod wc hwc, hRval _ ha, hRval _ hb', modSum_eq]
    have hsym : Std.Symm (fun x1 x2 : L_meta_59841.X =>
        hbr (headN tsAll) (modSum x1.w.r x2.w.r) = true →
        pair (modeF v.length (k - t - y) (midSel (look1 l m g K K (nextTail (modSum x1.w.r x2.w.r) tsAll)) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)) x1 x2 = false ∨
        pair (modeF v.length (k - t - y) (midSel (look1 l m g K K (nextTail (modSum x2.w.r x1.w.r) tsAll)) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)) x2 x1 = false) :=
      ⟨fun _ _ h e => by rw [modSum_comm] at e; exact (h e).symm⟩
    have res := (hpw.imp (S := fun x1 x2 => hbr (headN tsAll) (modSum x1.w.r x2.w.r) = true →
        pair (modeF v.length (k - t - y) (midSel (look1 l m g K K (nextTail (modSum x1.w.r x2.w.r) tsAll)) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)) x1 x2 = false ∨
        pair (modeF v.length (k - t - y) (midSel (look1 l m g K K (nextTail (modSum x2.w.r x1.w.r) tsAll)) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)) x2 x1 = false)
        fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem hwa) hwar) (fs_mem (List.mem_map_of_mem hwc) hwcr)
      (fun e => hab (congrArg L_meta_59841.X.s e)) (by change hbr (headN tsAll) (modSum wa.r wc.r) = true; rw [hms, hbr_eq]; exact habH)
    rcases res with h1 | h1
    · left; change pair (modeF v.length (k - t - y) (midSel (look1 l m g K K (nextTail (modSum wa.r wc.r) tsAll)) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)) _ _ = false at h1; rwa [hms] at h1
    · right; change pair (modeF v.length (k - t - y) (midSel (look1 l m g K K (nextTail (modSum wc.r wa.r) tsAll)) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)) _ _ = false at h1; rwa [modSum_comm, hms] at h1
lemma topC_H_pair {K k t z k' H nH : ℕ} {ts tsAll : List ℕ} {v : List W} {S : Finset ℕ} {a b : ℕ}
    (hRval : ∀ x, R x ≠ 0 → R x = x % MM + 1) (ht1 : t ≤ 1) (hN : Nested ts)
    (hH0 : H ≠ 0) (hHFF : H ≠ FF) (hH : H.testBit ((a + b) % MM) = true)
    (h : topC l m g K H nH ts tsAll k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    (hk : k' ≤ k) (ha : R a ≠ 0) (hb' : R b ≠ 0) (hab : a ≠ b)
    (hstep :
      (∃ k0 d S1, k' = k0 + 1 ∧ Bi Z0 d a b S S1 ∧ LiveI (Allow R (headN ts)) m T k0 t S1) ∨
      (t = 1 ∧ ∃ k0 d S1 S2, k' = k0 + 2 ∧ Bi Z0 d a b S S1 ∧ Un m (op d a b) S1 S2 ∧ LiveI (Allow R (headN ts)) m T k0 0 S2))
    (hmW : ∀ q < k', ∀ u ≤ t, ¬ Steps m T q u (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  have hlow : ∀ q < k', ∀ u ≤ t, ¬ Steps m T q u (C m (S : Set ℕ)) :=
    fun q hq u hu' hst => hmW q hq u hu' (hst.widen (C_mono Set.subset_union_right))
  have hl0 : Live Z0 m T k' t S := by
    rcases hstep with ⟨k0, d, S1, rfl, hbi, hl1⟩ | ⟨rfl, k0, d, S1, S2, rfl, hbi, hu, hl2⟩
    · exact hbi.live hl1.toLive0
    · exact hbi.live (hu.live hl2.toLive0)
  have hmin : MinB Z0 m T k' t S := ⟨hl0, hlow⟩
  unfold topC at h
  rw [bR, pos_eq] at h
  cases h0 : Nat.ble v.length 1 with
  | true => rw [h0] at h; simp at h
  | false =>
    rw [h0, Bool.cond_false] at h
    obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
    have hy := (hFy _).symm.trans h
    beta_reduce at hy
    have hP := (or_false' hy).1
    rw [beq_f hH0, beq_f hHFF] at hP
    change node (midSel (look1 l m g K K ts) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)
      (pos' t) l (k - t - y) v.length v (fun h xs => pairsC H h (fs xs)) = false at hP
    rw [node_eq] at hP
    have hpw := pairsC_false hP
    refine topC_pair_core (K := K) X hRval ht1 hN hs hcod hk hlow hmW ha hb' hstep hyk ?_
    intro wa wc hwa hwc heqa heqc
    subst heqa heqc
    have hwar : wa.r ≠ 0 := by rw [hcod wa hwa]; exact ha
    have hwcr : wc.r ≠ 0 := by rw [hcod wc hwc]; exact hb'
    have hms : modSum wa.r wc.r = (wa.s + wc.s) % MM := by
      rw [hcod wa hwa, hcod wc hwc, hRval _ ha, hRval _ hb', modSum_eq]
    have hsym : Std.Symm (fun x1 x2 : L_meta_59841.X =>
        hbr H (modSum x1.w.r x2.w.r) = true →
        pair (modeF v.length (k - t - y) (midSel (look1 l m g K K ts) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)) x1 x2 = false ∨
        pair (modeF v.length (k - t - y) (midSel (look1 l m g K K ts) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)) x2 x1 = false) :=
      ⟨fun _ _ h e => by rw [modSum_comm] at e; exact (h e).symm⟩
    exact (hpw.imp (S := fun x1 x2 => hbr H (modSum x1.w.r x2.w.r) = true →
        pair (modeF v.length (k - t - y) (midSel (look1 l m g K K ts) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)) x1 x2 = false ∨
        pair (modeF v.length (k - t - y) (midSel (look1 l m g K K ts) l m g (k - 1) t (k - t - y) (Nat.pred v.length) z v)) x2 x1 = false)
        fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem hwa) hwar) (fs_mem (List.mem_map_of_mem hwc) hwcr)
      (fun e => hab (congrArg L_meta_59841.X.s e)) (by change hbr H (modSum wa.r wc.r) = true; rw [hms, hbr_eq]; exact hH)
end sound_search
lemma two_pow_NN_eq : 1 <<< NN = 2 ^ NN := by rw [Nat.shiftLeft_eq, one_mul]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma FULL_eq : FULL = 2 ^ NN - 1 := by rw [← two_pow_NN_eq]; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma TG_lt : TG < 2 ^ NN := by rw [← two_pow_NN_eq]; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma AA_lt : AA < 2 ^ NN := by rw [← two_pow_NN_eq]; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma FPM_lt : FPM < 2 ^ NN := by rw [← two_pow_NN_eq]; decide +kernel
lemma shl_lt (a n m : ℕ) (h : a < 2 ^ m) : a <<< n < 2 ^ (m + n) := by
  rw [Nat.shiftLeft_eq, pow_add]
  have := Nat.two_pow_pos n
  nlinarith
lemma mz_lt (Z : ℕ) : mz Z < 2 ^ (2 * NN) := by
  have hl : lz Z < 2 ^ NN := Nat.lt_of_le_of_lt Nat.and_le_left AA_lt
  have hf : fz Z < 2 ^ NN := Nat.lt_of_le_of_lt Nat.and_le_left FPM_lt
  have h1 : (lz Z ||| fz Z) < 2 ^ NN := Nat.or_lt_two_pow hl hf
  have h2 : (lz Z <<< NN) < 2 ^ (2 * NN) := by
    have := shl_lt (lz Z) NN NN hl
    rwa [show NN + NN = 2 * NN by omega] at this
  have h1' : (lz Z ||| fz Z) < 2 ^ (2 * NN) := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have e : mz Z = (lz Z ||| fz Z) ||| (lz Z <<< NN) := rfl
  rw [e]
  exact Nat.or_lt_two_pow h1' h2
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, nsl, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
    right
    simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma raw_good : rawP.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawP) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a (fun a => st w.b (fun b => st w.c (fun c => st w.r (fun r => frc v (fun rs => h (⟨s, a, b, c, r⟩ :: rs))))))) = _
    simp only [st_eq, ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} {h : List W → Bool} :
    ∀ {c : ℕ}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
      ∀ r : List W, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v generalizing h with
  | nil =>
    intro c _ hh r hr _
    cases hr; exact hh
  | cons w v ih =>
    intro c hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) (fun c => anySub d l v c (fun r => h (w :: r)))) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      cases hr with
      | cons _ hr =>
        have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
          intro i hi; obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
          rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
def WZ (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawP, x = w &&& mz Z}
def HasGrade (t : ℕ) (g : ℕ × ℕ) : Prop :=
  ∀ q u, u ≤ t → q < g.2 + u → ¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ g.1))
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ Z) : Im (mz Z') S ⊆ WZ Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K t : ℕ) :
    pL (Q.map fun e => 16 + (K - t - e.2)) = pk (PZ Q).length (fun j => 16 + (K - t - (Q.getD j (0, K - t)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
def pull (B : ℕ) (f : ℕ → ℕ) (m w : ℕ) : ℕ :=
  ∑ k ∈ Finset.range B, if m.testBit k && w.testBit (f k) then 2 ^ k else 0
lemma pull_lt (B : ℕ) (f : ℕ → ℕ) (m w : ℕ) : pull B f m w < 2 ^ B := by
  induction B with
  | zero => simp [pull]
  | succ B ih =>
    rw [pull, Finset.sum_range_succ, ← pull]
    have hpow : 2 ^ (B + 1) = 2 ^ B + 2 ^ B := by rw [pow_succ]; omega
    split_ifs <;> omega
lemma pull_bit (B : ℕ) (f : ℕ → ℕ) (m w k : ℕ) :
    (pull B f m w).testBit k = (decide (k < B) && m.testBit k && w.testBit (f k)) := by
  induction B with
  | zero => simp [pull]
  | succ B ih =>
    rw [pull, Finset.sum_range_succ, ← pull]
    have hlt := pull_lt B f m w
    have h1 : ∀ c : ℕ, (pull B f m w + c * 2 ^ B).testBit k = if k < B then (pull B f m w).testBit k else c.testBit (k - B) := by
      intro c
      rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hb : (m.testBit B && w.testBit (f B)) = true
    · rw [ite_eq_left hb]
      have h2 := h1 1
      simp only [one_mul] at h2
      rw [h2]
      split_ifs with hk
      · rw [ih]; simp [hk, show k < B + 1 by omega]
      · by_cases he : k = B
        · subst he; simp [hb]
        · have hgt : ¬ k < B + 1 := by omega
          have hsub : k - B ≠ 0 := by omega
          rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hsub)]
          simp [hgt]
    · rw [ite_eq_right hb, Nat.add_zero, ih]
      by_cases hk : k < B
      · simp [hk, show k < B + 1 by omega]
      · by_cases he : k = B
        · subst he
          simp only [Bool.and_eq_true] at hb
          cases hm : m.testBit k <;> cases hw : w.testBit (f k) <;> simp_all
        · simp [hk, show ¬ k < B + 1 by omega]
lemma pull_zero (B : ℕ) (f : ℕ → ℕ) (m : ℕ) : pull B f m 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro k; simp [pull_bit]
lemma pull_mask {B : ℕ} {f : ℕ → ℕ} {m m' : ℕ} (hm : m < 2 ^ B)
    (hm' : ∀ k < B, m.testBit k = true → m'.testBit (f k) = true) : pull B f m m' = m := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [pull_bit]
  by_cases hk : k < B
  · cases hmk : m.testBit k
    · simp [hk]
    · simp [hk, hm' k hk hmk]
  · have hlt : m < 2 ^ k := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hk, Nat.testBit_lt_two_pow hlt]
lemma pull_op (B : ℕ) (f : ℕ → ℕ) (m : ℕ) (d : Bool) (a b : ℕ) :
    pull B f m (op d a b) = op d (pull B f m a) (pull B f m b) := by
  apply Nat.eq_of_testBit_eq; intro k
  cases d <;> simp [op_bit, pull_bit] <;> cases decide (k < B) <;> cases m.testBit k <;>
    cases a.testBit (f k) <;> cases b.testBit (f k) <;> rfl
lemma pull_xor {B : ℕ} {f : ℕ → ℕ} {m m' : ℕ} (hm : m < 2 ^ B)
    (hm' : ∀ k < B, m.testBit k = true → m'.testBit (f k) = true) (a : ℕ) :
    pull B f m (a ^^^ m') = pull B f m a ^^^ m := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, pull_bit, pull_bit, Nat.testBit_xor]
  by_cases hk : k < B
  · cases hmk : m.testBit k
    · simp [hk]
    · simp [hk, hm' k hk hmk]
  · have hlt : m < 2 ^ k := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hk, Nat.testBit_lt_two_pow hlt]
lemma pull_invol {B : ℕ} {f : ℕ → ℕ} {m : ℕ} (hm : m < 2 ^ B)
    (hfB : ∀ k < B, m.testBit k = true → f k < B)
    (hfm : ∀ k < B, m.testBit k = true → m.testBit (f k) = true)
    (hfinv : ∀ k < B, m.testBit k = true → f (f k) = k)
    {w : ℕ} (hw : w &&& m = w) : pull B f m (pull B f m w) = w := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [pull_bit, pull_bit]
  by_cases hk : k < B
  · cases hmk : m.testBit k
    · have := congrArg (fun x => x.testBit k) hw
      simp [hmk] at this; simp [hk, this]
    · simp [hk, hfB k hk hmk, hfm k hk hmk, hfinv k hk hmk]
  · have hlt : w < 2 ^ B := Nat.lt_of_le_of_lt (by rw [← hw]; exact Nat.and_le_right) hm
    have hlt2 : w < 2 ^ k := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hk, Nat.testBit_lt_two_pow hlt2]
lemma Steps.pullMap {B : ℕ} {f : ℕ → ℕ} {m m' T T' : ℕ}
    (hm : m < 2 ^ B)
    (hm' : ∀ k < B, m.testBit k = true → m'.testBit (f k) = true)
    (hT : pull B f m T' = T)
    {q u : ℕ} {S' : Set ℕ} (h : Steps m' T' q u S') :
    Steps m T q u (pull B f m '' S') := by
  induction h with
  | done hmem => exact .done ⟨_, hmem, hT⟩
  | un ha _ ih =>
    refine .un ⟨_, ha, rfl⟩ (ih.widen ?_)
    rintro _ ⟨x, rfl | hx, rfl⟩
    · exact Or.inl (pull_xor hm hm' _)
    · exact Or.inr ⟨x, hx, rfl⟩
  | @bi _ _ _ d _ _ ha hb _ ih =>
    refine .bi (d := d) ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩ (ih.widen ?_)
    rintro _ ⟨x, rfl | hx, rfl⟩
    · exact Or.inl (pull_op B f m _ _ _)
    · exact Or.inr ⟨x, hx, rfl⟩
lemma Live.pullMap {B : ℕ} {f : ℕ → ℕ} {m T : ℕ}
    (hm : m < 2 ^ B)
    (hfB : ∀ k < B, m.testBit k = true → f k < B)
    (hfm : ∀ k < B, m.testBit k = true → m.testBit (f k) = true)
    (hfinv : ∀ k < B, m.testBit k = true → f (f k) = k)
    (hT : pull B f m T = T)
    {k t : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x) (hl : Live Z0 m T k t S) :
    Live Z0 m T k t (S.image (pull B f m)) := by
  induction hl with
  | stop => simp [hT]; exact .stop
  | @un k t a U hl ih =>
    have hU : ∀ x ∈ insert (a ^^^ m) U, x &&& m = x := by
      intro x hx; simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rw [and_neg (Nat.and_self m), hS a (by simp)]
      · exact hS x (by simp [hx])
    have := ih hU
    rw [Finset.image_insert, pull_xor hm hfm a] at this
    rw [Finset.image_insert]
    exact .un this
  | @bi k t d a b U hab hal hl ih =>
    have hU : ∀ x ∈ insert (op d a b) U, x &&& m = x := by
      intro x hx; simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rw [and_op, hS a (by simp), hS b (by simp)]
      · exact hS x (by simp [hx])
    have := ih hU
    rw [Finset.image_insert, pull_op] at this
    rw [Finset.image_insert, Finset.image_insert]
    have hne : pull B f m a ≠ pull B f m b := fun e => hab (by
      have := congrArg (pull B f m) e
      rwa [pull_invol hm hfB hfm hfinv (hS a (by simp)), pull_invol hm hfB hfm hfinv (hS b (by simp))] at this)
    exact .bi hne (al0 _ _ _) this
lemma Bi.pullMap {B : ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hm : m < 2 ^ B)
    (hfB : ∀ k < B, m.testBit k = true → f k < B)
    (hfm : ∀ k < B, m.testBit k = true → m.testBit (f k) = true)
    (hfinv : ∀ k < B, m.testBit k = true → f (f k) = k)
    {d : Bool} {a b : ℕ} {S S1 : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x) (hb : Bi Z0 d a b S S1) :
    Bi Z0 d (pull B f m a) (pull B f m b) (S.image (pull B f m)) (S1.image (pull B f m)) := by
  obtain ⟨hab, U, rfl, rfl, _⟩ := hb
  have hne : pull B f m a ≠ pull B f m b := fun e => hab (by
    have := congrArg (pull B f m) e
    rwa [pull_invol hm hfB hfm hfinv (hS a (by simp)), pull_invol hm hfB hfm hfinv (hS b (by simp))] at this)
  refine ⟨hne, U.image (pull B f m), ?_, ?_, al0 _ _ _⟩
  · rw [Finset.image_insert, Finset.image_insert]
  · rw [Finset.image_insert, pull_op]
def sigF (k : ℕ) : ℕ := if k < NN then sigMapLo.getD k 0 else NN + sigMapLo.getD (k - NN) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma sigMap_ok : (List.range NN).all (fun k =>
    let sk := sigMapLo.getD k 0
    decide (sk < NN) && Nat.beq (sigMapLo.getD sk 0) k &&
    (AA.testBit sk == AA.testBit k) &&
    (FPM.testBit sk == FPM.testBit k) &&
    (TG.testBit sk == TG.testBit k) &&
    (List.range 8).all (fun i =>
      ((rawP.getD i 0).testBit sk == (rawP.getD (sigV i) 0).testBit k) &&
      ((rawP.getD i 0).testBit (NN + sk) == (rawP.getD (sigV i) 0).testBit (NN + k)))) = true := by decide +kernel
lemma sigV_lt {i : ℕ} (hi : i < 8) : sigV i < 8 := by interval_cases i <;> decide
lemma sigV_invol {i : ℕ} (hi : i < 8) : sigV (sigV i) = i := by interval_cases i <;> decide
lemma sigZ_bit_lo (Z : ℕ) {i : ℕ} (hi : i < 8) : (sigZ Z).testBit i = Z.testBit (sigV i) := by
  have aux : ∀ (l : List ℕ), (∀ r ∈ l, r < 8) → ∀ j < 8,
      (l.foldr (fun r acc => acc ||| (if Z.testBit r then 2 ^ sigV r else 0) ||| (if Z.testBit (r + 8) then 2 ^ (sigV r + 8) else 0)) 0).testBit j =
      (decide (sigV j ∈ l) && Z.testBit (sigV j)) := by
    intro l hl j hj
    induction l with
    | nil => simp
    | cons r l ih =>
      have hr8 : r < 8 := hl r (by simp)
      have ih := ih (fun x hx => hl x (by simp [hx]))
      simp only [List.foldr_cons, Nat.testBit_or, ih]
      have hhi : (if Z.testBit (r + 8) then 2 ^ (sigV r + 8) else 0).testBit j = false := by
        split_ifs
        · rw [Nat.testBit_two_pow]; simp [show sigV r + 8 ≠ j by omega]
        · simp
      rw [hhi, Bool.or_false]
      by_cases hr : sigV r = j
      · have heq : r = sigV j := by rw [← hr, sigV_invol hr8]
        subst heq
        split_ifs with hZ <;> simp [hZ, sigV_invol hj]
      · have hne : sigV j ≠ r := fun e => hr (e ▸ sigV_invol hj)
        have hlo : (if Z.testBit r then 2 ^ sigV r else 0).testBit j = false := by
          split_ifs
          · rw [Nat.testBit_two_pow]; simp [hr]
          · simp
        simp [hlo, hne]
  have h1 := aux (List.range 8) (fun r hr => List.mem_range.1 hr) i hi
  have hmem : sigV i ∈ List.range 8 := List.mem_range.2 (sigV_lt hi)
  simp only [sigZ, hmem, decide_true, Bool.true_and] at h1 ⊢
  exact h1
lemma sigZ_bit_hi (Z : ℕ) {i : ℕ} (hi : i < 8) : (sigZ Z).testBit (i + 8) = Z.testBit (sigV i + 8) := by
  have aux : ∀ (l : List ℕ), (∀ r ∈ l, r < 8) → ∀ j < 8,
      (l.foldr (fun r acc => acc ||| (if Z.testBit r then 2 ^ sigV r else 0) ||| (if Z.testBit (r + 8) then 2 ^ (sigV r + 8) else 0)) 0).testBit (j + 8) =
      (decide (sigV j ∈ l) && Z.testBit (sigV j + 8)) := by
    intro l hl j hj
    induction l with
    | nil => simp
    | cons r l ih =>
      have hr8 : r < 8 := hl r (by simp)
      have ih := ih (fun x hx => hl x (by simp [hx]))
      simp only [List.foldr_cons, Nat.testBit_or, ih]
      have hlo : (if Z.testBit r then 2 ^ sigV r else 0).testBit (j + 8) = false := by
        split_ifs
        · rw [Nat.testBit_two_pow]; have := sigV_lt hr8; simp [show sigV r ≠ j + 8 by omega]
        · simp
      rw [hlo, Bool.or_false]
      by_cases hr : sigV r = j
      · have heq : r = sigV j := by rw [← hr, sigV_invol hr8]
        subst heq
        split_ifs with hZ <;> simp [hZ, sigV_invol hj]
      · have hne : sigV j ≠ r := fun e => hr (e ▸ sigV_invol hj)
        have hhi : (if Z.testBit (r + 8) then 2 ^ (sigV r + 8) else 0).testBit (j + 8) = false := by
          split_ifs
          · rw [Nat.testBit_two_pow]; simp [hr]
          · simp
        simp [hhi, hne]
  have h1 := aux (List.range 8) (fun r hr => List.mem_range.1 hr) i hi
  have hmem : sigV i ∈ List.range 8 := List.mem_range.2 (sigV_lt hi)
  simp only [sigZ, hmem, decide_true, Bool.true_and] at h1 ⊢
  exact h1
lemma sigMap_prop {k : ℕ} (hk : k < NN) :
    sigMapLo.getD k 0 < NN ∧ sigMapLo.getD (sigMapLo.getD k 0) 0 = k ∧
    AA.testBit (sigMapLo.getD k 0) = AA.testBit k ∧ FPM.testBit (sigMapLo.getD k 0) = FPM.testBit k ∧
    TG.testBit (sigMapLo.getD k 0) = TG.testBit k ∧
    ∀ i < 8, (rawP.getD i 0).testBit (sigMapLo.getD k 0) = (rawP.getD (sigV i) 0).testBit k ∧
             (rawP.getD i 0).testBit (NN + sigMapLo.getD k 0) = (rawP.getD (sigV i) 0).testBit (NN + k) := by
  have h := List.all_eq_true.1 sigMap_ok k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
lemma kz_bit (Z k : ℕ) (hk : k < NN) :
    (kz Z).testBit k = (List.range 8).any (fun i =>
      (Z.testBit i && ((rawP.getD i 0).testBit k || (rawP.getD i 0).testBit (NN + k))) ||
      (Z.testBit (i + 8) && (!((rawP.getD i 0).testBit k) || (AA.testBit k && !((rawP.getD i 0).testBit (NN + k)))))) := by
  have hF : FULL.testBit k = true := by
    rw [FULL_eq, Nat.testBit_two_pow_sub_one]; simpa using hk
  have aux : ∀ l : List ℕ, (l.foldr (fun i x =>
      let a := rawP.getD i 0
      let b := Nat.shiftRight a NN
      let z0 := if Z.testBit i then Nat.land (Nat.lor a b) FULL else 0
      let z1 := if Z.testBit (i + 8) then Nat.lor (Nat.land (Nat.xor a FULL) FULL) (Nat.land (Nat.xor b FULL) AA) else 0
      Nat.lor x (Nat.lor z0 z1)) 0).testBit k =
      l.any (fun i =>
        (Z.testBit i && ((rawP.getD i 0).testBit k || (rawP.getD i 0).testBit (NN + k))) ||
        (Z.testBit (i + 8) && (!((rawP.getD i 0).testBit k) || (AA.testBit k && !((rawP.getD i 0).testBit (NN + k)))))) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.foldr_cons, List.any_cons, no, nl, nx, nsr, Nat.testBit_or] at ih ⊢
      rw [ih]
      cases h0 : Z.testBit i <;> cases h1 : Z.testBit (i + 8) <;>
        simp [hF, Nat.testBit_shiftRight, Bool.and_comm, Bool.or_comm, Bool.or_left_comm]
  exact aux (List.range 8)
lemma kz_sig (Z k : ℕ) (hk : k < NN) : (kz (sigZ Z)).testBit (sigMapLo.getD k 0) = (kz Z).testBit k := by
  have hp := sigMap_prop hk
  rw [kz_bit (sigZ Z) _ hp.1, kz_bit Z k hk]
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨sigV i, sigV_lt hi, ?_⟩
    rw [sigZ_bit_lo Z hi, sigZ_bit_hi Z hi, (hp.2.2.2.2.2 i hi).1, (hp.2.2.2.2.2 i hi).2, hp.2.2.1] at h
    exact h
  · rintro ⟨i, hi, h⟩
    refine ⟨sigV i, sigV_lt hi, ?_⟩
    have hsi := sigV_lt hi
    rw [sigZ_bit_lo Z hsi, sigZ_bit_hi Z hsi, sigV_invol hi, (hp.2.2.2.2.2 (sigV i) hsi).1, (hp.2.2.2.2.2 (sigV i) hsi).2, sigV_invol hi, hp.2.2.1]
    exact h
lemma lz_sig (Z k : ℕ) (hk : k < NN) : (lz (sigZ Z)).testBit (sigMapLo.getD k 0) = (lz Z).testBit k := by
  have hp := sigMap_prop hk
  have hF1 : FULL.testBit (sigMapLo.getD k 0) = true := by
    rw [FULL_eq, Nat.testBit_two_pow_sub_one]; simpa using hp.1
  have hF2 : FULL.testBit k = true := by
    rw [FULL_eq, Nat.testBit_two_pow_sub_one]; simpa using hk
  simp only [lz, nl, nx, Nat.testBit_and, Nat.testBit_xor, hF1, hF2, hp.2.2.1, kz_sig Z k hk]
lemma fz_sig (Z k : ℕ) (hk : k < NN) : (fz (sigZ Z)).testBit (sigMapLo.getD k 0) = (fz Z).testBit k := by
  have hp := sigMap_prop hk
  have hF1 : FULL.testBit (sigMapLo.getD k 0) = true := by
    rw [FULL_eq, Nat.testBit_two_pow_sub_one]; simpa using hp.1
  have hF2 : FULL.testBit k = true := by
    rw [FULL_eq, Nat.testBit_two_pow_sub_one]; simpa using hk
  simp only [fz, nl, nx, Nat.testBit_and, Nat.testBit_xor, hF1, hF2, hp.2.2.2.1, kz_sig Z k hk]
lemma mz_sig (Z k : ℕ) (hk : k < 2 * NN) : (mz (sigZ Z)).testBit (sigF k) = (mz Z).testBit k := by
  by_cases h1 : k < NN
  · have hp := sigMap_prop h1
    simp only [sigF, h1, ite_true, mz, no, nsl, Nat.testBit_or, Nat.testBit_shiftLeft,
      show ¬ NN ≤ sigMapLo.getD k 0 by omega, show ¬ NN ≤ k by omega, decide_false, Bool.false_and, Bool.or_false,
      lz_sig Z k h1, fz_sig Z k h1]
  · have h2 : k - NN < NN := by omega
    have hp := sigMap_prop h2
    simp only [sigF, h1, ite_false, mz, no, nsl, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hlt1 : (lz (sigZ Z) ||| fz (sigZ Z)) < 2 ^ NN :=
      Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left AA_lt) (Nat.lt_of_le_of_lt Nat.and_le_left FPM_lt)
    have hlt2 : (lz Z ||| fz Z) < 2 ^ NN :=
      Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left AA_lt) (Nat.lt_of_le_of_lt Nat.and_le_left FPM_lt)
    have hlo1 : (lz (sigZ Z) ||| fz (sigZ Z)).testBit (NN + sigMapLo.getD (k - NN) 0) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) (by omega)))
    have hlo2 : (lz Z ||| fz Z).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [Nat.testBit_or] at hlo1 hlo2
    rw [hlo1, hlo2, Bool.false_or, Bool.false_or]
    simp only [show NN ≤ NN + sigMapLo.getD (k - NN) 0 by omega, show NN ≤ k by omega,
      decide_true, Bool.true_and, Nat.add_sub_cancel_left]
    exact lz_sig Z (k - NN) h2
lemma pull_sig_tz (Z : ℕ) : pull (2 * NN) sigF (mz Z) (tz (sigZ Z)) = tz Z := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [pull_bit]
  by_cases hk : k < 2 * NN
  · simp only [hk, decide_true, Bool.true_and, tz, nl, Nat.testBit_and, mz_sig Z k hk]
    by_cases h1 : k < NN
    · have hp := sigMap_prop h1
      simp only [sigF, h1, ite_true, hp.2.2.2.2.1]
      cases (mz Z).testBit k <;> simp
    · have hlt : TG < 2 ^ (NN + sigMapLo.getD (k - NN) 0) :=
        lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega))
      have hlt2 : TG < 2 ^ k := lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega))
      simp only [sigF, h1, ite_false, Nat.testBit_lt_two_pow hlt, Nat.testBit_lt_two_pow hlt2, Bool.false_and, Bool.and_false]
  · simp only [hk, decide_false, Bool.false_and, tz, nl, Nat.testBit_and]
    have hlt : mz Z < 2 ^ k := lt_of_lt_of_le (mz_lt Z) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]
lemma pull_sig_rawP (Z i : ℕ) (hi : i < 8) :
    pull (2 * NN) sigF (mz Z) (rawP.getD i 0 &&& mz (sigZ Z)) = rawP.getD (sigV i) 0 &&& mz Z := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [pull_bit, Nat.testBit_and, Nat.testBit_and]
  by_cases hk : k < 2 * NN
  · simp only [hk, decide_true, Bool.true_and, mz_sig Z k hk]
    by_cases h1 : k < NN
    · have hp := sigMap_prop h1
      simp only [sigF, h1, ite_true, (hp.2.2.2.2.2 i hi).1]
      cases (mz Z).testBit k <;> simp
    · have h2 : k - NN < NN := by omega
      have hp := sigMap_prop h2
      have hkeq : NN + (k - NN) = k := by omega
      simp only [sigF, h1, ite_false, (hp.2.2.2.2.2 i hi).2, hkeq]
      cases (mz Z).testBit k <;> simp
  · have hlt : mz Z < 2 ^ k := lt_of_lt_of_le (mz_lt Z) (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hk, Nat.testBit_lt_two_pow hlt]
lemma grade_sig {t Z g : ℕ} (h : HasGrade t (Z, g)) : HasGrade t (sigZ Z, g) := by
  intro q u hu hq st
  have hst := st.pullMap (B := 2 * NN) (f := sigF) (m := mz Z) (mz_lt Z)
    (fun k hk hm => by rw [mz_sig Z k hk]; exact hm) (pull_sig_tz Z)
  refine h q u hu hq (hst.widen ?_)
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with ⟨w, hw, rfl⟩ | hx
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hw
    have hi8 : i < 8 := by simpa [rawP] using hi
    have hget : rawP.getD i 0 = w := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact he
    rw [← hget, pull_sig_rawP Z i hi8]
    refine Or.inl ⟨rawP.getD (sigV i) 0, ?_, rfl⟩
    have hsv := sigV_lt hi8
    have hlen : sigV i < rawP.length := by simpa [rawP] using hsv
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; exact List.getElem_mem hlen
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [pull_zero]; exact Or.inr (Or.inl rfl)
    · rw [pull_mask (mz_lt Z) (fun k hk hm => by rw [mz_sig Z k hk]; exact hm)]; exact Or.inr (Or.inr rfl)
lemma sigZ_zero : sigZ 0 = 0 := by decide +kernel
lemma sigF_lt {k : ℕ} (hk : k < 2 * NN) : sigF k < 2 * NN := by
  by_cases h1 : k < NN
  · simp only [sigF, h1, ite_true]; have := (sigMap_prop h1).1; omega
  · simp only [sigF, h1, ite_false]; have := (sigMap_prop (show k - NN < NN by omega)).1; omega
lemma sigF_invol {k : ℕ} (hk : k < 2 * NN) : sigF (sigF k) = k := by
  by_cases h1 : k < NN
  · have hp := sigMap_prop h1
    simp only [sigF, h1, ite_true, hp.1, hp.2.1]
  · have h2 : k - NN < NN := by omega
    have hp := sigMap_prop h2
    simp only [sigF, h1, ite_false, show ¬ NN + sigMapLo.getD (k - NN) 0 < NN by omega, Nat.add_sub_cancel_left, hp.2.1]
    omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma sigZ_16 : sigZ 16 = 16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma sigZ_1 : sigZ 1 = 4 := by decide +kernel
lemma mz_sig_fix (Z : ℕ) (hZ : sigZ Z = Z) (k : ℕ) (hk : k < 2 * NN) : (mz Z).testBit (sigF k) = (mz Z).testBit k := by
  have := mz_sig Z k hk; rwa [hZ] at this
lemma pull_sig_tz_fix (Z : ℕ) (hZ : sigZ Z = Z) : pull (2 * NN) sigF (mz Z) (tz Z) = tz Z := by
  have := pull_sig_tz Z; rwa [hZ] at this
lemma pull_sig_rawP_fix (Z : ℕ) (hZ : sigZ Z = Z) (i : ℕ) (hi : i < 8) :
    pull (2 * NN) sigF (mz Z) (rawP.getD i 0 &&& mz Z) = rawP.getD (sigV i) 0 &&& mz Z := by
  have := pull_sig_rawP Z i hi; rwa [hZ] at this
lemma sig_WZ (Z : ℕ) (hZ : sigZ Z = Z) : ∀ x ∈ WZ Z, pull (2 * NN) sigF (mz Z) x ∈ WZ Z := by
  rintro x ⟨w, hw, rfl⟩
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hw
  have hi8 : i < 8 := by simpa [rawP] using hi
  have hget : rawP.getD i 0 = w := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact he
  rw [← hget, pull_sig_rawP_fix Z hZ i hi8]
  refine ⟨rawP.getD (sigV i) 0, ?_, rfl⟩
  have hlen : sigV i < rawP.length := by simpa [rawP] using sigV_lt hi8
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; exact List.getElem_mem hlen
def tau0F (k : ℕ) : ℕ := if k < NN then tau0MapLo.getD k 0 else NN + tau0MapLo.getD (k - NN) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma tau0Map_ok : (List.range NN).all (fun k =>
    if (mz 1).testBit k then
      let tk := tau0MapLo.getD k 0
      decide (tk < NN) && (mz 1).testBit tk && Nat.beq (tau0MapLo.getD tk 0) k &&
      ((tz 1).testBit tk == (tz 1).testBit k) &&
      ((mz 1).testBit (NN + tk) == (mz 1).testBit (NN + k)) &&
      (List.range 8).all (fun i =>
        ((rawP.getD i 0).testBit tk == (rawP.getD (tau0V i) 0).testBit k) &&
        (!(mz 1).testBit (NN + k) || ((rawP.getD i 0).testBit (NN + tk) == (rawP.getD (tau0V i) 0).testBit (NN + k))))
    else true) = true := by decide +kernel
lemma tau0V_lt {i : ℕ} (hi : i < 8) : tau0V i < 8 := by interval_cases i <;> decide
lemma mz1_hi_imp_lo {k : ℕ} (_hk : k < NN) (h : (mz 1).testBit (NN + k) = true) : (mz 1).testBit k = true := by
  have hlt : (lz 1 ||| fz 1) < 2 ^ NN :=
    Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left AA_lt) (Nat.lt_of_le_of_lt Nat.and_le_left FPM_lt)
  have hlo : (lz 1 ||| fz 1).testBit (NN + k) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
  simp only [Nat.testBit_or] at hlo
  simp only [mz, no, nsl, Nat.testBit_or, Nat.testBit_shiftLeft] at h ⊢
  rw [hlo, Bool.false_or] at h
  simp only [show NN ≤ NN + k by omega, decide_true, Bool.true_and, Nat.add_sub_cancel_left] at h
  simp [h]
lemma tau0Map_prop {k : ℕ} (hk : k < NN) (hm : (mz 1).testBit k = true) :
    tau0MapLo.getD k 0 < NN ∧ (mz 1).testBit (tau0MapLo.getD k 0) = true ∧ tau0MapLo.getD (tau0MapLo.getD k 0) 0 = k ∧
    (tz 1).testBit (tau0MapLo.getD k 0) = (tz 1).testBit k ∧ (mz 1).testBit (NN + tau0MapLo.getD k 0) = (mz 1).testBit (NN + k) ∧
    ∀ i < 8, (rawP.getD i 0).testBit (tau0MapLo.getD k 0) = (rawP.getD (tau0V i) 0).testBit k ∧
      ((mz 1).testBit (NN + k) = true → (rawP.getD i 0).testBit (NN + tau0MapLo.getD k 0) = (rawP.getD (tau0V i) 0).testBit (NN + k)) := by
  have h := List.all_eq_true.1 tau0Map_ok k (List.mem_range.2 hk)
  simp only [hm, ite_true, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, fun i hi => ⟨(h.2 i hi).1, fun hhi => ?_⟩⟩
  rcases (h.2 i hi).2 with hc | hc
  · rw [hhi] at hc; simp at hc
  · exact hc
lemma tau0F_lt {k : ℕ} (hk : k < 2 * NN) (hm : (mz 1).testBit k = true) : tau0F k < 2 * NN := by
  by_cases h1 : k < NN
  · simp only [tau0F, h1, ite_true]; have := (tau0Map_prop h1 hm).1; omega
  · have h2 : k - NN < NN := by omega
    have hkeq : NN + (k - NN) = k := by omega
    have hlo : (mz 1).testBit (k - NN) = true := mz1_hi_imp_lo h2 (by rw [hkeq]; exact hm)
    simp only [tau0F, h1, ite_false]; have := (tau0Map_prop h2 hlo).1; omega
lemma tau0F_m1 {k : ℕ} (hk : k < 2 * NN) (hm : (mz 1).testBit k = true) : (mz 1).testBit (tau0F k) = true := by
  by_cases h1 : k < NN
  · simp only [tau0F, h1, ite_true]; exact (tau0Map_prop h1 hm).2.1
  · have h2 : k - NN < NN := by omega
    have hkeq : NN + (k - NN) = k := by omega
    have hlo : (mz 1).testBit (k - NN) = true := mz1_hi_imp_lo h2 (by rw [hkeq]; exact hm)
    simp only [tau0F, h1, ite_false]
    rw [(tau0Map_prop h2 hlo).2.2.2.2.1, hkeq]; exact hm
lemma tau0F_invol {k : ℕ} (hk : k < 2 * NN) (hm : (mz 1).testBit k = true) : tau0F (tau0F k) = k := by
  by_cases h1 : k < NN
  · have hp := tau0Map_prop h1 hm
    simp only [tau0F, h1, ite_true, hp.1, hp.2.2.1]
  · have h2 : k - NN < NN := by omega
    have hkeq : NN + (k - NN) = k := by omega
    have hlo : (mz 1).testBit (k - NN) = true := mz1_hi_imp_lo h2 (by rw [hkeq]; exact hm)
    have hp := tau0Map_prop h2 hlo
    simp only [tau0F, h1, ite_false, show ¬ NN + tau0MapLo.getD (k - NN) 0 < NN by omega, Nat.add_sub_cancel_left, hp.2.2.1]
    omega
lemma pull_tau0_tz1 : pull (2 * NN) tau0F (mz 1) (tz 1) = tz 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [pull_bit]
  by_cases hk : k < 2 * NN
  · cases hmk : (mz 1).testBit k
    · simp only [hk, decide_true, Bool.false_and, tz, nl, Nat.testBit_and, hmk, Bool.and_false]
    · by_cases h1 : k < NN
      · have hp := tau0Map_prop h1 hmk
        simp only [hk, decide_true, Bool.true_and, tau0F, h1, ite_true, hp.2.2.2.1]
      · have hlt1 : TG < 2 ^ (NN + tau0MapLo.getD (k - NN) 0) :=
          lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega))
        have hlt2 : TG < 2 ^ k := lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega))
        simp only [hk, decide_true, Bool.true_and, tau0F, h1, ite_false, tz, nl, Nat.testBit_and,
          Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2, Bool.false_and]
  · have hlt : mz 1 < 2 ^ k := lt_of_lt_of_le (mz_lt 1) (Nat.pow_le_pow_right (by omega) (by omega))
    simp only [hk, decide_false, Bool.false_and, tz, nl, Nat.testBit_and, Nat.testBit_lt_two_pow hlt, Bool.and_false]
lemma pull_tau0_rawP (i : ℕ) (hi : i < 8) :
    pull (2 * NN) tau0F (mz 1) (rawP.getD i 0 &&& mz 1) = rawP.getD (tau0V i) 0 &&& mz 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [pull_bit, Nat.testBit_and, Nat.testBit_and]
  by_cases hk : k < 2 * NN
  · cases hmk : (mz 1).testBit k
    · simp only [hk, decide_true, Bool.false_and, Bool.and_false]
    · by_cases h1 : k < NN
      · have hp := tau0Map_prop h1 hmk
        simp only [hk, decide_true, Bool.true_and, tau0F, h1, ite_true, hp.2.1, Bool.and_true, (hp.2.2.2.2.2 i hi).1]
      · have h2 : k - NN < NN := by omega
        have hkeq : NN + (k - NN) = k := by omega
        have hlo : (mz 1).testBit (k - NN) = true := mz1_hi_imp_lo h2 (by rw [hkeq]; exact hmk)
        have hp := tau0Map_prop h2 hlo
        have hhi : (mz 1).testBit (NN + (k - NN)) = true := by rw [hkeq]; exact hmk
        simp only [hk, decide_true, Bool.true_and, tau0F, h1, ite_false, hp.2.2.2.2.1, hmk, Bool.and_true,
          (hp.2.2.2.2.2 i hi).2 hhi, hkeq]
  · have hlt : mz 1 < 2 ^ k := lt_of_lt_of_le (mz_lt 1) (Nat.pow_le_pow_right (by omega) (by omega))
    simp only [hk, decide_false, Bool.false_and, Nat.testBit_lt_two_pow hlt, Bool.and_false]
lemma tau0_WZ : ∀ x ∈ WZ 1, pull (2 * NN) tau0F (mz 1) x ∈ WZ 1 := by
  rintro x ⟨w, hw, rfl⟩
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hw
  have hi8 : i < 8 := by simpa [rawP] using hi
  have hget : rawP.getD i 0 = w := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact he
  rw [← hget, pull_tau0_rawP i hi8]
  refine ⟨rawP.getD (tau0V i) 0, ?_, rfl⟩
  have hlen : tau0V i < rawP.length := by simpa [rawP] using tau0V_lt hi8
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; exact List.getElem_mem hlen
open Classical in
noncomputable def RZ (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ Z ∧ s ≠ 0 ∧ s ≠ mz Z then s % MM + 1 else 0
lemma RZ_ne_zero {Z s : ℕ} : RZ Z s ≠ 0 ↔ s ∈ WZ Z ∧ s ≠ 0 ∧ s ≠ mz Z := by
  unfold RZ; split_ifs with h <;> simp [h]
lemma RZ_val (Z x : ℕ) (h : RZ Z x ≠ 0) : RZ Z x = x % MM + 1 := by
  have h1 := RZ_ne_zero.1 h
  unfold RZ; rw [ite_eq_left h1]
lemma RZ_set_sub (Z : ℕ) : {x | RZ Z x ≠ 0} ⊆ WZ Z := fun _ hx => (RZ_ne_zero.1 hx).1
lemma two_pow_MM_eq : 1 <<< MM = 2 ^ MM := by rw [Nat.shiftLeft_eq, one_mul]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma FF_eq : FF = 2 ^ MM - 1 := by rw [← two_pow_MM_eq]; decide +kernel
lemma FF_bit {r : ℕ} (hr : r < MM) : FF.testBit r = true := by
  rw [FF_eq, Nat.testBit_two_pow_sub_one]; simpa using hr
lemma FF_ne_zero : FF ≠ 0 := by decide
lemma Un.pullMap {B : ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hm : m < 2 ^ B) (hfm : ∀ k < B, m.testBit k = true → m.testBit (f k) = true)
    {a : ℕ} {S S1 : Finset ℕ} (hu : Un m a S S1) :
    Un m (pull B f m a) (S.image (pull B f m)) (S1.image (pull B f m)) := by
  obtain ⟨U, rfl, rfl⟩ := hu
  refine ⟨U.image (pull B f m), Finset.image_insert _ _ _, ?_⟩
  rw [Finset.image_insert, pull_xor hm hfm a]
lemma LiveI.pullMap {B : ℕ} {f : ℕ → ℕ} {m T : ℕ} {A A' : ℕ → ℕ → Prop}
    (hm : m < 2 ^ B)
    (hfB : ∀ k < B, m.testBit k = true → f k < B)
    (hfm : ∀ k < B, m.testBit k = true → m.testBit (f k) = true)
    (hfinv : ∀ k < B, m.testBit k = true → f (f k) = k)
    (hT : pull B f m T = T)
    (hA : ∀ a b, a &&& m = a → b &&& m = b → a ≠ b → A a b → A' (pull B f m a) (pull B f m b))
    {k t : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x) (hl : LiveI A m T k t S) :
    LiveI A' m T k t (S.image (pull B f m)) := by
  induction hl with
  | stop => simp [hT]; exact .stop
  | @bi k t d a b U hab hal hl ih =>
    have hU : ∀ x ∈ insert (op d a b) U, x &&& m = x := by
      intro x hx; simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rw [and_op, hS a (by simp), hS b (by simp)]
      · exact hS x (by simp [hx])
    have := ih hU
    rw [Finset.image_insert, pull_op] at this
    rw [Finset.image_insert, Finset.image_insert]
    have hne : pull B f m a ≠ pull B f m b := fun e => hab (by
      have := congrArg (pull B f m) e
      rwa [pull_invol hm hfB hfm hfinv (hS a (by simp)), pull_invol hm hfB hfm hfinv (hS b (by simp))] at this)
    exact .bi hne (hA a b (hS a (by simp)) (hS b (by simp)) hab hal) this
  | @biUn k d a b U V hab hal hu hl ih =>
    have hS1 : ∀ x ∈ insert (op d a b) U, x &&& m = x := by
      intro x hx; simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rw [and_op, hS a (by simp), hS b (by simp)]
      · exact hS x (by simp [hx])
    have hV : ∀ x ∈ V, x &&& m = x := by
      intro x hx
      have hx' := hu.sub.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · rw [and_neg (Nat.and_self m), hS1 (op d a b) (by simp)]
      · exact hS1 x (by simp [hx'])
    have hne : pull B f m a ≠ pull B f m b := fun e => hab (by
      have := congrArg (pull B f m) e
      rwa [pull_invol hm hfB hfm hfinv (hS a (by simp)), pull_invol hm hfB hfm hfinv (hS b (by simp))] at this)
    have hu' := hu.pullMap hm hfm
    rw [Finset.image_insert, pull_op] at hu'
    rw [Finset.image_insert, Finset.image_insert]
    exact .biUn hne (hA a b (hS a (by simp)) (hS b (by simp)) hab hal) hu' (ih hV)
lemma chk_setup {Q : List (ℕ × ℕ)} {Z K t : ℕ} {S : Finset ℕ} {k : ℕ}
    (hp : pOk Z Q = true) (hL : K - t ≤ 15) (hk : k ≤ K)
    (hI : ∀ e ∈ Q, HasGrade t e) (hSW : (S : Set ℕ) ⊆ WZ Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ∀ u ≤ t, ¬ Steps (mz Z) (tz Z) j u (C (mz Z) (WZ Z))) :
    ∃ (v : List W) (_ : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z)) (z0 : ℕ),
      StOk (PZ Q) (tz Z) (lz Z) K t z0 v S ∧
      (∀ w ∈ v, w.r = RZ Z w.s) ∧
      (∀ x ∈ S, RZ Z x ≠ 0) ∧
      ∀ H nH ts tsAll, chk Q Z K t H nH ts tsAll = false →
        topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K H nH ts tsAll K t z0 v = false := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hm : MinB Z0 (mz Z) (tz Z) k t S := ⟨hl, fun j hj u hu hs => lower j hj u hu (hs.widen (C_mono hSW))⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx; obtain ⟨w, _, rfl⟩ := hSW hx; rw [Nat.and_assoc, Nat.and_self]
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSR : ∀ x ∈ S, RZ Z x ≠ 0 := fun x hx =>
    RZ_ne_zero.2 ⟨hSW hx, fun e => h0 (e ▸ hx), fun e => h1 (e ▸ hx)⟩
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he; obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) rawP
  set v := (avl (PZ Q) (mz Z) rawP).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) rawP) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw; obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ Z w.s := by
    intro w hw
    have hwS : w.s ∈ S := hrep.mem.2 ⟨w, hw, rfl⟩
    have hrz := hSR w.s hwS
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw)
    rw [RZ_val Z _ hrz]; rfl
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw; obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good hx Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, K - t)).1 ∧ Q.getD j (0, K - t) ∈ Q := by
    intro j hj; rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj; have h3 := hproj _ e2; rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) K t (fun j => K - t - (Q.getD j (0, K - t)).2) S := by
    intro j hj q u hu hq; dsimp only at hq
    obtain ⟨e1, e2⟩ := hPget j hj; rw [e1]; exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm hk
  have hst : StOk (PZ Q) (tz Z) (lz Z) K t (pL (Q.map fun e => 16 + (K - t - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli; right; rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ K) t) = true := Nat.ble_eq_true_of_le (by change v.length ≤ K + 1 - t; omega)
  refine ⟨v, X, pL (Q.map fun e => 16 + (K - t - e.2)) - sumc v, hst, hcod, hSR, fun H nH ts tsAll hchk => ?_⟩
  simp only [chk, frc_eq, st_eq] at hchk
  have h3 := anySub_false (by simp) hchk v hsub hcov
  simp only [startv, hble] at h3
  exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ K H nH ts tsAll K t z r) (fun _ => rfl) hst hm hk h3
lemma topC_card_ge_two {l m g K H nH k t z : ℕ} {ts tsAll : List ℕ} {v : List W} {S : Finset ℕ}
    (hr : Rep v S) (h : topC l m g K H nH ts tsAll k t z v = false) : 2 ≤ S.card := by
  unfold topC at h; rw [bR] at h
  cases h0 : Nat.ble v.length 1 with
  | true => rw [h0] at h; simp at h
  | false =>
    rw [hr.card]; by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
lemma no_liveI_AR_allR {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ}
    (h2 : 2 ≤ S.card) (hSR : ∀ x ∈ S, R x ≠ 0) (hl : LiveI (AR R) m T k t S) : False := by
  cases hl with
  | stop => simp at h2
  | bi _ hal _ =>
    rcases hal with ha | hb
    · exact hSR _ (by simp) ha
    · exact hSR _ (by simp) hb
  | biUn _ hal _ _ =>
    rcases hal with ha | hb
    · exact hSR _ (by simp) ha
    · exact hSR _ (by simp) hb
lemma rejectMinimumT {Q : List (ℕ × ℕ)} {Z K t nH : ℕ} {tsAll : List ℕ} {S : Finset ℕ} {k : ℕ}
    (ht1 : t ≤ 1) (hp : pOk Z Q = true) (hL : K - t ≤ 15) (hk : k ≤ K)
    (hI : ∀ e ∈ Q, HasGrade t e) (hSW : (S : Set ℕ) ⊆ WZ Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ∀ u ≤ t, ¬ Steps (mz Z) (tz Z) j u (C (mz Z) (WZ Z)))
    (hN : Nested tsAll)
    (hCovP : ∀ a ∈ WZ Z, a ≠ 0 → a ≠ mz Z → ∀ b ∈ WZ Z, b ≠ 0 → b ≠ mz Z → a ≠ b → (headN tsAll).testBit ((a + b) % MM) = true)
    (hN0 : t = 1 → nH = FF)
    (hchk : chk Q Z K t FF nH tsAll tsAll = false) : False := by
  obtain ⟨v, X, z0, hst, hcod, hSR, htop⟩ := chk_setup hp hL hk hI hSW hl lower
  have htop' := htop FF nH tsAll tsAll hchk
  have h2 : 2 ≤ S.card := topC_card_ge_two hst.rep htop'
  have hmW : ∀ q < k, ∀ u ≤ t, ¬ Steps (mz Z) (tz Z) q u (C (mz Z) ({x | RZ Z x ≠ 0} ∪ (S : Set ℕ))) := by
    intro q hq u hu hs
    refine lower q hq u hu (hs.widen ?_)
    rintro x ((hx | hx) | hx)
    · exact Or.inl (RZ_set_sub Z hx)
    · exact Or.inl (hSW hx)
    · exact Or.inr hx
  have hmin : MinB Z0 (mz Z) (tz Z) k t S := ⟨hl, fun j hj u hu hs => hmW j hj u hu (hs.widen (C_mono Set.subset_union_right))⟩
  have hAllow : ∀ a b, a ≠ b → AT a b → Allow (RZ Z) (headN tsAll) a b := by
    intro a b hab _
    by_cases ha : RZ Z a = 0; · exact Or.inl ha
    by_cases hb : RZ Z b = 0; · exact Or.inr (Or.inl hb)
    have ha' := RZ_ne_zero.1 ha; have hb' := RZ_ne_zero.1 hb
    exact Or.inr (Or.inr (hCovP a ha'.1 ha'.2.1 ha'.2.2 b hb'.1 hb'.2.1 hb'.2.2 hab))
  rcases Live.toImm ht1 hmin with hI0 | ⟨rfl, k0, a, S1, rfl, hu, hl1⟩
  · rcases frontI hN ht1 (hI0.mono hAllow) hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', habH, hbi, hl1⟩ | ⟨rfl, k0, d, a, b, S1, S2, rfl, ha, hb', habH, hbi, hu, hl2⟩
    · exact no_liveI_AR_allR h2 hSR hlR
    · exact topC_FF_pair X (RZ_val Z) ht1 hN htop' hst hcod hk ha hb' habH hbi.1 (Or.inl ⟨k0, d, S1, rfl, hbi, hl1⟩) hmW
    · exact topC_FF_pair X (RZ_val Z) ht1 hN htop' hst hcod hk ha hb' habH hbi.1 (Or.inr ⟨rfl, k0, d, S1, S2, rfl, hbi, hu, hl2⟩) hmW
  · have hnFF := hN0 rfl
    subst hnFF
    exact topC_not0 X (RZ_val Z) hN FF_ne_zero (FF_bit (Nat.mod_lt a (by decide))) htop' hst hcod (hSR a hu.sub.1) hk hu (hl1.mono hAllow) hmW
lemma rejectMinimumSym {Q : List (ℕ × ℕ)} {Z K t : ℕ} {S : Finset ℕ} {k : ℕ}
    {f : ℕ → ℕ} {tsAll : List ℕ} {PSh : List (ℕ × ℕ)} {NSh : List ℕ}
    (ht1 : t ≤ 1) (hp : pOk Z Q = true) (hL : K - t ≤ 15) (hk : k ≤ K)
    (hI : ∀ e ∈ Q, HasGrade t e) (hSW : (S : Set ℕ) ⊆ WZ Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ∀ u ≤ t, ¬ Steps (mz Z) (tz Z) j u (C (mz Z) (WZ Z)))
    (hfB : ∀ j < 2 * NN, (mz Z).testBit j = true → f j < 2 * NN)
    (hfm : ∀ j < 2 * NN, (mz Z).testBit j = true → (mz Z).testBit (f j) = true)
    (hfinv : ∀ j < 2 * NN, (mz Z).testBit j = true → f (f j) = j)
    (hT : pull (2 * NN) f (mz Z) (tz Z) = tz Z)
    (hWZ : ∀ x ∈ WZ Z, pull (2 * NN) f (mz Z) x ∈ WZ Z)
    (hN : Nested tsAll)
    (hCovPAll : ∀ a ∈ WZ Z, a ≠ 0 → a ≠ mz Z → ∀ b ∈ WZ Z, b ≠ 0 → b ≠ mz Z → a ≠ b → (headN tsAll).testBit ((a + b) % MM) = true)
    (hTsSym : ∀ T ∈ tsAll, ∀ a ∈ WZ Z, a ≠ 0 → a ≠ mz Z → ∀ b ∈ WZ Z, b ≠ 0 → b ≠ mz Z → a ≠ b →
      T.testBit ((a + b) % MM) = T.testBit ((pull (2 * NN) f (mz Z) a + pull (2 * NN) f (mz Z) b) % MM))
    (hPShNe : ∀ p ∈ PSh, p.1 ≠ 0 ∧ p.1 ≠ FF)
    (hCovP : ∀ a ∈ WZ Z, a ≠ 0 → a ≠ mz Z → ∀ b ∈ WZ Z, b ≠ 0 → b ≠ mz Z → a ≠ b →
      (∃ p ∈ PSh, p.1.testBit ((a + b) % MM) = true ∧ (headN (tsAll.drop p.2)).testBit ((a + b) % MM) = true) ∨
      (∃ p ∈ PSh, p.1.testBit ((pull (2 * NN) f (mz Z) a + pull (2 * NN) f (mz Z) b) % MM) = true ∧
        (headN (tsAll.drop p.2)).testBit ((pull (2 * NN) f (mz Z) a + pull (2 * NN) f (mz Z) b) % MM) = true))
    (hPChk : ∀ p ∈ PSh, chk Q Z K t p.1 0 (tsAll.drop p.2) tsAll = false)
    (hNShNe : ∀ nH ∈ NSh, nH ≠ 0)
    (hCovN : t = 1 → ∀ a ∈ WZ Z, a ≠ 0 → a ≠ mz Z →
      (∃ nH ∈ NSh, nH.testBit (a % MM) = true) ∨ (∃ nH ∈ NSh, nH.testBit ((pull (2 * NN) f (mz Z) a) % MM) = true))
    (hNChk : t = 1 → ∀ nH ∈ NSh, chk Q Z K 1 0 nH [] tsAll = false)
    (hPNonempty : PSh ≠ []) : False := by
  let φ := pull (2 * NN) f (mz Z)
  have hmW : ∀ {S' : Finset ℕ}, (S' : Set ℕ) ⊆ WZ Z →
      ∀ q < k, ∀ u ≤ t, ¬ Steps (mz Z) (tz Z) q u (C (mz Z) ({x | RZ Z x ≠ 0} ∪ (S' : Set ℕ))) := by
    intro S' hS' q hq u hu hs
    refine lower q hq u hu (hs.widen ?_)
    rintro x ((hx | hx) | hx)
    · exact Or.inl (RZ_set_sub Z hx)
    · exact Or.inl (hS' hx)
    · exact Or.inr hx
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx; obtain ⟨w, _, rfl⟩ := hSW hx; rw [Nat.and_assoc, Nat.and_self]
  have hphi_invol : ∀ x, x &&& mz Z = x → φ (φ x) = x := fun x hx => pull_invol (mz_lt Z) hfB hfm hfinv hx
  have hphi_zero : φ 0 = 0 := pull_zero (2 * NN) f (mz Z)
  have hphi_mask : φ (mz Z) = mz Z := pull_mask (mz_lt Z) hfm
  have hphi_RZ : ∀ x, x &&& mz Z = x → (RZ Z x = 0 ↔ RZ Z (φ x) = 0) := by
    intro x hx
    have hiff : (x ∈ WZ Z ∧ x ≠ 0 ∧ x ≠ mz Z) ↔ (φ x ∈ WZ Z ∧ φ x ≠ 0 ∧ φ x ≠ mz Z) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨hWZ x h1, fun e => h2 ?_, fun e => h3 ?_⟩
        · have := congrArg φ e; rw [hphi_invol x hx, hphi_zero] at this; exact this
        · have := congrArg φ e; rw [hphi_invol x hx, hphi_mask] at this; exact this
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by rw [← hphi_invol x hx]; exact hWZ (φ x) h1, fun e => h2 (by rw [e, hphi_zero]), fun e => h3 (by rw [e, hphi_mask])⟩
    constructor <;> intro h0 <;> by_contra hne
    · exact RZ_ne_zero.2 (hiff.2 (RZ_ne_zero.1 hne)) h0
    · exact RZ_ne_zero.2 (hiff.1 (RZ_ne_zero.1 hne)) h0
  have hphi_Allow : ∀ {T : ℕ}, T ∈ tsAll → ∀ a b, a &&& mz Z = a → b &&& mz Z = b → a ≠ b →
      Allow (RZ Z) T a b → Allow (RZ Z) T (φ a) (φ b) := by
    intro T hTmem a b ha hb hab hA
    rcases hA with h1 | h1 | h1
    · exact Or.inl ((hphi_RZ a ha).1 h1)
    · exact Or.inr (Or.inl ((hphi_RZ b hb).1 h1))
    · by_cases ha0 : RZ Z a = 0; · exact Or.inl ((hphi_RZ a ha).1 ha0)
      by_cases hb0 : RZ Z b = 0; · exact Or.inr (Or.inl ((hphi_RZ b hb).1 hb0))
      have ha' := RZ_ne_zero.1 ha0; have hb' := RZ_ne_zero.1 hb0
      exact Or.inr (Or.inr (by rw [← hTsSym T hTmem a ha'.1 ha'.2.1 ha'.2.2 b hb'.1 hb'.2.1 hb'.2.2 hab]; exact h1))
  have hhead_mem : ∀ {ts : List ℕ} {r : ℕ}, (headN ts).testBit r = true → headN ts ∈ ts := by
    intro ts r hr; cases ts with | nil => simp [headN] at hr | cons H _ => simp [headN]
  have hdrop_mem : ∀ {j r : ℕ}, (headN (tsAll.drop j)).testBit r = true → headN (tsAll.drop j) ∈ tsAll := by
    intro j r hr; exact List.mem_of_mem_drop (hhead_mem hr)
  have hsc_sym : ∀ a ∈ WZ Z, a ≠ 0 → a ≠ mz Z → ∀ b ∈ WZ Z, b ≠ 0 → b ≠ mz Z → a ≠ b →
      sc tsAll ((a + b) % MM) = sc tsAll ((φ a + φ b) % MM) := by
    intro a ha1 ha2 ha3 b hb1 hb2 hb3 hab
    have hfe : tsAll.filter (fun H => H.testBit ((a + b) % MM)) = tsAll.filter (fun H => H.testBit ((φ a + φ b) % MM)) :=
      List.filter_congr fun T hTmem => hTsSym T hTmem a ha1 ha2 ha3 b hb1 hb2 hb3 hab
    simp only [sc, hfe]
  have hmin : MinB Z0 (mz Z) (tz Z) k t S := ⟨hl, fun j hj u hu hs => hmW hSW j hj u hu (hs.widen (C_mono Set.subset_union_right))⟩
  have hAllowAll : ∀ a b, a ≠ b → AT a b → Allow (RZ Z) (headN tsAll) a b := by
    intro a b hab _
    by_cases ha : RZ Z a = 0; · exact Or.inl ha
    by_cases hb : RZ Z b = 0; · exact Or.inr (Or.inl hb)
    have ha' := RZ_ne_zero.1 ha; have hb' := RZ_ne_zero.1 hb
    exact Or.inr (Or.inr (hCovPAll a ha'.1 ha'.2.1 ha'.2.2 b hb'.1 hb'.2.1 hb'.2.2 hab))
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil PSh hPNonempty
  obtain ⟨v, X, z0, hst, hcod, hSR, htop⟩ := chk_setup hp hL hk hI hSW hl lower
  have h2 : 2 ≤ S.card := topC_card_ge_two hst.rep (htop p0.1 0 (tsAll.drop p0.2) tsAll (hPChk p0 hp0))
  rcases Live.toImm ht1 hmin with hI0 | ⟨rfl, k0, a, S1, rfl, hu, hl1⟩
  · rcases frontI hN ht1 (hI0.mono hAllowAll) (hmW hSW) with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', habH, hbi, hl1⟩ | ⟨rfl, k0, d, a, b, S1, S2, rfl, ha, hb', habH, hbi, hu, hl2⟩
    · exact no_liveI_AR_allR h2 hSR hlR
    · have ha' := RZ_ne_zero.1 ha; have hb'' := RZ_ne_zero.1 hb'
      rcases hCovP a ha'.1 ha'.2.1 ha'.2.2 b hb''.1 hb''.2.1 hb''.2.2 hbi.1 with ⟨p, hpM, hpb, htsb⟩ | ⟨p, hpM, hpb, htsb⟩
      · have hsub := headN_nextTail_sub hN htsb
        have hl1' : LiveI (Allow (RZ Z) (headN (tsAll.drop p.2))) (mz Z) (tz Z) k0 t S1 :=
          hl1.mono fun _ _ _ h1 => h1.imp id (fun h2 => h2.imp id (hsub _))
        exact topC_H_pair X (RZ_val Z) ht1 (nested_drop hN p.2) (hPShNe p hpM).1 (hPShNe p hpM).2 hpb
          (htop p.1 0 (tsAll.drop p.2) tsAll (hPChk p hpM)) hst hcod hk ha hb' hbi.1
          (Or.inl ⟨k0, d, S1, rfl, hbi, hl1'⟩) (hmW hSW)
      · have hbd1 : ∀ x ∈ S1, x &&& mz Z = x := by
          intro x hx; have := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at this
          rcases this with rfl | hx'; rw [and_op, hbd a hbi.sub.1, hbd b hbi.sub.2.1]; exact hbd x hx'
        have hSW' : ((S.image φ : Finset ℕ) : Set ℕ) ⊆ WZ Z := by
          intro x hx; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
          obtain ⟨y, hy, rfl⟩ := hx; exact hWZ y (hSW hy)
        have hscEq := hsc_sym a ha'.1 ha'.2.1 ha'.2.2 b hb''.1 hb''.2.1 hb''.2.2 hbi.1
        have hsub : ∀ r', (headN (nextTail ((a + b) % MM) tsAll)).testBit r' = true → (headN (tsAll.drop p.2)).testBit r' = true := by
          have hlt : p.2 < sc tsAll ((φ a + φ b) % MM) := (headN_drop_iff hN p.2).1 htsb
          rw [nextTail_eq_drop hN habH]; intro r' hr'; exact nested_head_sub hN (by omega) hr'
        have hTmem : headN (tsAll.drop p.2) ∈ tsAll := hdrop_mem htsb
        have hl1w : LiveI (Allow (RZ Z) (headN (tsAll.drop p.2))) (mz Z) (tz Z) k0 t S1 :=
          hl1.mono fun _ _ _ h1 => h1.imp id (fun h2 => h2.imp id (hsub _))
        have hbP := hbi.pullMap (mz_lt Z) hfB hfm hfinv hbd
        have hl1P := hl1w.pullMap (mz_lt Z) hfB hfm hfinv hT (hphi_Allow hTmem) hbd1
        have hlP : Live Z0 (mz Z) (tz Z) (k0 + 1) t (S.image φ) := hbP.live hl1P.toLive0
        have haP : RZ Z (φ a) ≠ 0 := fun e => ha ((hphi_RZ a (hbd a hbi.sub.1)).2 e)
        have hbP' : RZ Z (φ b) ≠ 0 := fun e => hb' ((hphi_RZ b (hbd b hbi.sub.2.1)).2 e)
        obtain ⟨v', X', z0', hst', hcod', _, htop'⟩ := chk_setup hp hL hk hI hSW' hlP lower
        exact topC_H_pair X' (RZ_val Z) ht1 (nested_drop hN p.2) (hPShNe p hpM).1 (hPShNe p hpM).2 hpb
          (htop' p.1 0 (tsAll.drop p.2) tsAll (hPChk p hpM)) hst' hcod' hk haP hbP' hbP.1
          (Or.inl ⟨k0, d, S1.image φ, rfl, hbP, hl1P⟩) (hmW hSW')
    · have ha' := RZ_ne_zero.1 ha; have hb'' := RZ_ne_zero.1 hb'
      rcases hCovP a ha'.1 ha'.2.1 ha'.2.2 b hb''.1 hb''.2.1 hb''.2.2 hbi.1 with ⟨p, hpM, hpb, htsb⟩ | ⟨p, hpM, hpb, htsb⟩
      · have hsub := headN_nextTail_sub hN htsb
        have hl2' : LiveI (Allow (RZ Z) (headN (tsAll.drop p.2))) (mz Z) (tz Z) k0 0 S2 :=
          hl2.mono fun _ _ _ h1 => h1.imp id (fun h2 => h2.imp id (hsub _))
        exact topC_H_pair X (RZ_val Z) le_rfl (nested_drop hN p.2) (hPShNe p hpM).1 (hPShNe p hpM).2 hpb
          (htop p.1 0 (tsAll.drop p.2) tsAll (hPChk p hpM)) hst hcod hk ha hb' hbi.1
          (Or.inr ⟨rfl, k0, d, S1, S2, rfl, hbi, hu, hl2'⟩) (hmW hSW)
      · have hbd1 : ∀ x ∈ S1, x &&& mz Z = x := by
          intro x hx; have := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at this
          rcases this with rfl | hx'; rw [and_op, hbd a hbi.sub.1, hbd b hbi.sub.2.1]; exact hbd x hx'
        have hbd2 : ∀ x ∈ S2, x &&& mz Z = x := by
          intro x hx; have := hu.sub.2 hx; simp only [Finset.mem_insert] at this
          rcases this with rfl | hx'; rw [and_neg (Nat.and_self (mz Z)), hbd1 _ hu.sub.1]; exact hbd1 x hx'
        have hSW' : ((S.image φ : Finset ℕ) : Set ℕ) ⊆ WZ Z := by
          intro x hx; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
          obtain ⟨y, hy, rfl⟩ := hx; exact hWZ y (hSW hy)
        have hscEq := hsc_sym a ha'.1 ha'.2.1 ha'.2.2 b hb''.1 hb''.2.1 hb''.2.2 hbi.1
        have hsub : ∀ r', (headN (nextTail ((a + b) % MM) tsAll)).testBit r' = true → (headN (tsAll.drop p.2)).testBit r' = true := by
          have hlt : p.2 < sc tsAll ((φ a + φ b) % MM) := (headN_drop_iff hN p.2).1 htsb
          rw [nextTail_eq_drop hN habH]; intro r' hr'; exact nested_head_sub hN (by omega) hr'
        have hTmem : headN (tsAll.drop p.2) ∈ tsAll := hdrop_mem htsb
        have hl2w : LiveI (Allow (RZ Z) (headN (tsAll.drop p.2))) (mz Z) (tz Z) k0 0 S2 :=
          hl2.mono fun _ _ _ h1 => h1.imp id (fun h2 => h2.imp id (hsub _))
        have hbP := hbi.pullMap (mz_lt Z) hfB hfm hfinv hbd
        have huP := hu.pullMap (mz_lt Z) hfm
        rw [pull_op] at huP
        have hl2P := hl2w.pullMap (mz_lt Z) hfB hfm hfinv hT (hphi_Allow hTmem) hbd2
        have hlP : Live Z0 (mz Z) (tz Z) (k0 + 2) 1 (S.image φ) := hbP.live (huP.live hl2P.toLive0)
        have haP : RZ Z (φ a) ≠ 0 := fun e => ha ((hphi_RZ a (hbd a hbi.sub.1)).2 e)
        have hbP' : RZ Z (φ b) ≠ 0 := fun e => hb' ((hphi_RZ b (hbd b hbi.sub.2.1)).2 e)
        obtain ⟨v', X', z0', hst', hcod', _, htop'⟩ := chk_setup hp hL hk hI hSW' hlP lower
        exact topC_H_pair X' (RZ_val Z) le_rfl (nested_drop hN p.2) (hPShNe p hpM).1 (hPShNe p hpM).2 hpb
          (htop' p.1 0 (tsAll.drop p.2) tsAll (hPChk p hpM)) hst' hcod' hk haP hbP' hbP.1
          (Or.inr ⟨rfl, k0, d, S1.image φ, S2.image φ, rfl, hbP, huP, hl2P⟩) (hmW hSW')
  · have haR := hSR a hu.sub.1
    have ha' := RZ_ne_zero.1 haR
    rcases hCovN rfl a ha'.1 ha'.2.1 ha'.2.2 with ⟨nH, hnM, hnBit⟩ | ⟨nH, hnM, hnBit⟩
    · exact topC_not0 X (RZ_val Z) hN (hNShNe nH hnM) hnBit (htop 0 nH [] tsAll (hNChk rfl nH hnM))
        hst hcod haR hk hu (hl1.mono hAllowAll) (hmW hSW)
    · have hbd1 : ∀ x ∈ S1, x &&& mz Z = x := by
        intro x hx; have := hu.sub.2 hx; simp only [Finset.mem_insert] at this
        rcases this with rfl | hx'; rw [and_neg (Nat.and_self (mz Z)), hbd a hu.sub.1]; exact hbd x hx'
      have hSW' : ((S.image φ : Finset ℕ) : Set ℕ) ⊆ WZ Z := by
        intro x hx; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
        obtain ⟨y, hy, rfl⟩ := hx; exact hWZ y (hSW hy)
      have huP := hu.pullMap (mz_lt Z) hfm
      have hl1P : LiveI AT (mz Z) (tz Z) k0 0 (S1.image φ) :=
        hl1.pullMap (mz_lt Z) hfB hfm hfinv hT (fun _ _ _ _ _ _ => trivial) hbd1
      have hlP : Live Z0 (mz Z) (tz Z) (k0 + 1) 1 (S.image φ) := huP.live hl1P.toLive0
      have haP : RZ Z (φ a) ≠ 0 := fun e => haR ((hphi_RZ a (hbd a hu.sub.1)).2 e)
      obtain ⟨v', X', z0', hst', hcod', _, htop'⟩ := chk_setup hp hL hk hI hSW' hlP lower
      exact topC_not0 X' (RZ_val Z) hN (hNShNe nH hnM) hnBit (htop' 0 nH [] tsAll (hNChk rfl nH hnM))
        hst' hcod' haP hk huP (hl1P.mono hAllowAll) (hmW hSW')
def coversPairsB (Z H : ℕ) : Bool :=
  (List.range 8).all fun i => (List.range 8).all fun j =>
    let a := rawP.getD i 0 &&& mz Z
    let b := rawP.getD j 0 &&& mz Z
    Nat.beq a 0 || Nat.beq a (mz Z) || Nat.beq b 0 || Nat.beq b (mz Z) || Nat.beq a b || hbr H ((a + b) % MM)
lemma coversPairs_of {Z H : ℕ} (hc : coversPairsB Z H = true) :
    ∀ a ∈ WZ Z, a ≠ 0 → a ≠ mz Z → ∀ b ∈ WZ Z, b ≠ 0 → b ≠ mz Z → a ≠ b → H.testBit ((a + b) % MM) = true := by
  rintro _ ⟨wa, hwa, rfl⟩ ha0 ha1 _ ⟨wb, hwb, rfl⟩ hb0 hb1 hne
  obtain ⟨i, hi, hea⟩ := List.mem_iff_getElem.1 hwa
  obtain ⟨j, hj, heb⟩ := List.mem_iff_getElem.1 hwb
  have hi8 : i < 8 := by simpa [rawP] using hi
  have hj8 : j < 8 := by simpa [rawP] using hj
  have gi : rawP.getD i 0 = wa := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hea
  have gj : rawP.getD j 0 = wb := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact heb
  rw [← gi] at ha0 ha1 hne ⊢
  rw [← gj] at hb0 hb1 hne ⊢
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 hc i (List.mem_range.2 hi8)) j (List.mem_range.2 hj8)
  simp only [Bool.or_eq_true, Nat.beq_eq, hbr_eq] at h1
  rcases h1 with ((((h | h) | h) | h) | h) | h
  · exact absurd h ha0
  · exact absurd h ha1
  · exact absurd h hb0
  · exact absurd h hb1
  · exact absurd h hne
  · exact h
lemma grade0_of_chk {Q : List (ℕ × ℕ)} {Z L : ℕ}
    (hp : pOk Z Q = true) (hL : L - 1 ≤ 15) (hI : ∀ e ∈ Q, HasGrade 0 e)
    (hchk : L = 0 ∨ chk Q Z (L - 1) 0 FF 0 [FF] [FF] = false) : HasGrade 0 (Z, L) := by
  intro q u hu hq st
  have hu0 : u = 0 := by omega
  subst hu0
  rcases hchk with rfl | hchk
  · omega
  · classical
    have hex : ∃ j, Steps (mz Z) (tz Z) j 0 (C (mz Z) (WZ Z)) := ⟨q, st⟩
    set k := Nat.find hex
    have hkL : k ≤ L - 1 := by have := Nat.find_min' hex st; omega
    obtain ⟨k', t', S, hk', ht', _, hS, hl⟩ := (Nat.find_spec hex).liveCount
    have ht0 : t' = 0 := by omega
    subst ht0
    have hkeq : k' = k := le_antisymm hk' (Nat.find_min' hex (hl.steps.widen hS))
    subst hkeq
    have lower : ∀ j < k, ∀ u ≤ 0, ¬ Steps (mz Z) (tz Z) j u (C (mz Z) (WZ Z)) := by
      intro j hj u hu; have : u = 0 := (by omega); subst this; exact Nat.find_min hex hj
    have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ Z) := by
      rintro x (hx | hx); exact hS hx; exact Or.inr hx
    have hm : MinB Z0 (mz Z) (tz Z) k 0 S := ⟨hl, fun j hj u hu h => lower j hj u hu (h.widen hCS)⟩
    have hbd : ∀ x ∈ S, x &&& mz Z = x := by
      intro x hx; rcases hS hx with ⟨w, _, rfl⟩ | c
      · rw [Nat.and_assoc, Nat.and_self]
      · simp at c; rcases c with rfl | rfl <;> simp
    have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
    have hp' := hp
    simp only [pOk, Bool.and_eq_true, Bool.not_eq_true'] at hp'
    have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
    obtain ⟨h0, h1⟩ := hm.proper hT (nb hp'.1.1) (nb hp'.1.2) hbd
    have hSW : (S : Set ℕ) ⊆ WZ Z := by
      intro x hx; rcases hS hx with h | c
      · exact h
      · simp at c; rcases c with rfl | rfl; exact absurd hx h0; exact absurd hx h1
    exact rejectMinimumT (tsAll := [FF]) (Nat.zero_le 1) hp (by simpa using hL) hkL hI hSW hl lower trivial
      (fun a _ _ _ b _ _ _ _ => FF_bit (Nat.mod_lt _ (by decide))) (by omega) hchk
lemma grade1T_of_chk {Q : List (ℕ × ℕ)} {Z G : ℕ} {tsAll : List ℕ}
    (h0 : HasGrade 0 (Z, G))
    (hp : pOk Z Q = true) (hG : G - 1 ≤ 15) (hI : ∀ e ∈ Q, HasGrade 1 e)
    (hN : Nested tsAll)
    (hCovP : ∀ a ∈ WZ Z, a ≠ 0 → a ≠ mz Z → ∀ b ∈ WZ Z, b ≠ 0 → b ≠ mz Z → a ≠ b → (headN tsAll).testBit ((a + b) % MM) = true)
    (hchk : G = 0 ∨ chk Q Z G 1 FF FF tsAll tsAll = false) : HasGrade 1 (Z, G) := by
  intro q u hu hq st
  by_cases hu0 : u = 0
  · subst hu0; exact h0 q 0 le_rfl (by simpa using hq) st
  · have hu1 : u = 1 := by omega
    subst hu1
    rcases hchk with rfl | hchk
    · have := st.signCount; omega
    · classical
      have hex : ∃ j, Steps (mz Z) (tz Z) j 1 (C (mz Z) (WZ Z)) := ⟨q, st⟩
      set k := Nat.find hex
      have hkG : k ≤ G := by have := Nat.find_min' hex st; omega
      obtain ⟨k', t', S, hk', ht', _, hS, hl⟩ := (Nat.find_spec hex).liveCount
      have ht1 : t' = 1 := by
        by_contra hne
        have ht0 : t' = 0 := by omega
        subst ht0
        exact h0 k' 0 le_rfl (by omega) (hl.steps.widen hS)
      subst ht1
      have hkeq : k' = k := le_antisymm hk' (Nat.find_min' hex (hl.steps.widen hS))
      subst hkeq
      have lower : ∀ j < k, ∀ u ≤ 1, ¬ Steps (mz Z) (tz Z) j u (C (mz Z) (WZ Z)) := by
        intro j hj u hu
        by_cases h : u = 0
        · subst h; exact h0 j 0 le_rfl (by omega)
        · have : u = 1 := (by omega); subst this; exact Nat.find_min hex hj
      have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ Z) := by
        rintro x (hx | hx); exact hS hx; exact Or.inr hx
      have hm : MinB Z0 (mz Z) (tz Z) k 1 S := ⟨hl, fun j hj u hu h => lower j hj u hu (h.widen hCS)⟩
      have hbd : ∀ x ∈ S, x &&& mz Z = x := by
        intro x hx; rcases hS hx with ⟨w, _, rfl⟩ | c
        · rw [Nat.and_assoc, Nat.and_self]
        · simp at c; rcases c with rfl | rfl <;> simp
      have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
      have hp' := hp
      simp only [pOk, Bool.and_eq_true, Bool.not_eq_true'] at hp'
      have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
      obtain ⟨h0p, h1p⟩ := hm.proper hT (nb hp'.1.1) (nb hp'.1.2) hbd
      have hSW : (S : Set ℕ) ⊆ WZ Z := by
        intro x hx; rcases hS hx with h | c
        · exact h
        · simp at c; rcases c with rfl | rfl; exact absurd hx h0p; exact absurd hx h1p
      exact rejectMinimumT le_rfl hp hG hkG hI hSW hl lower hN hCovP (fun _ => rfl) hchk
lemma all0_ok {T U : List (ℕ × ℕ)} (hT : ∀ e ∈ T, HasGrade 0 e) (h : U.all (ok0 T) = true) :
    ∀ e ∈ U, HasGrade 0 e := by
  intro e he
  have h1 := List.all_eq_true.1 h e he
  simp only [ok0, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h1
  exact grade0_of_chk h1.1.1 (Nat.le_of_ble_eq_true h1.1.2) (fun x hx => hT x (List.mem_of_mem_filter hx)) h1.2
lemma all1_ok {T U : List (ℕ × ℕ)} (hT : ∀ e ∈ T, HasGrade 1 e) (h0 : ∀ e ∈ U, HasGrade 0 e)
    (h : U.all (ok1 T) = true) : ∀ e ∈ U, HasGrade 1 e := by
  intro e he
  have h1 := List.all_eq_true.1 h e he
  simp only [ok1, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h1
  exact grade1T_of_chk (tsAll := [FF]) (h0 e he) h1.1.1 (Nat.le_of_ble_eq_true h1.1.2) (fun x hx => hT x (List.mem_of_mem_filter hx))
    trivial (fun a _ _ _ b _ _ _ _ => FF_bit (Nat.mod_lt _ (by decide))) h1.2
lemma one1T_ok {T : List (ℕ × ℕ)} {tsAll : List ℕ} {e : ℕ × ℕ} (hT : ∀ x ∈ T, HasGrade 1 x) (h0 : HasGrade 0 e)
    (hN : nestedB tsAll = true) (hCov : coversPairsB e.1 (headN tsAll) = true) (h : ok1T T tsAll e = true) : HasGrade 1 e := by
  simp only [ok1T, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
  exact grade1T_of_chk h0 h.1.1 (Nat.le_of_ble_eq_true h.1.2) (fun x hx => hT x (List.mem_of_mem_filter hx))
    (nestedB_ok hN) (coversPairs_of hCov) h.2
lemma allGrade_withSig {t : ℕ} {L : List (ℕ × ℕ)} (h : ∀ e ∈ L, HasGrade t e) :
    ∀ e ∈ withSig L, HasGrade t e := by
  intro e he
  simp only [withSig, List.mem_append, List.mem_map, List.mem_filter] at he
  rcases he with he | ⟨x, ⟨hx, _⟩, rfl⟩
  · exact h e he
  · exact grade_sig (h x hx)
lemma allGrade_append {t : ℕ} {A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, HasGrade t e) (hb : ∀ e ∈ B, HasGrade t e) :
    ∀ e ∈ A ++ B, HasGrade t e := fun e he => (List.mem_append.1 he).elim (ha e) (hb e)
lemma allGrade_sub {t : ℕ} {A B : List (ℕ × ℕ)} (hA : ∀ e ∈ A, HasGrade t e)
    (hsub : B.all (fun e => A.any (fun a => Nat.beq a.1 e.1 && Nat.ble e.2 a.2)) = true) :
    ∀ e ∈ B, HasGrade t e := by
  intro e he
  have h1 := List.all_eq_true.1 hsub e he
  simp only [List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h1
  obtain ⟨a, ha, e1, e2⟩ := h1
  have hle : e.2 ≤ a.2 := Nat.le_of_ble_eq_true e2
  intro q u hu hq st
  exact hA a ha q u hu (by omega) (e1.symm ▸ st)
def symShardsOk (Z t : ℕ) (permV : ℕ → ℕ) (tsAll : List ℕ) (PSh : List (ℕ × ℕ)) (NSh : List ℕ) : Bool :=
  nestedB tsAll &&
  coversPairsB Z (headN tsAll) &&
  tsAll.all (fun T => (List.range 8).all fun i => (List.range 8).all fun j =>
    let a := rawP.getD i 0 &&& mz Z
    let b := rawP.getD j 0 &&& mz Z
    let a' := rawP.getD (permV i) 0 &&& mz Z
    let b' := rawP.getD (permV j) 0 &&& mz Z
    Nat.beq a 0 || Nat.beq a (mz Z) || Nat.beq b 0 || Nat.beq b (mz Z) || Nat.beq a b ||
      (hbr T ((a + b) % MM) == hbr T ((a' + b') % MM))) &&
  PSh.all (fun p => !Nat.beq p.1 0 && !Nat.beq p.1 FF) &&
  (List.range 8).all (fun i => (List.range 8).all fun j =>
    let a := rawP.getD i 0 &&& mz Z
    let b := rawP.getD j 0 &&& mz Z
    let a' := rawP.getD (permV i) 0 &&& mz Z
    let b' := rawP.getD (permV j) 0 &&& mz Z
    Nat.beq a 0 || Nat.beq a (mz Z) || Nat.beq b 0 || Nat.beq b (mz Z) || Nat.beq a b ||
      PSh.any (fun p => hbr p.1 ((a + b) % MM) && hbr (headN (tsAll.drop p.2)) ((a + b) % MM)) ||
      PSh.any (fun p => hbr p.1 ((a' + b') % MM) && hbr (headN (tsAll.drop p.2)) ((a' + b') % MM))) &&
  NSh.all (fun nH => !Nat.beq nH 0) &&
  (Nat.beq t 0 || (List.range 8).all fun i =>
    let a := rawP.getD i 0 &&& mz Z
    let a' := rawP.getD (permV i) 0 &&& mz Z
    Nat.beq a 0 || Nat.beq a (mz Z) || NSh.any (fun nH => hbr nH (a % MM)) || NSh.any (fun nH => hbr nH (a' % MM)))
lemma symShards_elim {Q : List (ℕ × ℕ)} {Z K t : ℕ} {S : Finset ℕ} {k : ℕ}
    {f permV : ℕ → ℕ} {tsAll : List ℕ} {PSh : List (ℕ × ℕ)} {NSh : List ℕ}
    (ht1 : t ≤ 1) (hp : pOk Z Q = true) (hL : K - t ≤ 15) (hk : k ≤ K)
    (hI : ∀ e ∈ Q, HasGrade t e) (hSW : (S : Set ℕ) ⊆ WZ Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ∀ u ≤ t, ¬ Steps (mz Z) (tz Z) j u (C (mz Z) (WZ Z)))
    (hfB : ∀ j < 2 * NN, (mz Z).testBit j = true → f j < 2 * NN)
    (hfm : ∀ j < 2 * NN, (mz Z).testBit j = true → (mz Z).testBit (f j) = true)
    (hfinv : ∀ j < 2 * NN, (mz Z).testBit j = true → f (f j) = j)
    (hT : pull (2 * NN) f (mz Z) (tz Z) = tz Z)
    (hWZ : ∀ x ∈ WZ Z, pull (2 * NN) f (mz Z) x ∈ WZ Z)
    (hpullP : ∀ i < 8, pull (2 * NN) f (mz Z) (rawP.getD i 0 &&& mz Z) = rawP.getD (permV i) 0 &&& mz Z)
    (hOk : symShardsOk Z t permV tsAll PSh NSh = true)
    (hPChk : ∀ p ∈ PSh, chk Q Z K t p.1 0 (tsAll.drop p.2) tsAll = false)
    (hNChk : t = 1 → ∀ nH ∈ NSh, chk Q Z K 1 0 nH [] tsAll = false)
    (hPNonempty : PSh ≠ []) : False := by
  simp only [symShardsOk, Bool.and_eq_true] at hOk
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hOk
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  refine rejectMinimumSym (f := f) (tsAll := tsAll) (PSh := PSh) (NSh := NSh) ht1 hp hL hk hI hSW hl lower
    hfB hfm hfinv hT hWZ (nestedB_ok h1) (coversPairs_of h2) ?_ ?_ ?_ hPChk ?_ ?_ hNChk hPNonempty
  · rintro T hTmem _ ⟨wa, hwa, rfl⟩ ha0 ha1 _ ⟨wb, hwb, rfl⟩ hb0 hb1 hne
    obtain ⟨i, hi, hea⟩ := List.mem_iff_getElem.1 hwa
    obtain ⟨j, hj, heb⟩ := List.mem_iff_getElem.1 hwb
    have hi8 : i < 8 := by simpa [rawP] using hi
    have hj8 : j < 8 := by simpa [rawP] using hj
    have gi : rawP.getD i 0 = wa := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hea
    have gj : rawP.getD j 0 = wb := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact heb
    rw [← gi] at ha0 ha1 hne ⊢; rw [← gj] at hb0 hb1 hne ⊢
    rw [hpullP i hi8, hpullP j hj8]
    have hq := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h3 T hTmem) i (List.mem_range.2 hi8)) j (List.mem_range.2 hj8)
    simp only [Bool.or_eq_true, Nat.beq_eq, beq_iff_eq, hbr_eq] at hq
    rcases hq with ((((h | h) | h) | h) | h) | h
    · exact absurd h ha0
    · exact absurd h ha1
    · exact absurd h hb0
    · exact absurd h hb1
    · exact absurd h hne
    · exact h
  · intro p hpM
    have hq := List.all_eq_true.1 h4 p hpM
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    exact ⟨nb hq.1, nb hq.2⟩
  · rintro _ ⟨wa, hwa, rfl⟩ ha0 ha1 _ ⟨wb, hwb, rfl⟩ hb0 hb1 hne
    obtain ⟨i, hi, hea⟩ := List.mem_iff_getElem.1 hwa
    obtain ⟨j, hj, heb⟩ := List.mem_iff_getElem.1 hwb
    have hi8 : i < 8 := by simpa [rawP] using hi
    have hj8 : j < 8 := by simpa [rawP] using hj
    have gi : rawP.getD i 0 = wa := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hea
    have gj : rawP.getD j 0 = wb := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact heb
    rw [← gi] at ha0 ha1 hne ⊢; rw [← gj] at hb0 hb1 hne ⊢
    rw [hpullP i hi8, hpullP j hj8]
    have hq := List.all_eq_true.1 (List.all_eq_true.1 h5 i (List.mem_range.2 hi8)) j (List.mem_range.2 hj8)
    simp only [Bool.or_eq_true, Nat.beq_eq, List.any_eq_true, Bool.and_eq_true, hbr_eq] at hq
    rcases hq with (((((h | h) | h) | h) | h) | hL) | hR
    · exact absurd h ha0
    · exact absurd h ha1
    · exact absurd h hb0
    · exact absurd h hb1
    · exact absurd h hne
    · exact Or.inl hL
    · exact Or.inr hR
  · intro nH hnM
    have hq := List.all_eq_true.1 h6 nH hnM
    simp only [Bool.not_eq_true'] at hq
    exact nb hq
  · rintro rfl _ ⟨wa, hwa, rfl⟩ ha0 ha1
    obtain ⟨i, hi, hea⟩ := List.mem_iff_getElem.1 hwa
    have hi8 : i < 8 := by simpa [rawP] using hi
    have gi : rawP.getD i 0 = wa := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hea
    rw [← gi] at ha0 ha1 ⊢; rw [hpullP i hi8]
    simp only [Bool.or_eq_true] at h7
    have h7' : (List.range 8).all (fun i =>
      let a := rawP.getD i 0 &&& mz Z
      let a' := rawP.getD (permV i) 0 &&& mz Z
      Nat.beq a 0 || Nat.beq a (mz Z) || NSh.any (fun nH => hbr nH (a % MM)) || NSh.any (fun nH => hbr nH (a' % MM))) = true :=
      h7.resolve_left (by decide)
    have hq := List.all_eq_true.1 h7' i (List.mem_range.2 hi8)
    simp only [Bool.or_eq_true, Nat.beq_eq, List.any_eq_true, hbr_eq] at hq
    rcases hq with (((h | h) | hL) | hR)
    · exact absurd h ha0
    · exact absurd h ha1
    · exact Or.inl hL
    · exact Or.inr hR
lemma grade0_of_symShards {Q : List (ℕ × ℕ)} {Z L : ℕ}
    {f permV : ℕ → ℕ} {tsAll : List ℕ} {PSh : List (ℕ × ℕ)}
    (hp : pOk Z Q = true) (hL : L - 1 ≤ 15) (hI : ∀ e ∈ Q, HasGrade 0 e)
    (hfB : ∀ j < 2 * NN, (mz Z).testBit j = true → f j < 2 * NN)
    (hfm : ∀ j < 2 * NN, (mz Z).testBit j = true → (mz Z).testBit (f j) = true)
    (hfinv : ∀ j < 2 * NN, (mz Z).testBit j = true → f (f j) = j)
    (hT : pull (2 * NN) f (mz Z) (tz Z) = tz Z)
    (hWZ : ∀ x ∈ WZ Z, pull (2 * NN) f (mz Z) x ∈ WZ Z)
    (hpullP : ∀ i < 8, pull (2 * NN) f (mz Z) (rawP.getD i 0 &&& mz Z) = rawP.getD (permV i) 0 &&& mz Z)
    (hOk : symShardsOk Z 0 permV tsAll PSh [] = true)
    (hPChk : ∀ p ∈ PSh, chk Q Z (L - 1) 0 p.1 0 (tsAll.drop p.2) tsAll = false)
    (hPNonempty : PSh ≠ []) (hLpos : 0 < L) : HasGrade 0 (Z, L) := by
  intro q u hu hq st
  have hu0 : u = 0 := by omega
  subst hu0
  classical
  have hex : ∃ j, Steps (mz Z) (tz Z) j 0 (C (mz Z) (WZ Z)) := ⟨q, st⟩
  set k := Nat.find hex
  have hkL : k ≤ L - 1 := by have := Nat.find_min' hex st; omega
  obtain ⟨k', t', S, hk', ht', _, hS, hl⟩ := (Nat.find_spec hex).liveCount
  have ht0 : t' = 0 := by omega
  subst ht0
  have hkeq : k' = k := le_antisymm hk' (Nat.find_min' hex (hl.steps.widen hS))
  subst hkeq
  have lower : ∀ j < k, ∀ u ≤ 0, ¬ Steps (mz Z) (tz Z) j u (C (mz Z) (WZ Z)) := by
    intro j hj u hu; have : u = 0 := (by omega); subst this; exact Nat.find_min hex hj
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ Z) := by
    rintro x (hx | hx); exact hS hx; exact Or.inr hx
  have hm : MinB Z0 (mz Z) (tz Z) k 0 S := ⟨hl, fun j hj u hu h => lower j hj u hu (h.widen hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx; rcases hS hx with ⟨w, _, rfl⟩ | c
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at c; rcases c with rfl | rfl <;> simp
  have hTsub : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hp' := hp
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true'] at hp'
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  obtain ⟨h0, h1⟩ := hm.proper hTsub (nb hp'.1.1) (nb hp'.1.2) hbd
  have hSW : (S : Set ℕ) ⊆ WZ Z := by
    intro x hx; rcases hS hx with h | c
    · exact h
    · simp at c; rcases c with rfl | rfl; exact absurd hx h0; exact absurd hx h1
  exact symShards_elim (Nat.zero_le 1) hp (by simpa using hL) hkL hI hSW hl lower
    hfB hfm hfinv hT hWZ hpullP hOk hPChk (by omega) hPNonempty
lemma grade1_of_symShards {Q : List (ℕ × ℕ)} {Z G : ℕ}
    {f permV : ℕ → ℕ} {tsAll : List ℕ} {PSh : List (ℕ × ℕ)} {NSh : List ℕ}
    (h0 : HasGrade 0 (Z, G))
    (hp : pOk Z Q = true) (hG : G - 1 ≤ 15) (hI : ∀ e ∈ Q, HasGrade 1 e)
    (hfB : ∀ j < 2 * NN, (mz Z).testBit j = true → f j < 2 * NN)
    (hfm : ∀ j < 2 * NN, (mz Z).testBit j = true → (mz Z).testBit (f j) = true)
    (hfinv : ∀ j < 2 * NN, (mz Z).testBit j = true → f (f j) = j)
    (hT : pull (2 * NN) f (mz Z) (tz Z) = tz Z)
    (hWZ : ∀ x ∈ WZ Z, pull (2 * NN) f (mz Z) x ∈ WZ Z)
    (hpullP : ∀ i < 8, pull (2 * NN) f (mz Z) (rawP.getD i 0 &&& mz Z) = rawP.getD (permV i) 0 &&& mz Z)
    (hOk : symShardsOk Z 1 permV tsAll PSh NSh = true)
    (hPChk : ∀ p ∈ PSh, chk Q Z G 1 p.1 0 (tsAll.drop p.2) tsAll = false)
    (hNChk : ∀ nH ∈ NSh, chk Q Z G 1 0 nH [] tsAll = false)
    (hPNonempty : PSh ≠ []) (_hGpos : 0 < G) : HasGrade 1 (Z, G) := by
  intro q u hu hq st
  by_cases hu0 : u = 0
  · subst hu0; exact h0 q 0 le_rfl (by simpa using hq) st
  · have hu1 : u = 1 := by omega
    subst hu1
    classical
    have hex : ∃ j, Steps (mz Z) (tz Z) j 1 (C (mz Z) (WZ Z)) := ⟨q, st⟩
    set k := Nat.find hex
    have hkG : k ≤ G := by have := Nat.find_min' hex st; omega
    obtain ⟨k', t', S, hk', ht', _, hS, hl⟩ := (Nat.find_spec hex).liveCount
    have ht1 : t' = 1 := by
      by_contra hne
      have ht0 : t' = 0 := by omega
      subst ht0
      exact h0 k' 0 le_rfl (by omega) (hl.steps.widen hS)
    subst ht1
    have hkeq : k' = k := le_antisymm hk' (Nat.find_min' hex (hl.steps.widen hS))
    subst hkeq
    have lower : ∀ j < k, ∀ u ≤ 1, ¬ Steps (mz Z) (tz Z) j u (C (mz Z) (WZ Z)) := by
      intro j hj u hu
      by_cases h : u = 0
      · subst h; exact h0 j 0 le_rfl (by omega)
      · have : u = 1 := (by omega); subst this; exact Nat.find_min hex hj
    have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ Z) := by
      rintro x (hx | hx); exact hS hx; exact Or.inr hx
    have hm : MinB Z0 (mz Z) (tz Z) k 1 S := ⟨hl, fun j hj u hu h => lower j hj u hu (h.widen hCS)⟩
    have hbd : ∀ x ∈ S, x &&& mz Z = x := by
      intro x hx; rcases hS hx with ⟨w, _, rfl⟩ | c
      · rw [Nat.and_assoc, Nat.and_self]
      · simp at c; rcases c with rfl | rfl <;> simp
    have hTsub : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
    have hp' := hp
    simp only [pOk, Bool.and_eq_true, Bool.not_eq_true'] at hp'
    have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
    obtain ⟨h0p, h1p⟩ := hm.proper hTsub (nb hp'.1.1) (nb hp'.1.2) hbd
    have hSW : (S : Set ℕ) ⊆ WZ Z := by
      intro x hx; rcases hS hx with h | c
      · exact h
      · simp at c; rcases c with rfl | rfl; exact absurd hx h0p; exact absurd hx h1p
    exact symShards_elim le_rfl hp hG hkG hI hSW hl lower
      hfB hfm hfinv hT hWZ hpullP hOk hPChk (fun _ => hNChk) hPNonempty
def Qz16_0 : List (Nat × Nat) := [(18, 10), (20, 9), (17, 9), (80, 8), (144, 8), (148, 7), (48, 7), (24, 7), (21, 7), (81, 7), (25, 6), (208, 6), (52, 6), (26, 6), (50, 6), (28, 6), (176, 6), (88, 6), (145, 6), (84, 6), (82, 6), (49, 6), (53, 5), (212, 5), (83, 5), (85, 5), (149, 5), (152, 5), (54, 5), (27, 5), (89, 5), (180, 5), (90, 5), (178, 5), (92, 5), (177, 5), (209, 5), (29, 5), (213, 4), (91, 4), (182, 4), (154, 4), (114, 4), (93, 4), (181, 4), (156, 4), (113, 4)]
def Qz16_1 : List (Nat × Nat) := [(18, 10), (20, 9), (17, 9), (80, 8), (144, 8), (148, 7), (48, 7), (24, 7), (21, 7), (81, 7), (25, 6), (208, 6), (52, 6), (26, 6), (50, 6), (28, 6), (176, 6), (88, 6), (145, 6), (84, 6), (82, 6), (49, 6), (83, 5), (212, 5), (53, 5), (150, 5), (85, 5), (149, 5), (112, 5), (152, 5), (54, 5), (27, 5), (89, 5), (180, 5), (90, 5), (178, 5), (92, 5), (177, 5), (209, 5), (29, 5), (213, 4), (91, 4), (182, 4), (154, 4), (114, 4), (93, 4), (181, 4), (156, 4), (113, 4), (30, 4)]
def Qz1_0 : List (Nat × Nat) := [(65, 10), (5, 10), (3, 10), (17, 9), (33, 9), (9, 9), (129, 9), (161, 8), (73, 7), (67, 7), (7, 7), (11, 7), (4097, 7), (2049, 7), (193, 7), (133, 7), (35, 7), (97, 7), (21, 7), (81, 7), (137, 6), (145, 6), (41, 6), (25, 6), (19, 6), (131, 6), (37, 6), (13, 6), (4225, 6), (49, 6), (2081, 6), (4101, 6), (2051, 6), (4161, 6), (2113, 6), (89, 5), (177, 5), (149, 5), (27, 5), (139, 5), (105, 5), (169, 5), (83, 5), (163, 5), (29, 5), (165, 5), (77, 5), (75, 5), (4229, 5), (53, 5), (4165, 5), (2115, 5), (4289, 5), (43, 5), (2083, 5), (209, 5), (2145, 5), (2147, 4), (51, 4), (91, 4), (93, 4), (181, 4), (4293, 4), (195, 4), (213, 4), (107, 4), (15, 4), (71, 4), (135, 4), (171, 4), (39, 4), (101, 4), (23, 4)]
def Qz1_1 : List (Nat × Nat) := [(65, 10), (5, 10), (3, 10), (17, 9), (33, 9), (9, 9), (129, 9), (161, 8), (73, 7), (67, 7), (7, 7), (11, 7), (4097, 7), (2049, 7), (69, 7), (193, 7), (133, 7), (35, 7), (97, 7), (21, 7), (81, 7), (145, 6), (41, 6), (137, 6), (25, 6), (19, 6), (131, 6), (37, 6), (13, 6), (4225, 6), (49, 6), (2081, 6), (4101, 6), (2051, 6), (4161, 6), (2113, 6), (85, 5), (177, 5), (149, 5), (2145, 5), (27, 5), (139, 5), (105, 5), (169, 5), (83, 5), (163, 5), (29, 5), (165, 5), (77, 5), (75, 5), (4229, 5), (53, 5), (4165, 5), (2115, 5), (4289, 5), (43, 5), (2083, 5), (209, 5), (89, 5), (2147, 4), (51, 4), (91, 4), (93, 4), (181, 4), (4293, 4), (201, 4), (195, 4), (213, 4), (107, 4), (15, 4), (71, 4), (135, 4), (171, 4), (39, 4), (113, 4), (141, 4), (101, 4), (23, 4)]
def Qroot : List (Nat × Nat) := [(1, 13), (4, 13), (16, 12), (128, 12), (64, 12), (2, 12), (32, 11), (8, 11), (18, 10), (66, 10), (130, 10), (72, 10), (160, 10), (12, 9), (34, 9), (33, 9), (136, 9), (96, 9), (192, 9), (10, 9), (36, 9), (9, 9), (144, 8), (80, 8), (2048, 8), (8192, 8), (4096, 8), (98, 7), (8320, 7), (14, 7), (40, 7), (35, 7), (4160, 7), (8200, 7), (2080, 7), (162, 7), (48, 7), (24, 7), (4224, 7), (74, 7), (2049, 7), (4097, 7), (4100, 7), (194, 7), (97, 7), (140, 7), (2050, 7), (8194, 7), (2112, 7), (138, 7), (28, 6), (8328, 6), (4228, 6), (2114, 6), (8322, 6), (2113, 6), (42, 6), (4164, 6), (4225, 6), (8202, 6), (2082, 6), (49, 6), (168, 6), (50, 6), (26, 6), (25, 6), (208, 6), (82, 6), (146, 6), (4288, 6), (88, 6), (176, 6), (2144, 6), (104, 6), (106, 5), (108, 5), (8330, 5), (2146, 5), (2145, 5), (178, 5), (90, 5), (112, 5), (2115, 5), (4289, 5), (4292, 5), (2083, 5), (54, 5), (27, 5), (200, 5), (170, 5), (224, 5), (202, 4), (114, 4), (107, 4), (91, 4), (226, 4)]
def L0_6 : List (Nat × Nat) := []
def G1_6 : List (Nat × Nat) := []
def b0_5 : List (Nat × Nat) := [(91, 4), (93, 4), (107, 4), (110, 4), (213, 4), (2147, 4), (4293, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb0_5 : b0_5.all (ok0 L0_6) = true := by decide +kernel
def L0_5 : List (Nat × Nat) := withSig b0_5 ++ L0_6
def b1_5 : List (Nat × Nat) := [(91, 4), (93, 4), (107, 4), (110, 4), (213, 4), (2147, 4), (4293, 4)]
def b1_5_plain : List (Nat × Nat) := [(91, 4), (93, 4), (107, 4), (110, 4), (213, 4), (2147, 4), (4293, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb1_5_plain : b1_5_plain.all (ok1 G1_6) = true := by decide +kernel
def G1_5 : List (Nat × Nat) := withSig b1_5 ++ G1_6
def b0_4 : List (Nat × Nat) := [(15, 4), (23, 4), (27, 5), (29, 5), (30, 4), (43, 5), (71, 4), (75, 5), (77, 5), (78, 5), (83, 5), (85, 5), (89, 5), (90, 5), (92, 5), (99, 4), (101, 4), (102, 5), (105, 5), (106, 5), (108, 5), (113, 4), (114, 4), (195, 4), (201, 4), (202, 4), (209, 5), (210, 4), (2083, 5), (2115, 5), (2145, 5), (2146, 5), (4165, 5), (4289, 5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb0_4 : b0_4.all (ok0 L0_5) = true := by decide +kernel
def L0_4 : List (Nat × Nat) := withSig b0_4 ++ L0_5
def b1_4 : List (Nat × Nat) := [(15, 4), (23, 4), (27, 5), (29, 5), (30, 4), (43, 5), (71, 4), (75, 5), (77, 5), (78, 5), (83, 5), (85, 5), (89, 5), (90, 5), (92, 5), (99, 4), (101, 4), (102, 5), (105, 5), (106, 5), (108, 5), (113, 4), (114, 4), (195, 4), (201, 4), (202, 4), (209, 5), (210, 4), (2083, 5), (2115, 5), (2145, 5), (2146, 5), (4165, 5), (4289, 5)]
def b1_4_plain : List (Nat × Nat) := [(15, 4), (23, 4), (27, 5), (29, 5), (30, 4), (43, 5), (71, 4), (75, 5), (77, 5), (78, 5), (83, 5), (85, 5), (89, 5), (90, 5), (92, 5), (99, 4), (101, 4), (102, 5), (105, 5), (106, 5), (108, 5), (113, 4), (114, 4), (195, 4), (201, 4), (202, 4), (209, 5), (210, 4), (2083, 5), (2115, 5), (2145, 5), (2146, 5), (4165, 5), (4289, 5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb1_4_plain : b1_4_plain.all (ok1 G1_5) = true := by decide +kernel
def G1_4 : List (Nat × Nat) := withSig b1_4 ++ G1_5
def b0_3 : List (Nat × Nat) := [(7, 7), (11, 7), (13, 6), (14, 7), (19, 6), (21, 7), (25, 6), (26, 6), (28, 6), (41, 6), (42, 6), (67, 7), (69, 7), (70, 6), (73, 7), (74, 7), (76, 8), (81, 7), (82, 6), (84, 6), (88, 6), (97, 7), (98, 7), (100, 6), (104, 6), (112, 5), (193, 7), (194, 7), (200, 5), (208, 6), (2051, 6), (2081, 6), (2082, 6), (2113, 6), (2114, 6), (2144, 6), (4101, 6), (4161, 6), (4164, 6), (4288, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb0_3 : b0_3.all (ok0 L0_4) = true := by decide +kernel
def L0_3 : List (Nat × Nat) := withSig b0_3 ++ L0_4
def b1_3 : List (Nat × Nat) := [(7, 7), (11, 7), (13, 6), (14, 7), (19, 6), (21, 7), (25, 6), (26, 6), (28, 6), (41, 6), (42, 6), (67, 7), (69, 7), (70, 6), (73, 7), (74, 7), (76, 8), (81, 7), (82, 6), (84, 6), (88, 6), (97, 7), (98, 7), (100, 6), (104, 6), (112, 5), (193, 7), (194, 7), (200, 5), (208, 6), (2051, 6), (2081, 6), (2082, 6), (2113, 6), (2114, 6), (2144, 6), (4101, 6), (4161, 6), (4164, 6), (4288, 6)]
def b1_3_plain : List (Nat × Nat) := [(7, 7), (11, 7), (13, 6), (14, 7), (19, 6), (21, 7), (25, 6), (26, 6), (28, 6), (41, 6), (42, 6), (67, 7), (69, 7), (70, 6), (73, 7), (74, 7), (76, 8), (81, 7), (82, 6), (84, 6), (88, 6), (97, 7), (98, 7), (100, 6), (104, 6), (112, 5), (193, 7), (194, 7), (200, 5), (208, 6), (2051, 6), (2081, 6), (2082, 6), (2113, 6), (2114, 6), (2144, 6), (4101, 6), (4161, 6), (4164, 6), (4288, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb1_3_plain : b1_3_plain.all (ok1 G1_4) = true := by decide +kernel
def G1_3 : List (Nat × Nat) := withSig b1_3 ++ G1_4
def b0_2 : List (Nat × Nat) := [(3, 10), (5, 10), (9, 9), (10, 9), (12, 9), (17, 9), (18, 10), (24, 7), (40, 7), (65, 10), (66, 10), (68, 9), (72, 10), (80, 8), (96, 9), (192, 9), (2049, 7), (2050, 7), (2080, 7), (2112, 7), (4097, 7), (4160, 7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb0_2 : b0_2.all (ok0 L0_3) = true := by decide +kernel
def L0_2 : List (Nat × Nat) := withSig b0_2 ++ L0_3
def b1_2 : List (Nat × Nat) := [(3, 10), (5, 10), (9, 9), (10, 9), (12, 9), (17, 9), (18, 10), (24, 7), (40, 7), (65, 10), (66, 10), (68, 9), (72, 10), (80, 8), (96, 9), (192, 9), (2049, 7), (2050, 7), (2080, 7), (2112, 7), (4097, 7), (4160, 7)]
def b1_2_plain : List (Nat × Nat) := [(9, 9), (10, 9), (12, 9), (17, 9), (24, 7), (40, 7), (66, 10), (68, 9), (80, 8), (96, 9), (192, 9), (2049, 7), (2050, 7), (2080, 7), (2112, 7), (4097, 7), (4160, 7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb1_2_plain : b1_2_plain.all (ok1 G1_3) = true := by decide +kernel
def ts_b1_3 : List Nat := [0x20010810021020c1080080042040, 0x20010810021020c1000080042040, 0x2001081002102081000080042040, 0x2001081002102081000080042000, 0x2001001002102081000080042000, 0x2001001002100081000080042000, 0x2001000002100081000080042000, 0x2001000002100081000000042000, 0x2001000002100080000000042000, 0x2001000002000080000000042000, 0x1000002000080000000042000, 0x1000002000080000000040000, 0x1000002000080000000000000, 0x1000000000080000000000000, 0x1000000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb1_z3 : ok1T G1_3 ts_b1_3 (3, 10) = true := by decide +kernel
def ts_b1_5 : List Nat := [0x18918008188000010310000100000000000000000000, 0x10918008188000010310000100000000000000000000, 0x10908008188000010310000100000000000000000000, 0x10808008188000010310000100000000000000000000, 0x10008008188000010310000100000000000000000000, 0x10008008180000010310000100000000000000000000, 0x10000008180000010310000100000000000000000000, 0x10000008080000010310000100000000000000000000, 0x10000008080000010300000100000000000000000000, 0x10000008000000010300000100000000000000000000, 0x10000000000000010300000100000000000000000000, 0x10300000100000000000000000000, 0x300000100000000000000000000, 0x300000000000000000000000000, 0x100000000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb1_z5 : ok1T G1_3 ts_b1_5 (5, 10) = true := by decide +kernel
def ts_b1_18 : List Nat := [0x10020000000201002010000180c002000000180001800, 0x10020000000201002010000180c002000000080001800, 0x10020000000201002010000180c002000000080000800, 0x10020000000001002010000180c002000000080000800, 0x10020000000001002000000180c002000000080000800, 0x20000000001002000000180c002000000080000800, 0x20000000000002000000180c002000000080000800, 0x20000000000002000000100c002000000080000800, 0x20000000000002000000100c002000000080000000, 0x200000000000020000001008002000000080000000, 0x200000000000020000001000002000000080000000, 0x200000000000020000001000002000000000000000, 0x200000000000020000000000002000000000000000, 0x200000000000020000000000000000000000000000, 0x200000000000000000000000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb1_z18 : ok1T G1_3 ts_b1_18 (18, 10) = true := by decide +kernel
def ts_b1_65 : List Nat := [0x800041000104000610000882002100000400001000, 0x800041000104000610000882002000000400001000, 0x800040000104000610000882002000000400001000, 0x800040000104000610000802002000000400001000, 0x40000104000610000802002000000400001000, 0x40000104000610000800002000000400001000, 0x104000610000800002000000400001000, 0x100000610000800002000000400001000, 0x100000210000800002000000400001000, 0x210000800002000000400001000, 0x10000800002000000400001000, 0x800002000000400001000, 0x800000000000400001000, 0x800000000000400000000, 0x800000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb1_z65 : ok1T G1_3 ts_b1_65 (65, 10) = true := by decide +kernel
def ts_b1_72 : List Nat := [0x802100000201000402000404080800001800100000200, 0x800100000201000402000404080800001800100000200, 0x800100000201000402000404080800000800100000200, 0x800100000201000402000404080000000800100000200, 0x800100000201000002000404080000000800100000200, 0x800100000201000002000404000000000800100000200, 0x800100000201000002000004000000000800100000200, 0x800100000201000002000004000000000800100000000, 0x800100000001000002000004000000000800100000000, 0x800100000001000002000004000000000800000000000, 0x800000000001000002000004000000000800000000000, 0x800000000001000002000000000000000800000000000, 0x800000000001000000000000000000000800000000000, 0x800000000001000000000000000000000000000000000, 0x1000000000000000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb1_z72 : ok1T G1_3 ts_b1_72 (72, 10) = true := by decide +kernel
def G1_2 : List (Nat × Nat) := withSig b1_2 ++ G1_3
def b0_1 : List (Nat × Nat) := [(2, 12), (8, 11), (64, 12), (2048, 8), (4096, 8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb0_1 : b0_1.all (ok0 L0_2) = true := by decide +kernel
def L0_1 : List (Nat × Nat) := withSig b0_1 ++ L0_2
def b1_1 : List (Nat × Nat) := [(2, 12), (8, 11), (64, 12), (2048, 8), (4096, 8)]
def b1_1_plain : List (Nat × Nat) := [(2, 12), (8, 11), (2048, 8), (4096, 8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb1_1_plain : b1_1_plain.all (ok1 G1_2) = true := by decide +kernel
def ts_b1_64 : List Nat := [0x124002000049000408009200001000000009600025800, 0x124002000049000008009200001000000009600025800, 0x124002000049000008009200000000000009600025800, 0x124002000049000008001200000000000009600025800, 0x124002000049000008000200000000000009600025800, 0x124002000049000008000000000000000009600025800, 0x124002000049000008000000000000000009200025800, 0x124002000049000008000000000000000009200024800, 0x124002000049000008000000000000000001200024800, 0x124002000049000008000000000000000000200024800, 0x124002000049000008000000000000000000000024800, 0x124000000049000008000000000000000000000024800, 0x24000000049000008000000000000000000000024800, 0x4000000049000008000000000000000000000024800, 0x49000008000000000000000000000024800, 0x49000008000000000000000000000004800, 0x49000008000000000000000000000000800, 0x49000008000000000000000000000000000, 0x41000008000000000000000000000000000, 0x40000008000000000000000000000000000, 0x8000000000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem kb1_z64 : ok1T G1_2 ts_b1_64 (64, 12) = true := by decide +kernel
def G1_1 : List (Nat × Nat) := withSig b1_1 ++ G1_2
def tsAll_z16_l0 : List Nat := [0x4011008080000221010004400200088884044000000084, 0x4011008080000221010000400200088884044000000004, 0x4010008080000221010000400200088804044000000004, 0x8080000221010000400200088804044000000004, 0x8080000201010000400200088804044000000000, 0x8080000201010000000200080804044000000000, 0x8080000200010000000000080804044000000000, 0x8080000200000000000000080004044000000000, 0x8000000200000000000000080000044000000000, 0x8000000200000000000000000000040000000000, 0x8000000000000000000000000000040000000000, 0x8000000000000000000000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_l0_p0 : chk Qz16_0 16 11 0 0x80 0 (tsAll_z16_l0.drop 0) tsAll_z16_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_l0_p1 : chk Qz16_0 16 11 0 0x11000000000020000000000200008000000000000000 0 (tsAll_z16_l0.drop 1) tsAll_z16_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_l0_p2 : chk Qz16_0 16 11 0 0x10000000000000004000000000000 0 (tsAll_z16_l0.drop 6) tsAll_z16_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_l0_p3 : chk Qz16_0 16 11 0 0x4000000000 0 (tsAll_z16_l0.drop 8) tsAll_z16_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_l0_p4 : chk Qz16_0 16 11 0 0x8000000200000000000000000000040000000000 0 (tsAll_z16_l0.drop 9) tsAll_z16_l0 = false := by decide +kernel
def tsAll_z16_g1 : List Nat := [0x4011008080000221010004400200088884044000000084, 0x4011008080000221010004400200008884040000000084, 0x4010008080000221010004400200008804040000000084, 0x4010008080000221000004400200008004040000000084, 0x8080000221000004400200008004040000000084, 0x8080000221000000400200008004040000000004, 0x8080000220000000400000008004040000000004, 0x8080000200000000400000008004040000000000, 0x8080000200000000000000000004040000000000, 0x8000000200000000000000000000040000000000, 0x8000000000000000000000000000040000000000, 0x8000000000000000000000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_g1_p0 : chk Qz16_1 16 12 1 0x4000000000 0 (tsAll_z16_g1.drop 0) tsAll_z16_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_g1_p1 : chk Qz16_1 16 12 1 0x1000000000000000000000000000000000000000000 0 (tsAll_z16_g1.drop 1) tsAll_z16_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_g1_p2 : chk Qz16_1 16 12 1 0x10000000000000000000000000000 0 (tsAll_z16_g1.drop 2) tsAll_z16_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_g1_p3 : chk Qz16_1 16 12 1 0x10000000000000000000000000000000000000000000 0 (tsAll_z16_g1.drop 3) tsAll_z16_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_g1_p4 : chk Qz16_1 16 12 1 0x80 0 (tsAll_z16_g1.drop 4) tsAll_z16_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_g1_p5 : chk Qz16_1 16 12 1 0x20000000000200008004000000000000 0 (tsAll_z16_g1.drop 5) tsAll_z16_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_g1_p6 : chk Qz16_1 16 12 1 0x200000000000000000000000000000000 0 (tsAll_z16_g1.drop 9) tsAll_z16_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_g1_p7 : chk Qz16_1 16 12 1 0x40000000000 0 (tsAll_z16_g1.drop 10) tsAll_z16_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_g1_p8 : chk Qz16_1 16 12 1 0x8000000000000000000000000000000000000000 0 (tsAll_z16_g1.drop 11) tsAll_z16_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_g1_n0 : chk Qz16_1 16 12 1 0 0x2000000000000000000000000000000000000000000 [] tsAll_z16_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_g1_n1 : chk Qz16_1 16 12 1 0 0x4000000000000000000000000000000000000000000000 [] tsAll_z16_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_g1_n2 : chk Qz16_1 16 12 1 0 0x40000000000000000000000000000000 [] tsAll_z16_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z16_g1_n3 : chk Qz16_1 16 12 1 0 0x10000000000000000 [] tsAll_z16_g1 = false := by decide +kernel
def tsAll_z1_l0 : List Nat := [0x6000086610008000100000110c00000008000008860110, 0x6000086410008000100000110800000008000008860110, 0x6000082410008000100000110800000000000008860110, 0x2000082410008000100000110800000000000000860110, 0x2000082410008000100000110000000000000000060110, 0x2000002410008000000000110000000000000000060110, 0x410008000000000110000000000000000060110, 0x410008000000000010000000000000000060100, 0x10000000000000010000000000000000060100, 0x10000000000000000040100, 0x10000000000000000040000, 0x10000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_l0_p0 : chk Qz1_0 1 12 0 0x400000000000000000000 0 (tsAll_z1_l0.drop 0) tsAll_z1_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_l0_p1 : chk Qz1_0 1 12 0 0x4000000000000000000000000000000000000000 0 (tsAll_z1_l0.drop 1) tsAll_z1_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_l0_p2 : chk Qz1_0 1 12 0 0x8000000 0 (tsAll_z1_l0.drop 2) tsAll_z1_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_l0_p3 : chk Qz1_0 1 12 0 0x800000000000000000000 0 (tsAll_z1_l0.drop 3) tsAll_z1_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_l0_p4 : chk Qz1_0 1 12 0 0x100000000000000000000000000000 0 (tsAll_z1_l0.drop 4) tsAll_z1_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_l0_p5 : chk Qz1_0 1 12 0 0x2000000000000000000000000000000000000000 0 (tsAll_z1_l0.drop 5) tsAll_z1_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_l0_p6 : chk Qz1_0 1 12 0 0x100000000000000000000000 0 (tsAll_z1_l0.drop 6) tsAll_z1_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_l0_p7 : chk Qz1_0 1 12 0 0x8000000000000000000000000000000000 0 (tsAll_z1_l0.drop 7) tsAll_z1_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_l0_p8 : chk Qz1_0 1 12 0 0x20000 0 (tsAll_z1_l0.drop 8) tsAll_z1_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_l0_p9 : chk Qz1_0 1 12 0 0x100 0 (tsAll_z1_l0.drop 9) tsAll_z1_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_l0_p10 : chk Qz1_0 1 12 0 0x40000 0 (tsAll_z1_l0.drop 10) tsAll_z1_l0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_l0_p11 : chk Qz1_0 1 12 0 0x10000000000000000000000 0 (tsAll_z1_l0.drop 11) tsAll_z1_l0 = false := by decide +kernel
def tsAll_z1_g1 : List Nat := [0x6000086610008000100000110c00000008000008860110, 0x2000086610008000100000110c00000008000000860110, 0x2000086410008000100000110800000008000000860110, 0x2000086410008000100000110000000008000000060110, 0x2000086410008000100000010000000008000000060100, 0x2000082410008000100000010000000000000000060100, 0x2000082010000000100000010000000000000000060100, 0x80010000000100000010000000000000000060100, 0x10000000000000010000000000000000060100, 0x10000000000000000040100, 0x10000000000000000040000, 0x10000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_p0 : chk Qz1_1 1 13 1 0x8000000 0 (tsAll_z1_g1.drop 0) tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_p1 : chk Qz1_1 1 13 1 0x400000000000000000000 0 (tsAll_z1_g1.drop 1) tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_p2 : chk Qz1_1 1 13 1 0x800000000000000000000 0 (tsAll_z1_g1.drop 2) tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_p3 : chk Qz1_1 1 13 1 0x100000000000000000000000 0 (tsAll_z1_g1.drop 3) tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_p4 : chk Qz1_1 1 13 1 0x4000000000000000000000000000000000000000 0 (tsAll_z1_g1.drop 4) tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_p5 : chk Qz1_1 1 13 1 0x8000000000000000000000000000000000 0 (tsAll_z1_g1.drop 5) tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_p6 : chk Qz1_1 1 13 1 0x2000000000000000000000000000000000000000 0 (tsAll_z1_g1.drop 6) tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_p7 : chk Qz1_1 1 13 1 0x100000000000000000000000000000 0 (tsAll_z1_g1.drop 7) tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_p8 : chk Qz1_1 1 13 1 0x20000 0 (tsAll_z1_g1.drop 8) tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_p9 : chk Qz1_1 1 13 1 0x100 0 (tsAll_z1_g1.drop 9) tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_p10 : chk Qz1_1 1 13 1 0x40000 0 (tsAll_z1_g1.drop 10) tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_p11 : chk Qz1_1 1 13 1 0x10000000000000000000000 0 (tsAll_z1_g1.drop 11) tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_n0 : chk Qz1_1 1 13 1 0 0x10000000000000000000000000 [] tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_n1 : chk Qz1_1 1 13 1 0 0x80000000000000000000000000000000000000000000 [] tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_n2 : chk Qz1_1 1 13 1 0 0x800000000 [] tsAll_z1_g1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem z1_g1_n3 : chk Qz1_1 1 13 1 0 0x200000000000000000000000000000000000000000 [] tsAll_z1_g1 = false := by decide +kernel
def tsAll_root : List Nat := [0x258010000d84000008040000b0010d010080582c00200, 0x250010000584000008040000b0010d010080582c00200, 0x250010000584000008040000b0010d010080502c00200, 0x250010000504000008040000b0010d010080102c00200, 0x250010000504000008040000a0010d000080102c00200, 0x250010000504000000040000a00109000080102c00200, 0x250010000504000000040000a00109000080002800200, 0x50010000504000000040000a00108000080002800200, 0x50010000404000000040000a00108000080000800200, 0x50010000404000000040000800108000000000800200, 0x40010000400000000040000800108000000000800200, 0x40000000400000000040000000108000000000800200, 0x40000000400000000000000000100000000000800200, 0x400000000000000000000000000000800200, 0x800200, 0x200]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_p0 : chk Qroot 0 15 1 0x200000000800000008000000000000010000580000000 0 (tsAll_root.drop 0) tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_p1 : chk Qroot 0 15 1 0x2000000 0 (tsAll_root.drop 7) tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_p2 : chk Qroot 0 15 1 0x200000000000000000000 0 (tsAll_root.drop 8) tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_p3 : chk Qroot 0 15 1 0x10000000000000000000000000000000000000000000 0 (tsAll_root.drop 9) tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_p4 : chk Qroot 0 15 1 0x800000000000000000000 0 (tsAll_root.drop 10) tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_p5 : chk Qroot 0 15 1 0x8000000000000000 0 (tsAll_root.drop 11) tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_p6 : chk Qroot 0 15 1 0x40000000000000000000000000000000000000000000 0 (tsAll_root.drop 12) tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_p7 : chk Qroot 0 15 1 0x400000000000000000000000000000000000 0 (tsAll_root.drop 13) tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_p8 : chk Qroot 0 15 1 0x800000 0 (tsAll_root.drop 14) tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_p9 : chk Qroot 0 15 1 0x200 0 (tsAll_root.drop 15) tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_n0 : chk Qroot 0 15 1 0 0x200000000000000000000000 [] tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_n1 : chk Qroot 0 15 1 0 0x4000000000000 [] tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_n2 : chk Qroot 0 15 1 0 0x10000000000000000000000000000000 [] tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_n3 : chk Qroot 0 15 1 0 0x400000000000000000000000000000000000 [] tsAll_root = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem root_n4 : chk Qroot 0 15 1 0 0x4000000000000000000000000000000 [] tsAll_root = false := by decide +kernel
lemma gL0_5 : ∀ e ∈ L0_5, HasGrade 0 e := allGrade_append (allGrade_withSig (all0_ok (by simp [L0_6]) kb0_5)) (by simp [L0_6])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma gG1_5 : ∀ e ∈ G1_5, HasGrade 1 e := allGrade_append (allGrade_withSig (all1_ok (by simp [G1_6]) (allGrade_sub gL0_5 (by decide +kernel)) kb1_5_plain)) (by simp [G1_6])
lemma gL0_4 : ∀ e ∈ L0_4, HasGrade 0 e := allGrade_append (allGrade_withSig (all0_ok gL0_5 kb0_4)) gL0_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma gG1_4 : ∀ e ∈ G1_4, HasGrade 1 e := allGrade_append (allGrade_withSig (all1_ok gG1_5 (allGrade_sub gL0_4 (by decide +kernel)) kb1_4_plain)) gG1_5
lemma gL0_3 : ∀ e ∈ L0_3, HasGrade 0 e := allGrade_append (allGrade_withSig (all0_ok gL0_4 kb0_3)) gL0_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma gG1_3 : ∀ e ∈ G1_3, HasGrade 1 e := allGrade_append (allGrade_withSig (all1_ok gG1_4 (allGrade_sub gL0_3 (by decide +kernel)) kb1_3_plain)) gG1_4
lemma gL0_2 : ∀ e ∈ L0_2, HasGrade 0 e := allGrade_append (allGrade_withSig (all0_ok gL0_3 kb0_2)) gL0_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma gG1_2_plain : ∀ e ∈ b1_2_plain, HasGrade 1 e := all1_ok gG1_3 (allGrade_sub gL0_2 (by decide +kernel)) kb1_2_plain
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma gG1_z3 : HasGrade 1 (3, 10) := one1T_ok gG1_3 (gL0_2 (3, 10) (by decide +kernel)) (by decide +kernel) (by decide +kernel) kb1_z3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma gG1_z5 : HasGrade 1 (5, 10) := one1T_ok gG1_3 (gL0_2 (5, 10) (by decide +kernel)) (by decide +kernel) (by decide +kernel) kb1_z5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma gG1_z18 : HasGrade 1 (18, 10) := one1T_ok gG1_3 (gL0_2 (18, 10) (by decide +kernel)) (by decide +kernel) (by decide +kernel) kb1_z18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma gG1_z65 : HasGrade 1 (65, 10) := one1T_ok gG1_3 (gL0_2 (65, 10) (by decide +kernel)) (by decide +kernel) (by decide +kernel) kb1_z65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma gG1_z72 : HasGrade 1 (72, 10) := one1T_ok gG1_3 (gL0_2 (72, 10) (by decide +kernel)) (by decide +kernel) (by decide +kernel) kb1_z72
def b1_2_all : List (ℕ × ℕ) := (3, 10) :: (5, 10) :: (18, 10) :: (65, 10) :: (72, 10) :: b1_2_plain
lemma gG1_2_all : ∀ e ∈ b1_2_all, HasGrade 1 e := by
  intro e he
  simp only [b1_2_all, List.mem_cons] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | he
  · exact gG1_z3
  · exact gG1_z5
  · exact gG1_z18
  · exact gG1_z65
  · exact gG1_z72
  · exact gG1_2_plain e he
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma gG1_2 : ∀ e ∈ G1_2, HasGrade 1 e := allGrade_append (allGrade_withSig (allGrade_sub gG1_2_all (by decide +kernel))) gG1_3
lemma gL0_1 : ∀ e ∈ L0_1, HasGrade 0 e := allGrade_append (allGrade_withSig (all0_ok gL0_2 kb0_1)) gL0_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma gG1_1_plain : ∀ e ∈ b1_1_plain, HasGrade 1 e := all1_ok gG1_2 (allGrade_sub gL0_1 (by decide +kernel)) kb1_1_plain
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma gG1_z64 : HasGrade 1 (64, 12) := one1T_ok gG1_2 (gL0_1 (64, 12) (by decide +kernel)) (by decide +kernel) (by decide +kernel) kb1_z64
def b1_1_all : List (ℕ × ℕ) := (64, 12) :: b1_1_plain
lemma gG1_1_all : ∀ e ∈ b1_1_all, HasGrade 1 e := by
  intro e he
  simp only [b1_1_all, List.mem_cons] at he
  rcases he with rfl | he
  · exact gG1_z64
  · exact gG1_1_plain e he
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma gG1_1 : ∀ e ∈ G1_1, HasGrade 1 e := allGrade_append (allGrade_withSig (allGrade_sub gG1_1_all (by decide +kernel))) gG1_2
def PSh_z16_l0 : List (ℕ × ℕ) := [(0x80, 0), (0x11000000000020000000000200008000000000000000, 1), (0x10000000000000004000000000000, 6), (0x4000000000, 8), (0x8000000200000000000000000000040000000000, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma shOk_z16_l0 : symShardsOk 16 0 sigV tsAll_z16_l0 PSh_z16_l0 [] = true := by decide +kernel
def PSh_z16_g1 : List (ℕ × ℕ) := [(0x4000000000, 0), (0x1000000000000000000000000000000000000000000, 1), (0x10000000000000000000000000000, 2), (0x10000000000000000000000000000000000000000000, 3), (0x80, 4), (0x20000000000200008004000000000000, 5), (0x200000000000000000000000000000000, 9), (0x40000000000, 10), (0x8000000000000000000000000000000000000000, 11)]
def NSh_z16_g1 : List ℕ := [0x2000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000, 0x40000000000000000000000000000000, 0x10000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma shOk_z16_g1 : symShardsOk 16 1 sigV tsAll_z16_g1 PSh_z16_g1 NSh_z16_g1 = true := by decide +kernel
def PSh_z1_l0 : List (ℕ × ℕ) := [(0x400000000000000000000, 0), (0x4000000000000000000000000000000000000000, 1), (0x8000000, 2), (0x800000000000000000000, 3), (0x100000000000000000000000000000, 4), (0x2000000000000000000000000000000000000000, 5), (0x100000000000000000000000, 6), (0x8000000000000000000000000000000000, 7), (0x20000, 8), (0x100, 9), (0x40000, 10), (0x10000000000000000000000, 11)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma shOk_z1_l0 : symShardsOk 1 0 tau0V tsAll_z1_l0 PSh_z1_l0 [] = true := by decide +kernel
def PSh_z1_g1 : List (ℕ × ℕ) := [(0x8000000, 0), (0x400000000000000000000, 1), (0x800000000000000000000, 2), (0x100000000000000000000000, 3), (0x4000000000000000000000000000000000000000, 4), (0x8000000000000000000000000000000000, 5), (0x2000000000000000000000000000000000000000, 6), (0x100000000000000000000000000000, 7), (0x20000, 8), (0x100, 9), (0x40000, 10), (0x10000000000000000000000, 11)]
def NSh_z1_g1 : List ℕ := [0x10000000000000000000000000, 0x80000000000000000000000000000000000000000000, 0x800000000, 0x200000000000000000000000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma shOk_z1_g1 : symShardsOk 1 1 tau0V tsAll_z1_g1 PSh_z1_g1 NSh_z1_g1 = true := by decide +kernel
def PSh_root : List (ℕ × ℕ) := [(0x200000000800000008000000000000010000580000000, 0), (0x2000000, 7), (0x200000000000000000000, 8), (0x10000000000000000000000000000000000000000000, 9), (0x800000000000000000000, 10), (0x8000000000000000, 11), (0x40000000000000000000000000000000000000000000, 12), (0x400000000000000000000000000000000000, 13), (0x800000, 14), (0x200, 15)]
def NSh_root : List ℕ := [0x200000000000000000000000, 0x4000000000000, 0x10000000000000000000000000000000, 0x400000000000000000000000000000000000, 0x4000000000000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma shOk_root : symShardsOk 0 1 sigV tsAll_root PSh_root NSh_root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma Qz16_0_sub : Qz16_0.all (fun e => L0_1.any (fun a => Nat.beq a.1 e.1 && Nat.ble e.2 a.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma Qz16_1_sub : Qz16_1.all (fun e => G1_1.any (fun a => Nat.beq a.1 e.1 && Nat.ble e.2 a.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma Qz1_0_sub : Qz1_0.all (fun e => L0_1.any (fun a => Nat.beq a.1 e.1 && Nat.ble e.2 a.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma Qz1_1_sub : Qz1_1.all (fun e => G1_1.any (fun a => Nat.beq a.1 e.1 && Nat.ble e.2 a.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma pOk_Qz16_0 : pOk 16 Qz16_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma pOk_Qz16_1 : pOk 16 Qz16_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma pOk_Qz1_0 : pOk 1 Qz1_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma pOk_Qz1_1 : pOk 1 Qz1_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma pOk_Qroot : pOk 0 Qroot = true := by decide +kernel
lemma grade_z16_0 : HasGrade 0 (16, 12) := by
  refine grade0_of_symShards (f := sigF) (permV := sigV) (tsAll := tsAll_z16_l0) (PSh := PSh_z16_l0)
    pOk_Qz16_0 (by omega) (allGrade_sub gL0_1 Qz16_0_sub)
    (fun j hj _ => sigF_lt hj) (fun j hj hm => by rwa [mz_sig_fix 16 sigZ_16 j hj]) (fun j hj _ => sigF_invol hj)
    (pull_sig_tz_fix 16 sigZ_16) (sig_WZ 16 sigZ_16) (pull_sig_rawP_fix 16 sigZ_16)
    shOk_z16_l0 ?_ (by simp [PSh_z16_l0]) (by omega)
  intro p hp
  simp only [PSh_z16_l0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact z16_l0_p0
  · exact z16_l0_p1
  · exact z16_l0_p2
  · exact z16_l0_p3
  · exact z16_l0_p4
lemma grade_z16_1 : HasGrade 1 (16, 12) := by
  refine grade1_of_symShards (f := sigF) (permV := sigV) (tsAll := tsAll_z16_g1) (PSh := PSh_z16_g1) (NSh := NSh_z16_g1)
    grade_z16_0 pOk_Qz16_1 (by omega) (allGrade_sub gG1_1 Qz16_1_sub)
    (fun j hj _ => sigF_lt hj) (fun j hj hm => by rwa [mz_sig_fix 16 sigZ_16 j hj]) (fun j hj _ => sigF_invol hj)
    (pull_sig_tz_fix 16 sigZ_16) (sig_WZ 16 sigZ_16) (pull_sig_rawP_fix 16 sigZ_16)
    shOk_z16_g1 ?_ ?_ (by simp [PSh_z16_g1]) (by omega)
  · intro p hp
    simp only [PSh_z16_g1, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact z16_g1_p0
    · exact z16_g1_p1
    · exact z16_g1_p2
    · exact z16_g1_p3
    · exact z16_g1_p4
    · exact z16_g1_p5
    · exact z16_g1_p6
    · exact z16_g1_p7
    · exact z16_g1_p8
  · intro nH hn
    simp only [NSh_z16_g1, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact z16_g1_n0
    · exact z16_g1_n1
    · exact z16_g1_n2
    · exact z16_g1_n3
lemma grade_z1_0 : HasGrade 0 (1, 13) := by
  refine grade0_of_symShards (f := tau0F) (permV := tau0V) (tsAll := tsAll_z1_l0) (PSh := PSh_z1_l0)
    pOk_Qz1_0 (by omega) (allGrade_sub gL0_1 Qz1_0_sub)
    (fun j hj hm => tau0F_lt hj hm) (fun j hj hm => tau0F_m1 hj hm) (fun j hj hm => tau0F_invol hj hm)
    pull_tau0_tz1 tau0_WZ pull_tau0_rawP
    shOk_z1_l0 ?_ (by simp [PSh_z1_l0]) (by omega)
  intro p hp
  simp only [PSh_z1_l0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact z1_l0_p0
  · exact z1_l0_p1
  · exact z1_l0_p2
  · exact z1_l0_p3
  · exact z1_l0_p4
  · exact z1_l0_p5
  · exact z1_l0_p6
  · exact z1_l0_p7
  · exact z1_l0_p8
  · exact z1_l0_p9
  · exact z1_l0_p10
  · exact z1_l0_p11
lemma grade_z1_1 : HasGrade 1 (1, 13) := by
  refine grade1_of_symShards (f := tau0F) (permV := tau0V) (tsAll := tsAll_z1_g1) (PSh := PSh_z1_g1) (NSh := NSh_z1_g1)
    grade_z1_0 pOk_Qz1_1 (by omega) (allGrade_sub gG1_1 Qz1_1_sub)
    (fun j hj hm => tau0F_lt hj hm) (fun j hj hm => tau0F_m1 hj hm) (fun j hj hm => tau0F_invol hj hm)
    pull_tau0_tz1 tau0_WZ pull_tau0_rawP
    shOk_z1_g1 ?_ ?_ (by simp [PSh_z1_g1]) (by omega)
  · intro p hp
    simp only [PSh_z1_g1, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact z1_g1_p0
    · exact z1_g1_p1
    · exact z1_g1_p2
    · exact z1_g1_p3
    · exact z1_g1_p4
    · exact z1_g1_p5
    · exact z1_g1_p6
    · exact z1_g1_p7
    · exact z1_g1_p8
    · exact z1_g1_p9
    · exact z1_g1_p10
    · exact z1_g1_p11
  · intro nH hn
    simp only [NSh_z1_g1, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact z1_g1_n0
    · exact z1_g1_n1
    · exact z1_g1_n2
    · exact z1_g1_n3
def G1_all : List (ℕ × ℕ) := (16, 12) :: (1, 13) :: (4, 13) :: G1_1
lemma gG1_all : ∀ e ∈ G1_all, HasGrade 1 e := by
  intro e he
  simp only [G1_all, List.mem_cons] at he
  rcases he with rfl | rfl | rfl | he
  · exact grade_z16_1
  · exact grade_z1_1
  · exact sigZ_1 ▸ grade_sig grade_z1_1
  · exact gG1_1 e he
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
lemma Qroot_sub : Qroot.all (fun e => G1_all.any (fun a => Nat.beq a.1 e.1 && Nat.ble e.2 a.2)) = true := by decide +kernel
lemma noRootOne {k : ℕ} {S : Finset ℕ} (hk : k ≤ 15) (hSW : (S : Set ℕ) ⊆ WZ 0)
    (hl : Live Z0 (mz 0) (tz 0) k 1 S)
    (lower : ∀ j < k, ∀ u ≤ 1, ¬ Steps (mz 0) (tz 0) j u (C (mz 0) (WZ 0))) : False := by
  refine symShards_elim (f := sigF) (permV := sigV) (tsAll := tsAll_root) (PSh := PSh_root) (NSh := NSh_root)
    le_rfl pOk_Qroot (by omega) hk (allGrade_sub gG1_all Qroot_sub) hSW hl lower
    (fun j hj _ => sigF_lt hj) (fun j hj hm => by rwa [mz_sig_fix 0 sigZ_zero j hj]) (fun j hj _ => sigF_invol hj)
    (pull_sig_tz_fix 0 sigZ_zero) (sig_WZ 0 sigZ_zero) (pull_sig_rawP_fix 0 sigZ_zero)
    shOk_root ?_ ?_ (by simp [PSh_root])
  · intro p hp
    simp only [PSh_root, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact root_p0
    · exact root_p1
    · exact root_p2
    · exact root_p3
    · exact root_p4
    · exact root_p5
    · exact root_p6
    · exact root_p7
    · exact root_p8
    · exact root_p9
  · rintro _ nH hn
    simp only [NSh_root, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact root_n0
    · exact root_n1
    · exact root_n2
    · exact root_n3
    · exact root_n4
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
def isNotOp (o : GateOp) : Bool := match o with | .not => true | _ => false
def countNot : List Gate → ℕ
  | [] => 0
  | g :: gs => (if isNotOp g.op then 1 else 0) + countNot gs
lemma isNotOp_eq (o : GateOp) : isNotOp o = true ↔ o = GateOp.not := by cases o <;> simp [isNotOp]
lemma countNotZero (gs : List Gate) (h : ∀ i : Fin gs.length, (gs.get i).op ≠ GateOp.not) : countNot gs = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hn : g.op ≠ GateOp.not := h ⟨0, by simp⟩
    have hn' : isNotOp g.op = false := Bool.eq_false_iff.2 fun e => hn ((isNotOp_eq _).1 e)
    have tail : ∀ i : Fin gs.length, (gs.get i).op ≠ GateOp.not := fun i => h i.succ
    simp [countNot, hn', ih tail]
lemma countNotAtMostOne (gs : List Gate)
    (h : ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j) :
    countNot gs ≤ 1 := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    by_cases hg : g.op = GateOp.not
    · have tail : ∀ i : Fin gs.length, (gs.get i).op ≠ GateOp.not := by
        intro i hi
        have he := h ⟨0, by simp⟩ i.succ hg hi
        have hv := congrArg Fin.val he
        simp at hv
      have hgt : isNotOp g.op = true := (isNotOp_eq _).2 hg
      simp [countNot, hgt, countNotZero gs tail]
    · have tail : ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j := by
        intro i j hi hj
        exact Fin.succ_inj.mp (h i.succ j.succ hi hj)
      have hgf : isNotOp g.op = false := Bool.eq_false_iff.2 fun e => hg ((isNotOp_eq _).1 e)
      simpa [countNot, hgf] using ih tail
lemma exSteps (T : ℕ) (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),
    (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    ∃ k u, k ≤ gs.length ∧ u ≤ countNot gs ∧ Steps m T k u S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact ⟨0, 0, le_rfl, le_rfl, .done (getD_mem hw h0 i)⟩
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → ∃ k u, k ≤ (g :: gs).length ∧ u ≤ countNot (g :: gs) ∧ Steps m T k u S := by
      intro h
      obtain ⟨k, u, hk, hu, st⟩ := ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        exact hx.elim (hw x) (fun e => e ▸ h)) h0 hm hgs hT
      exact ⟨k, u, by simp; omega, by simp only [countNot]; omega, st⟩
    obtain ⟨k, u, hk, hu, go⟩ := ih (w ++ [gv m w g]) (insert (gv m w g) S) (fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inr (hw x hx)
      · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, _⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact ⟨k + 1, u, by simpa using hk, by simpa [countNot, isNotOp] using hu, .bi (d := false) (rd i) (rd j) go⟩
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact ⟨k + 1, u, by simpa using hk, by simpa [countNot, isNotOp] using hu, .bi (d := true) (rd i) (rd j) go⟩
    · match l with
      | [] => exact stay hm
      | i :: _ => exact ⟨k + 1, u + 1, by simpa using hk, by simp [countNot, isNotOp]; omega, .un (rd i) go⟩
end circuit
def f (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 2 && x 4) || (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 5 && x 7)
def EF : ℕ := (rawP.getD 0 0 &&& rawP.getD 3 0) ||| (rawP.getD 1 0 &&& rawP.getD 3 0) ||| (rawP.getD 0 0 &&& rawP.getD 4 0) ||| (rawP.getD 2 0 &&& rawP.getD 4 0) ||| (rawP.getD 1 0 &&& rawP.getD 5 0) ||| (rawP.getD 2 0 &&& rawP.getD 5 0) ||| (rawP.getD 3 0 &&& rawP.getD 5 0) ||| (rawP.getD 0 0 &&& rawP.getD 6 0) ||| (rawP.getD 1 0 &&& rawP.getD 6 0) ||| (rawP.getD 2 0 &&& rawP.getD 6 0) ||| (rawP.getD 3 0 &&& rawP.getD 6 0) ||| (rawP.getD 4 0 &&& rawP.getD 6 0) ||| (rawP.getD 0 0 &&& rawP.getD 7 0) ||| (rawP.getD 1 0 &&& rawP.getD 7 0) ||| (rawP.getD 2 0 &&& rawP.getD 7 0) ||| (rawP.getD 4 0 &&& rawP.getD 7 0) ||| (rawP.getD 5 0 &&& rawP.getD 7 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 8 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 8 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 8 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
def rowIndex (x : Fin 8 → Bool) : ℕ :=
  rowTbl.getD (1 * (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat + 16 * (x 4).toNat + 32 * (x 5).toNat + 64 * (x 6).toNat + 128 * (x 7).toNat) 0
abbrev ordered (positive a b : Bool) : Prop := (bif positive then a && !b else b && !a) = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma inputOrder : ∀ (x : Fin 8 → Bool) (i : Fin 8), ordered (f x)
    (((rawP.getD i.val 0) &&& mz 0).testBit (rowIndex x)) (x i) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma targetRow : ∀ x : Fin 8 → Bool, (tz 0).testBit (rowIndex x) = f x := by decide +kernel
lemma orderOp : ∀ p d a b c e : Bool, ordered p a c → ordered p b e →
    ordered p (bif d then a || b else a && b) (bif d then c || e else c && e) := by decide
lemma orderTarget (a b : Bool) (h : ordered a a b) : b = a := by
  cases a <;> cases b <;> simp_all [ordered]
def monoGates (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2
def wires (gs : List Gate) (x : Fin 8 → Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn x)
lemma wires_add (gs : List Gate) (g : Gate) (x : Fin 8 → Bool) :
    wires (gs ++ [g]) x = wires gs x ++ [g.op.eval (g.inputs.map fun i => (wires gs x).getD i false)] := by
  simp [wires, List.foldl_append]
lemma wires_len (gs : List Gate) (x : Fin 8 → Bool) : (wires gs x).length = 8 + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wires]
  | append_singleton gs g ih => simp [wires_add, ih, Nat.add_assoc]
def realizes (gs : List Gate) (w : ℕ) : Prop :=
  ∃ i < 8 + gs.length, ∀ x : Fin 8 → Bool,
    ordered (f x) (w.testBit (rowIndex x)) ((wires gs x).getD i false)
lemma realizes_keep {gs : List Gate} {w : ℕ} (h : realizes gs w) (g : Gate) :
    realizes (gs ++ [g]) w := by
  obtain ⟨i, hi, hr⟩ := h
  refine ⟨i, by simp; omega, fun x => ?_⟩
  rw [wires_add, List.getD_append _ _ _ _ (by rw [wires_len]; exact hi)]
  exact hr x
def binaryGate (d : Bool) (i j : ℕ) : Gate := ⟨bif d then GateOp.or else GateOp.and, [i, j]⟩
lemma realizes_op {gs : List Gate} {a b : ℕ} (ha : realizes gs a) (hb : realizes gs b) (d : Bool) :
    ∃ g : Gate, ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      realizes (gs ++ [g]) (op d a b) := by
  obtain ⟨i, _, hi⟩ := ha
  obtain ⟨j, _, hj⟩ := hb
  refine ⟨binaryGate d i j, by cases d <;> simp [binaryGate], 8 + gs.length, by simp, fun x => ?_⟩
  rw [wires_add, List.getD_append_right _ _ _ _ (by rw [wires_len]), wires_len, Nat.sub_self, op_bit]
  have h := orderOp (f x) d _ _ _ _ (hi x) (hj x)
  cases d <;> simpa [binaryGate, GateOp.eval] using h
def monoResult (q : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), monoGates gs ∧ gs.length ≤ q ∧
    ∀ x : Fin 8 → Bool, (wires gs x).getD o false = f x
lemma liveMono {k t : ℕ} {S : Finset ℕ} (h : Live Z0 (mz 0) (tz 0) k t S) :
    t = 0 → ∀ gs : List Gate, monoGates gs → (∀ a ∈ S, realizes gs a) → monoResult (gs.length + k) := by
  induction h with
  | stop =>
    intro _ gs hg hr
    obtain ⟨i, _, hi⟩ := hr (tz 0) (by simp)
    refine ⟨gs, i, hg, by omega, fun x => ?_⟩
    exact orderTarget _ _ (targetRow x ▸ hi x)
  | un _ ih => intro h; omega
  | @bi k t d a b U _ _ _ ih =>
    intro ht gs hg hr
    obtain ⟨g, hg', hw⟩ := realizes_op (hr a (by simp)) (hr b (by simp)) d
    have hnext : monoGates (gs ++ [g]) := by
      intro y hy
      rcases List.mem_append.1 hy with h | h
      · exact hg y h
      · obtain rfl := List.mem_singleton.1 h
        exact hg'
    have finish := ih ht (gs ++ [g]) hnext (by
      intro w hw'
      rcases Finset.mem_insert.1 hw' with e | e
      · exact e ▸ hw
      · exact realizes_keep (hr w (by simp [e])) g)
    convert finish using 1
    simp
    omega
lemma initialMono {k : ℕ} {S : Finset ℕ} (hs : (S : Set ℕ) ⊆ WZ 0)
    (hl : Live Z0 (mz 0) (tz 0) k 0 S) : monoResult k := by
  have h := liveMono hl rfl [] (by simp [monoGates]) (by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := hs ha
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hw
    let j : Fin 8 := ⟨i, by simpa only [rawP_len] using hi⟩
    refine ⟨i, by simpa only [List.length_nil, Nat.add_zero] using j.isLt, fun x => ?_⟩
    have hget : rawP.getD i 0 = w := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact he
    have ht := inputOrder x j
    change ordered (f x) (((rawP.getD i 0) &&& mz 0).testBit (rowIndex x)) (x j) at ht
    rw [hget] at ht
    change ordered _ _ ((List.ofFn x).getD i false)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (List.ofFn x).length by simpa only [List.length_ofFn] using j.isLt)]
    simpa only [Option.getD_some, List.getElem_ofFn] using ht)
  simpa using h
lemma stepsBridge (gates : List Gate) (out : ℕ)
    (hD : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hf : ∀ y : Fin 8 → Bool, Circuit.eval ⟨gates, out⟩ (List.ofFn y) = f y) :
    ∃ k u, k ≤ gates.length ∧ u ≤ countNot gates ∧ Steps (mz 0) (tz 0) k u (C (mz 0) (WZ 0)) := by
  let row : ℕ → Fin 8 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ 0) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, hw, rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz 0) gates init).getD out 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact exSteps (mz 0) (tz 0) gates init (C (mz 0) (WZ 0))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩
lemma compareShort {q u budget : ℕ} (hbudget : budget < 16) (hq : q ≤ budget) (hu : u ≤ 1)
    (st : Steps (mz 0) (tz 0) q u (C (mz 0) (WZ 0))) : monoResult budget := by
  classical
  have hex : ∃ j, ∃ v ≤ 1, Steps (mz 0) (tz 0) j v (C (mz 0) (WZ 0)) := ⟨q, u, hu, st⟩
  set k := Nat.find hex
  have hkb : k ≤ budget := le_trans (Nat.find_min' hex ⟨u, hu, st⟩) hq
  obtain ⟨v, hv, hst⟩ := Nat.find_spec hex
  obtain ⟨k', t', S, hk', ht', _, hS, hl⟩ := hst.liveCount
  have ht1 : t' ≤ 1 := by omega
  have hkeq : k' = k := le_antisymm hk' (Nat.find_min' hex ⟨t', ht1, hl.steps.widen hS⟩)
  subst hkeq
  have lower : ∀ j < k, ∀ w ≤ 1, ¬ Steps (mz 0) (tz 0) j w (C (mz 0) (WZ 0)) :=
    fun j hj w hw hs => Nat.find_min hex hj ⟨w, hw, hs⟩
  have hCS : C (mz 0) (S : Set ℕ) ⊆ C (mz 0) (WZ 0) := by rintro x (hx | hx); exact hS hx; exact Or.inr hx
  have hm : MinB Z0 (mz 0) (tz 0) k t' S := ⟨hl, fun j hj w hw h => lower j hj w (by omega) (h.widen hCS)⟩
  have hT : tz 0 &&& mz 0 = tz 0 := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hbd : ∀ x ∈ S, x &&& mz 0 = x := by
    intro x hx; rcases hS hx with ⟨w, _, rfl⟩ | c
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at c; rcases c with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (by decide +kernel) (by decide +kernel) hbd
  have hSW : (S : Set ℕ) ⊆ WZ 0 := by
    intro x hx; rcases hS hx with h | c
    · exact h
    · simp at c; rcases c with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  by_cases hz : t' = 0
  · subst t'
    obtain ⟨gs, out, hg, hlen, valid⟩ := initialMono hSW hl
    exact ⟨gs, out, hg, by omega, valid⟩
  · have ht'1 : t' = 1 := by omega
    subst t'
    exact False.elim (noRootOne (by omega) hSW hl lower)
def CC : List Gate :=
  [⟨.or, [5, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [16, 8]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [21, 22]⟩]
lemma ccLen : CC.length = 16 := rfl
theorem ccBasis : ∀ g ∈ CC, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma ccExactLen : ∀ g ∈ CC, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2 := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
def gvW (w : List ℕ) (g : Gate) : ℕ :=
  match g.op, g.inputs with
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | _, _ => 0
def exW (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun w g => w ++ [gvW w g]) w
lemma gvW_bit (b : ℕ) (w : List ℕ) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) :
    (gvW w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only at hop hlen
  rcases hop with rfl | rfl
  · match l, hlen with
    | [i, j], _ => simp only [gvW, List.getD_eq_getElem?_getD, Nat.testBit_and, List.map_cons, List.map_nil, e1, List.all_cons, id_eq, List.all_nil, Bool.and_true]
  · match l, hlen with
    | [i, j], _ => simp only [gvW, List.getD_eq_getElem?_getD, Nat.testBit_or, List.map_cons, List.map_nil, e2, List.any_cons, id_eq, List.any_nil, Bool.or_false]
lemma exW_bit (b : ℕ) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) →
    (exW gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gvW_bit b w g (hg g List.mem_cons_self)]
    have hrest := ih (w ++ [gvW w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at hrest
    exact hrest
def ttV : List ℕ :=
  [Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xaaaaaaaaaaaaaaaa 64) 0xaaaaaaaaaaaaaaaa) 64) 0xaaaaaaaaaaaaaaaa) 64) 0xaaaaaaaaaaaaaaaa,
   Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcccccccccccccccc 64) 0xcccccccccccccccc) 64) 0xcccccccccccccccc) 64) 0xcccccccccccccccc,
   Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0f0f0f0f0f0f0f0 64) 0xf0f0f0f0f0f0f0f0) 64) 0xf0f0f0f0f0f0f0f0) 64) 0xf0f0f0f0f0f0f0f0,
   Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff00ff00ff00ff00 64) 0xff00ff00ff00ff00) 64) 0xff00ff00ff00ff00) 64) 0xff00ff00ff00ff00,
   Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff0000ffff0000 64) 0xffff0000ffff0000) 64) 0xffff0000ffff0000) 64) 0xffff0000ffff0000,
   Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffff00000000 64) 0xffffffff00000000) 64) 0xffffffff00000000) 64) 0xffffffff00000000,
   Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffffff 64) 0x0) 64) 0xffffffffffffffff) 64) 0x0,
   Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffffff 64) 0xffffffffffffffff) 64) 0x0) 64) 0x0]
def ttF : ℕ :=
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffffffffefe) 64) 0xfffffffefffffffe) 64) 0xfffefffcfefaee00
def ttE (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) : ℕ :=
  x0.toNat + 2 * x1.toNat + 4 * x2.toNat + 8 * x3.toNat + 16 * x4.toNat + 32 * x5.toNat + 64 * x6.toNat + 128 * x7.toNat
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem onWitPt : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool,
    (ttV.map fun v => v.testBit (ttE x0 x1 x2 x3 x4 x5 x6 x7)) = [x0, x1, x2, x3, x4, x5, x6, x7] ∧
    ttF.testBit (ttE x0 x1 x2 x3 x4 x5 x6 x7) =
      ((x0 && x3) || (x1 && x3) || (x0 && x4) || (x2 && x4) || (x1 && x5) || (x2 && x5) || (x3 && x5) || (x0 && x6) || (x1 && x6) || (x2 && x6) || (x3 && x6) || (x4 && x6) || (x0 && x7) || (x1 && x7) || (x2 && x7) || (x4 && x7) || (x5 && x7)) := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem onWitEx : (exW CC ttV).getD 23 0 = ttF := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem onGraphCorrect : ∀ x : Fin 8 → Bool, f x = decide (∃ i < ([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by decide +kernel
theorem ccCorrect : ∀ x : Fin 8 → Bool, Circuit.eval ⟨CC, 23⟩ (List.ofFn x) = f x := by
  intro x
  obtain ⟨h1, h2⟩ := onWitPt (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  have e8 : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := rfl
  rw [e8, ← h1]
  show ((CC.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    (ttV.map fun v => v.testBit (ttE (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)))).getD 23 false) = f x
  rw [← exW_bit (ttE (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)) CC ttV ccExactLen, getD_map, onWitEx, h2]
  rfl
theorem onFinal : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o hfit hone hev
  have hf : ∀ y : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y := fun y => (hev y).trans (onGraphCorrect y).symm
  by_cases hge : 16 ≤ gates.length
  · have hw : CC.length = 16 := ccLen
    exact ⟨CC, 23, ccBasis, by omega, fun x => (ccCorrect x).trans (onGraphCorrect x)⟩
  · have hD : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
      intro g hg; obtain ⟨ho, hl⟩ := hfit g hg
      exact ⟨by rcases ho with h | h | h <;> simp [h], hl⟩
    obtain ⟨k, u, hk, hu, hst⟩ := stepsBridge gates o hD hf
    have hu1 : u ≤ 1 := le_trans hu (countNotAtMostOne gates hone)
    obtain ⟨gs, out, hg, hlen, hval⟩ := compareShort (by omega) hk hu1 hst
    exact ⟨gs, out, hg, hlen, fun x => (hval x).trans (onGraphCorrect x)⟩
end PEqualNP.Outside.L_meta_59841
theorem PEqualNP.Outside.L_meta_59841 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) :=
  PEqualNP.Outside.L_meta_59841.onFinal
