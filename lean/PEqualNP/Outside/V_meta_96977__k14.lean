import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96977__k14
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
inductive Steps (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {S} : T ∈ S → Steps m T 0 0 S
  | un {q u S a} : a ∈ S → Steps m T q u (insert (a ^^^ m) S) → Steps m T (q+1) (u+1) S
  | bi {q u S d a b} : a ∈ S → b ∈ S → Steps m T q u (insert (op d a b) S) → Steps m T (q+1) u S

lemma Steps.widen {m T q u S} (h : Steps m T q u S) :
    ∀ {S'}, S ⊆ S' → Steps m T q u S' := by
  induction h with
  | done h => intro _ hs; exact .done (hs h)
  | un ha _ ih => intro _ hs; exact .un (hs ha) (ih (Set.insert_subset_insert hs))
  | bi ha hb _ ih => intro _ hs; exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))

lemma Steps.sol {m T q u S} (h : Steps m T q u S) : Sol Z0 m T q S := by
  induction h with
  | done h => exact .done h
  | un ha _ ih => exact .un ha ih
  | bi ha hb _ ih => exact .bi ha hb (al0 _ _ _) ih

def NoShort (m T k t : ℕ) (S : Set ℕ) : Prop :=
  ∀ q u, u ≤ t → q < k → q + t ≤ k + u → ¬ Steps m T q u S

lemma NoShort.of_sol {m T k t : ℕ} {S : Set ℕ} (h : ∀ q < k, ¬ Sol Z0 m T q S) : NoShort m T k t S :=
  fun q _ _ hq _ hs => h q hq hs.sol

lemma NoShort.mono {m T k t : ℕ} {S S' : Set ℕ} (h : NoShort m T k t S') (hs : S ⊆ S') : NoShort m T k t S :=
  fun q u hu hq hqt st => h q u hu hq hqt (st.widen hs)
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; grind
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; grind
lemma Live.steps {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Steps m T k t (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.widen ?_)
    intro x hx; simp at hx ⊢; grind
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (ih.widen ?_)
    intro x hx; simp at hx ⊢; grind
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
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
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ NoShort m T k t (C m S)
lemma Un.steps {m T a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Steps m T q u (C m S')) :
    Steps m T (q + 1) (u + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.widen ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.steps {m T a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Steps m T q u (C m S')) :
    Steps m T (q + 1) u (C m S) := by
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
    (hm : NoShort m T (k + 1) (t + 1) (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q u hu hq hqt hs => hm (q + 1) (u + 1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) t (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q u hu hq hqt hs => hm (q + 1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) (t + 1) (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k t (by omega) (by omega) (by omega)
  refine hl.steps.widen fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) t (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k t le_rfl (by omega) (by omega)
  refine hl.steps.widen fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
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
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → t = t2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk ht'
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (t2 + 1) (by omega) (by omega) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.steps.widen fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk, ← ht']; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (t0 + 2) (by omega) (by omega) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.steps.widen fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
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
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
section countProjection
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.stepIm {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) (u+1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) u (C n (Im n S)) := by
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

lemma Min.projectCount (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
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
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left ((Cst_neg hn).2 hc), Finset.card_insert_of_notMem (by simp [hf])] at hq
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q+1,u,hu',?_,hu.stepIm hs⟩
        rw [ite_eq_right hcb]; omega
end countProjection
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, u, hu, hq, hs⟩ := h.projectCount (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q u hu (by omega) (by omega) hs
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
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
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
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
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
  · simp only [Finset.mem_insert] at hc ⊢; grind
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; grind
  · rintro rfl; grind
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : NoShort m T (k + 1) t (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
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
    (hm : NoShort m T (k + 1) (t + 1) (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : NoShort m T k 0 (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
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
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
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
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NoShort m T k t (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; grind)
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
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NoShort m T k t (C m (S : Set ℕ)))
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
    · split_ifs with h <;> simp at ha ⊢; grind
    · split_ifs with h <;> simp at hb ⊢; grind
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
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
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
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NoShort m T k t (C m (S : Set ℕ)))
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
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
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
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; grind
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
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; grind
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; grind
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
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; grind
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; grind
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
  p : Nat
  q : Nat
  sp0 : Nat
  spN : Nat
structure X where
  w : W
  s : Nat
  p : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 0x228
def AA : Nat := 0x7fdddbffebdd7bbbffebdddfff775eedfff6efffb77ffddffeffdffadffb5ffaffd6b5ffadb5adabffaaffd6dad6d5b6bffaaed55d00000000000000000000000000000000
def HX : Nat := 0x10020052004a00500294a00524a52540055002925292a494005512aa200000000000000000000000000000000
def HY : Nat := 0x8022240014228444001422200088a1120009100048800220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def mkWC (l s a b c r : Nat) : W :=
  (fun p => (fun q => (fun pq => ⟨s, a, b, c, r, p, q, Nat.xor p pq, Nat.xor q pq⟩) (Nat.land p q)) (Nat.land (Nat.shiftRight s NN) l)) (Nat.land s l)
def spW (d : Bool) (w : W) : Nat := Bool.rec (motive := fun _ => Nat) w.sp0 (Nat.lor w.sp0 w.spN) d
def twiceGoW (d : Bool) (v : List W) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ b => b)
    (fun w _ ih a b => (fun u => ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (spW d w)) v
def wstW (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twiceGoW d v 0 0)
def st (n : Nat) (f : Nat → Bool) : Bool := f n
def sp (d : Bool) (l s : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) ((fun x => Nat.xor x (Nat.land x (Nat.shiftRight s NN))) (Nat.land s l))
    (Nat.land (Nat.xor s (Nat.shiftRight s NN)) l) d
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twiceGo (d : Bool) (l : Nat) (v : List W) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ b => b)
    (fun w _ ih a b => (fun u => ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (sp d l w.s)) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat := twiceGo d l v 0 0
def hit (f e : Nat) : Bool := Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0)) false (Nat.beq (Nat.land (Nat.land f HX) e) 0)
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def flag2 (d : Bool) (l o : Nat) (w : W) : Nat :=
  (fun u => Bool.rec (motive := fun _ => Nat) (Nat.add u AA)
    (Bool.rec (motive := fun _ => Nat) (Nat.add u AA) (flag true l o w) (Nat.beq u 0)) d) (Nat.land (sp false l w.s) o)
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def fhit (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e _ ih => Bool.rec (motive := fun _ => List Nat) ih (e :: ih) (hit f e)) m
def clq3 (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih =>
    List.rec (motive := fun _ => Bool) false (fun _ t1 _ =>
      List.rec (motive := fun _ => Bool) false (fun _ _ _ => Bool.rec (motive := fun _ => Bool) ih true (anyE (fhit f t))) t1) t) m
def clq4 (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih =>
    List.rec (motive := fun _ => Bool) false (fun _ t1 _ =>
      List.rec (motive := fun _ => Bool) false (fun _ t2 _ =>
        List.rec (motive := fun _ => Bool) false (fun _ _ _ => Bool.rec (motive := fun _ => Bool) ih true (clq3 (fhit f t))) t2) t1) t) m
def clq5 (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih =>
    List.rec (motive := fun _ => Bool) false (fun _ t1 _ =>
      List.rec (motive := fun _ => Bool) false (fun _ t2 _ =>
        List.rec (motive := fun _ => Bool) false (fun _ t3 _ =>
          List.rec (motive := fun _ => Bool) false (fun _ _ _ => Bool.rec (motive := fun _ => Bool) ih true (clq4 (fhit f t))) t3) t2) t1) t) m
def clq6 (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih =>
    List.rec (motive := fun _ => Bool) false (fun _ t1 _ =>
      List.rec (motive := fun _ => Bool) false (fun _ t2 _ =>
        List.rec (motive := fun _ => Bool) false (fun _ t3 _ =>
          List.rec (motive := fun _ => Bool) false (fun _ t4 _ =>
            List.rec (motive := fun _ => Bool) false (fun _ _ _ => Bool.rec (motive := fun _ => Bool) ih true (clq5 (fhit f t))) t4) t3) t2) t1) t) m
def isNilN (xs : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) xs
def isLenLe1N (xs : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun _ t _ => isNilN t) xs
def isLenLe2N (xs : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun _ t _ => isLenLe1N t) xs
def starCmNGo (cs : List Cm) : Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun _ => true)
    (fun c _ ih s => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih true) (isLenLe1N c.b)) (ih true) (isLenLe1N c.a))
        false s)
      (ih s) (isNilN c.b)) cs
def joinRN (k : List Cm → Nat) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Nat :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Nat) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Nat) (ih (app c.b S) (app c.a O) R) 0 (hits f c.b)) (hits f c.a)) cs
def bipRN (m : List Nat) : List Cm → Nat :=
  List.rec (motive := fun _ => List Cm → Nat) (fun cs => Bool.rec (motive := fun _ => Nat) 2 1 (starCmNGo cs false))
    (fun f _ ih cs => joinRN ih f cs [f] [] []) m
def rectUW (d : Bool) (o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (fun u => Bool.rec (motive := fun _ => Bool)
      ((fun f => Bool.rec (motive := fun _ => Bool) (ih (f :: m)) true (hits f m)) (Nat.add u AA))
      (ih m) (Nat.beq u 0)) (Nat.land (spW d w) o)) v
def flkListW (d : Bool) (o : Nat) (v : List W) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ ih => (fun u0 =>
      Bool.rec (motive := fun _ => List Nat) (Nat.add u0 AA :: ih)
        (Bool.rec (motive := fun _ => List Nat) ih
          ((fun u1 => Bool.rec (motive := fun _ => List Nat) (Nat.add u1 AA :: ih) ih (Nat.beq u1 0)) (Nat.land w.spN o)) d)
        (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def mkX (d : Bool) (_l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, w.p, w.q, Nat.land (spW d w) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def rm1 (x : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def kids (f : Nat → List W → Bool) (g e n z x y a c' : Nat) (oa oc : Bool) (r0 : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false
      ((fun za =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false (child f g (rm1 a r0) (Nat.sub z y)) oa)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) false (child f g (fun h => h r0) (Nat.sub za y)) (Nat.ble (Nat.succ (Nat.succ n)) e))
              true
              (Bool.rec (motive := fun _ => Bool) false (child f g (rm1 a r0) (Nat.sub z y)) oa))
            true
            (Bool.rec (motive := fun _ => Bool) false (rm1 c' r0 (f za)) oc))
          (Nat.beq (Nat.land za g) g))
        (Nat.sub z x))
      (Nat.ble (Nat.succ n) e))
    true
    (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (rm a c' r0 (f z)) oc) oa)
def midR (nr : Nat) (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (oa oc : Bool) (s p q x y : Nat) : Bool :=
  (fun w => (fun z0 => (fun zb =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          ((fun pq => ins ⟨s, x, y, w, nr, p, q, Nat.xor p pq, Nat.xor q pq⟩ v (kids f g e n z0 a.c c.c a.s c.s oa oc)) (Nat.land p q))
          false (Nat.beq s m))
        false (Nat.beq s 0))
      (Nat.beq (Nat.land zb g) g))
    (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (Nat.sub (Nat.sub z0 a.c) c.c) (Nat.sub z0 a.c) oc) (Bool.rec (motive := fun _ => Nat) (Nat.sub z0 c.c) z0 oc) oa))
    (Nat.sub (Nat.add z (Nat.land a.c c.c)) w))
    (Nat.lor x y)
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (oa oc : Bool) (s p q x y : Nat) : Bool :=
  midR 0 f m g e n z v a c oa oc s p q x y
def oaF (u s' : Nat) : Bool := Bool.rec (motive := fun _ => Bool) (Nat.beq (Nat.land u s') u) true (Nat.beq u 0)
def oaT (u q' : Nat) : Bool := Bool.rec (motive := fun _ => Bool) (Nat.beq (Nat.land u q') 0) true (Nat.beq u 0)
def f0 (h : W → W → Bool → Bool → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (oa oc : Bool) (s p q x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (h a c true true s p q x y) oc) oa
def f1 (h : W → W → Bool → Bool → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (oa oc : Bool) (s p q x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (h a c false true s p q x y) oc) (h a c true oc s p q x y) oa
def f2 (h : W → W → Bool → Bool → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (oa oc : Bool) (s p q x y : Nat) : Bool := h a c oa oc s p q x y
def pair (h : W → W → Bool → Bool → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s p q u => X.rec (motive := fun _ => Bool) (fun c s' p' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (oaT u q') (oaT u' q) (Nat.lor s s') (Nat.lor p p') (Nat.lor q q') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (oaF u p') (oaF u' p) (Nat.land s s') (Nat.land p p') (Nat.land q q') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a _ ih => Bool.rec (motive := fun _ => Bool) ih (scan (fun c => Bool.rec (motive := fun _ => Bool) (h a c) false (Nat.beq c.s q)) xs) (Nat.beq a.s q)) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a _ ih => Bool.rec (motive := fun _ => Bool) ih
      (List.rec (motive := fun _ => Bool) false (fun c _ jh => Bool.rec (motive := fun _ => Bool) jh (h a c) (Nat.beq c.s q')) xs)
      (Nat.beq a.s q)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def covTwGoW (l : Nat) (v : List W) : Nat → Nat → (Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → (Nat → Nat → Bool) → Bool)
    (fun a b k => k a (Nat.xor l b))
    (fun w _ ih a b k => ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def pos (t : Nat) : Bool := match t with | 0 => false | _+1 => true
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wstW d l v) v))
  (mid f m g e (Nat.pred n) z v)
def frz (v : List W) : List W :=
  List.rec (motive := fun _ => List W) [] (fun w _ ih => ⟨w.s, w.a, w.b, w.c, 3, w.p, w.q, w.sp0, w.spN⟩ :: ih) v
def max0 (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Bool.rec (motive := fun _ => Nat) ih (Bool.rec (motive := fun _ => Nat) w.s ih (Nat.ble w.s ih)) (Nat.beq w.r 0)) v
def midO (thr : Nat) (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (oa oc : Bool) (s p q x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (mid f m g e n z v a c oa oc s p q x y) false (Nat.ble s thr)
def nodeO (thr : Nat) (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wstW d l v) v))
  (midO thr f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := match t with | 0 => false | n+1 => h n
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (F 0)
            (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (F 0) false (clq6 (flkListW d (wstW d l v) v))) (Nat.ble 6 n))
            (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e))
          (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (F 0) false (clq5 (flkListW d (wstW d l v) v))) (Nat.ble 5 n))
          (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e))
        (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (F 0) false (clq4 (flkListW d (wstW d l v) v))) (Nat.ble 4 n))
        (Nat.beq (Nat.succ (Nat.succ n)) e))
      ((fun m => Bool.rec (motive := fun _ => Bool)
        ((fun r => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (Nat.beq r 1)) false (Nat.beq r 0)) (bipRN m []))
        (F 0) (isLenLe2N m)) (flkListW d (wstW d l v) v))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rectUW d (wstW d l v) v [])) (Nat.beq n e)) v.length
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twiceGo_bit (d : Bool) (l i : ℕ) (v : List W) :
    ∀ a b, (twiceGo d l v a b).testBit i = false →
      b.testBit i = false ∧
      (∀ w ∈ v, ¬ (a.testBit i = true ∧ (sp d l w.s).testBit i = true)) ∧
      v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => intro a b h; exact ⟨h, by simp, by simp⟩
  | cons w v ih =>
    intro a b h
    change (twiceGo d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i = false at h
    obtain ⟨hb, ha, hp⟩ := ih _ _ h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hb
    refine ⟨hb.1, ?_, List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, hp⟩⟩
    · intro x hx ⟨hax, hsx⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rcases hb.2 with h1 | h1 <;> simp_all
      · exact ha x hx ⟨by simp [no, hax], hsx⟩
    · exact ha w' hw' ⟨by simp [no, h1], h2⟩
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
  (twiceGo_bit d l i v 0 0 h).2.2
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
lemma flag2_pol {r : List W} {S : Finset ℕ} {d : Bool} {l : ℕ} (hr : Rep r S) {w : W} (hw : w ∈ r) :
    ∃ u p, flag2 d l (wst d l r) w = u + AA ∧
      (∀ i, u.testBit i = true → l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = p) := by
  cases d
  · refine ⟨Nat.land (sp false l w.s) (wst false l r), true, rfl, fun i hi => ?_⟩
    obtain ⟨q1, q2⟩ := uq_of hr hw (d := false) hi
    refine ⟨q1, q2, ?_⟩
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    have hs := hi.1.2; revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  · change ∃ u p, (Bool.rec (motive := fun _ => ℕ) (flag false l (wst true l r) w) (flag true l (wst true l r) w)
        (Nat.beq (Nat.land (sp false l w.s) (wst true l r)) 0) : ℕ) = u + AA ∧ _
    cases h0 : Nat.beq (Nat.land (sp false l w.s) (wst true l r)) 0
    · refine ⟨Nat.land (sp false l w.s) (wst true l r), true, rfl, fun i hi => ?_⟩
      have hi2 := hi
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
      obtain ⟨q1, q2⟩ := uq_of hr hw (d := true) (by
        simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]
        exact ⟨⟨hi2.1.1, sepb_weak _ hi2.1.2⟩, hi2.2⟩)
      refine ⟨q1, q2, ?_⟩
      have hs := hi2.1.2; revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
    · refine ⟨Nat.land (sp true l w.s) (wst true l r), false, rfl, fun i hi => ?_⟩
      obtain ⟨q1, q2⟩ := uq_of hr hw (d := true) hi
      refine ⟨q1, q2, ?_⟩
      have hz : Nat.land (sp false l w.s) (wst true l r) = 0 := Nat.eq_of_beq_eq_true h0
      by_contra hwt
      have hwt' : w.s.testBit i = true := by cases h : w.s.testBit i <;> simp_all
      have hi2 := hi
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
      have hsp : (Nat.land (sp false l w.s) (wst true l r)).testBit i = true := by
        simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]
        refine ⟨⟨hi2.1.1, ?_⟩, hi2.2⟩
        have hs := hi2.1.2; revert hs; simp only [sepb, cond_true, cond_false, hwt']; cases w.s.testBit (NN + i) <;> simp
      rw [hz] at hsp; simp at hsp
def segsX : List (ℕ × ℕ) := [(127,129), (129,133), (133,135), (135,137), (137,139), (139,141), (141,144), (144,148), (148,150), (150,152), (152,154), (154,166), (166,168), (168,171), (171,174), (174,177), (177,179), (179,181), (181,184), (184,187), (187,189), (189,192), (192,194), (194,197), (197,200), (200,203), (203,205), (205,216), (216,218), (218,220), (220,222), (222,234), (234,236), (236,238), (238,241), (241,244), (244,246), (246,249), (249,251), (251,254), (254,257), (257,260), (260,262), (262,273), (273,275), (275,278), (278,280), (280,283), (283,285), (285,296), (296,298), (298,309), (309,311), (311,314), (314,325), (325,328), (328,330), (330,341), (341,352)]
def segsY : List (ℕ × ℕ) := [(352,365), (365,369), (369,383), (383,387), (387,390), (390,404), (404,408), (408,411), (411,425), (425,428), (428,432), (432,437), (437,439), (439,443), (443,447), (447,461), (461,465), (465,469), (469,474), (474,476), (476,490), (490,494), (494,498), (498,503), (503,505), (505,509), (509,514), (514,516), (516,530), (530,533), (533,537), (537,541), (541,551)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
lemma hit_symm (a b : ℕ) : hit a b = hit b a := by
  have h1 : Nat.land (Nat.land a HX) b = Nat.land (Nat.land b HX) a := by
    apply Nat.eq_of_testBit_eq; intro i; simp only [nl, Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> cases HX.testBit i <;> rfl
  have h2 : Nat.land a b = Nat.land b a := Nat.and_comm a b
  simp only [hit, h1, h2]
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  have hfx : Nat.land (Nat.land f HX) e = Nat.land (Nat.land f e) HX := by
    apply Nat.eq_of_testBit_eq; intro i; simp only [nl, Nat.testBit_and]; cases f.testBit i <;> cases e.testBit i <;> cases HX.testBit i <;> rfl
  simp only [hit, hfx, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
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
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l : ℕ) (w : W) : Prop where
  ep : w.p = Nat.land w.s l
  eq : w.q = Nat.land (Nat.shiftRight w.s NN) l
  es0 : w.sp0 = sp false l w.s
  esN : w.spN = Nat.xor w.q (Nat.land w.p w.q)
lemma mkWC_spok (l s a b c r : ℕ) : SpOk l (mkWC l s a b c r) := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  apply Nat.eq_of_testBit_eq; intro i
  simp only [mkWC, sp_bit, nl, nx, nsr, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
  cases l.testBit i
  · simp
  · simp only [Bool.and_true, Bool.true_and, sepb, Bool.cond_false]
    cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma spW_eq {l : ℕ} {w : W} (h : SpOk l w) (d : Bool) : spW d w = sp d l w.s := by
  cases d
  · exact h.es0
  · apply Nat.eq_of_testBit_eq; intro i
    have he0 := congrArg (fun n => n.testBit i) h.es0
    have heN := congrArg (fun n => n.testBit i) h.esN
    have hep := congrArg (fun n => n.testBit i) h.ep
    have heq := congrArg (fun n => n.testBit i) h.eq
    change (w.sp0 ||| w.spN).testBit i = (sp true l w.s).testBit i
    simp only [Nat.testBit_or, he0, heN, hep, heq, sp_bit, nl, nx, nsr, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
    cases l.testBit i
    · simp
    · simp only [Bool.and_true, Bool.true_and, sepb, Bool.cond_false, Bool.cond_true]
      cases w.s.testBit i <;> cases w.s.testBit (NN + i) <;> rfl
lemma spN_eq {l m : ℕ} {w : W} (hlm : ∀ i, l.testBit i = true → m.testBit i = true ∧ m.testBit (NN + i) = true) (h : SpOk l w) :
    w.spN = sp false l (w.s ^^^ m) := by
  rw [h.esN, h.ep, h.eq]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [nl, nx, nsr, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, sp_bit]
  cases hli : l.testBit i
  · simp
  · obtain ⟨hm1, hm2⟩ := hlm i hli
    simp only [hli, Bool.true_and, Bool.and_true, sepb, Bool.cond_false, Nat.testBit_xor, hm1, hm2]
    cases w.s.testBit i <;> cases w.s.testBit (NN + i) <;> rfl
lemma twiceGoW_eq {d : Bool} {l : ℕ} {v : List W} (hv : ∀ w ∈ v, SpOk l w) :
    ∀ a b, twiceGoW d v a b = twiceGo d l v a b := by
  induction v with
  | nil => intro a b; rfl
  | cons w v ih =>
    intro a b
    change twiceGoW d v (Nat.lor a (spW d w)) (Nat.lor b (Nat.land a (spW d w))) = twiceGo d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))
    rw [spW_eq (hv w (by simp)), ih (fun u hu => hv u (by simp [hu]))]
lemma wstW_eq {d : Bool} {l : ℕ} {v : List W} (hv : ∀ w ∈ v, SpOk l w) : wstW d l v = wst d l v := by
  unfold wstW wst twice; rw [twiceGoW_eq hv]

structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  spok : ∀ w ∈ v, SpOk l w
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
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
lemma rm1_eq (x : ℕ) (v : List W) : ∀ h, rm1 x v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (rm1 x v (fun r => h (w :: r))) (rm1 x v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> simp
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
      simp only [Bool.not_false, if_true]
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
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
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
def opWR (nr : ℕ) (d : Bool) (a c : W) : W :=
  bif d then
    (fun p q => (fun pq => ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), nr, p, q, Nat.xor p pq, Nat.xor q pq⟩) (Nat.land p q)) (Nat.lor a.p c.p) (Nat.lor a.q c.q)
  else
    (fun p q => (fun pq => ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), nr, p, q, Nat.xor p pq, Nat.xor q pq⟩) (Nat.land p q)) (Nat.land a.p c.p) (Nat.land a.q c.q)
def opW (d : Bool) (a c : W) : W := opWR 0 d a c
lemma opWR_s (nr : ℕ) (d : Bool) (a c : W) : (opWR nr d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opWR_r (nr : ℕ) (d : Bool) (a c : W) : (opWR nr d a c).r = nr := by cases d <;> rfl
lemma opWR_c (nr : ℕ) (d : Bool) (a c : W) : (opWR nr d a c).c = (opW d a c).c := by cases d <;> rfl
lemma opW_spok {l : ℕ} {a c : W} (d : Bool) (ha : SpOk l a) (hc : SpOk l c) : SpOk l (opW d a c) := by
  have ep : (opW d a c).p = Nat.land (opW d a c).s l := by
    cases d <;> (apply Nat.eq_of_testBit_eq; intro i; simp only [opW, opWR, Bool.cond_false, Bool.cond_true, nl, no, Nat.testBit_and, Nat.testBit_or, ha.ep, hc.ep]; cases a.s.testBit i <;> cases c.s.testBit i <;> cases l.testBit i <;> rfl)
  have eq : (opW d a c).q = Nat.land (Nat.shiftRight (opW d a c).s NN) l := by
    cases d <;> (apply Nat.eq_of_testBit_eq; intro i; simp only [opW, opWR, Bool.cond_false, Bool.cond_true, nl, no, nsr, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, ha.eq, hc.eq]; cases a.s.testBit (NN + i) <;> cases c.s.testBit (NN + i) <;> cases l.testBit i <;> rfl)
  refine ⟨ep, eq, ?_, by cases d <;> rfl⟩
  have hsp : (opW d a c).sp0 = Nat.xor (opW d a c).p (Nat.land (opW d a c).p (opW d a c).q) := by cases d <;> rfl
  rw [hsp, ep, eq]; apply Nat.eq_of_testBit_eq; intro i
  simp only [nl, nx, nsr, sp_bit, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
  cases l.testBit i
  · simp
  · simp only [Bool.and_true, Bool.true_and, sepb, Bool.cond_false]
    cases (opW d a c).s.testBit i <;> cases (opW d a c).s.testBit (NN + i) <;> rfl
lemma opWR_spok {l : ℕ} {a c : W} (nr : ℕ) (d : Bool) (ha : SpOk l a) (hc : SpOk l c) : SpOk l (opWR nr d a c) := by
  have h := opW_spok d ha hc; cases d <;> exact ⟨h.ep, h.eq, h.es0, h.esN⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := opWR_s 0 d a c
lemma opWR_ok {P : List ℕ} {a c : W} (nr : ℕ) (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opWR nr d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opWR_s nr, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opWR_s nr, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opWR_s nr, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opWR_s nr, and_op]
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
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, w.p, w.q, Nat.land (sp d l w.s) o⟩
lemma mkX_eq_of {d : Bool} {l o : ℕ} {v : List W} (hv : ∀ w ∈ v, SpOk l w) :
    mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w t ih =>
    change ⟨w, w.s, w.p, w.q, Nat.land (spW d w) o⟩ :: mkX d l o t = mkx d l o w :: t.map (mkx d l o)
    rw [ih (fun u hu => hv u (by simp [hu])), spW_eq (hv w (by simp))]; rfl
lemma mkX_eq {d : Bool} {l : ℕ} {v : List W} (hv : ∀ w ∈ v, SpOk l w) :
    mkX d l (wstW d l v) v = v.map (mkx d l (wst d l v)) := by
  rw [wstW_eq hv]; exact mkX_eq_of hv
lemma flag2_spN {l o : ℕ} {w : W} (hw : SpOk l w) (h0 : Nat.beq (Nat.land w.sp0 o) 0 = true) :
    Nat.add (Nat.land w.spN o) AA = flag2 true l o w := by
  have he0 : Nat.land (sp false l w.s) o = 0 := by rw [← hw.es0]; exact Nat.eq_of_beq_eq_true h0
  unfold flag2; dsimp only; rw [he0, Nat.beq_refl]; dsimp only; unfold flag
  congr 1; rw [← spW_eq hw true]
  apply Nat.eq_of_testBit_eq; intro i
  have b0 := congrArg (fun n => n.testBit i) he0; rw [← hw.es0] at b0
  simp only [spW, nl, no, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at b0 ⊢
  cases hb0 : w.sp0.testBit i <;> cases hb1 : w.spN.testBit i <;> cases ho : o.testBit i <;> simp_all
lemma flkListW_eq {d : Bool} {l o : ℕ} {v : List W} (hv : ∀ w ∈ v, SpOk l w) :
    flkListW d o v = (v.filter (fun w => !Nat.beq (Nat.land w.sp0 o) 0 || (d && !Nat.beq (Nat.land w.spN o) 0))).map (fun w => flag2 d l o w) := by
  induction v with
  | nil => rfl
  | cons w v ih =>
    have hw := hv w (by simp)
    have ih' := ih (fun u hu => hv u (by simp [hu]))
    change Bool.rec (motive := fun _ => List Nat) (Nat.add (Nat.land w.sp0 o) AA :: flkListW d o v)
      (Bool.rec (motive := fun _ => List Nat) (flkListW d o v)
        (Bool.rec (motive := fun _ => List Nat) (Nat.add (Nat.land w.spN o) AA :: flkListW d o v) (flkListW d o v) (Nat.beq (Nat.land w.spN o) 0)) d)
      (Nat.beq (Nat.land w.sp0 o) 0) = _
    rw [ih']
    cases h0 : Nat.beq (Nat.land w.sp0 o) 0 with
    | false =>
      simp only [List.filter_cons, h0, Bool.not_false, Bool.true_or, Bool.cond_true, List.map_cons]
      congr 1; dsimp only; unfold flag2; dsimp only; rw [← hw.es0, h0]; cases d <;> rfl
    | true =>
      cases d with
      | false => simp only [List.filter_cons, h0, Bool.not_true, Bool.false_and, Bool.or_self, Bool.cond_false]; rfl
      | true =>
        cases h1 : Nat.beq (Nat.land w.spN o) 0 with
        | true => simp only [List.filter_cons, h0, h1, Bool.not_true, Bool.and_false, Bool.or_self, Bool.cond_false]; rfl
        | false =>
          simp only [List.filter_cons, h0, h1, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_or, Bool.cond_true, List.map_cons]
          congr 1; exact flag2_spN hw h0
lemma rectUW_false {d : Bool} {l o : ℕ} {v : List W} {m : List ℕ} (hv : ∀ w ∈ v, SpOk l w)
    (hr : v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false))
    (hm : ∀ f ∈ m, ∀ w ∈ v, hit f (flag d l o w) = false) :
    rectUW d o v m = false := by
  induction v generalizing m with
  | nil => rfl
  | cons w v ih =>
    rw [List.pairwise_cons] at hr
    have hw := hv w (by simp)
    have hv' : ∀ u ∈ v, SpOk l u := fun u hu => hv u (by simp [hu])
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (rectUW d o v (Nat.add (Nat.land (spW d w) o) AA :: m)) true (hits (Nat.add (Nat.land (spW d w) o) AA) m))
      (rectUW d o v m) (Nat.beq (Nat.land (spW d w) o) 0) = false
    cases hu : Nat.beq (Nat.land (spW d w) o) 0 with
    | true => exact ih hv' hr.2 (fun f hf u hu' => hm f hf u (by simp [hu']))
    | false =>
      have ef : Nat.add (Nat.land (spW d w) o) AA = flag d l o w := by rw [spW_eq hw]; rfl
      rw [ef, hits_false (fun f hf => by rw [hit_symm]; exact hm f hf w (by simp))]
      exact ih hv' hr.2 (fun f hf u hu' => by
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · rw [hit_symm]; exact hr.1 u hu'
        · exact hm f hf u (by simp [hu']))
lemma hits_trueK {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  induction m with
  | nil => simp [hits] at h
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = true at h
    cases h1 : hit f e with
    | true => exact ⟨e, by simp, h1⟩
    | false => rw [h1] at h; obtain ⟨x, hx, hh⟩ := ih h; exact ⟨x, by simp [hx], hh⟩
lemma isNilN_false {xs : List ℕ} (h : isNilN xs = false) : xs ≠ [] := by cases xs <;> simp [isNilN] at h ⊢
lemma isLenLe1N_false {xs : List ℕ} (h : isLenLe1N xs = false) : 2 ≤ xs.length := by
  rcases xs with _ | ⟨_, _ | _⟩ <;> simp [isLenLe1N, isNilN] at h ⊢
lemma app_eq (x y : List ℕ) : app x y = x ++ y := by
  induction x with | nil => rfl | cons a r ih => change a :: app r y = a :: (r ++ y); rw [ih]
def CmWOk (F0 : W → ℕ) (col : ℕ → ℕ) (c : Cm) (A B : List W) : Prop :=
  c.a = A.map F0 ∧ c.b = B.map F0 ∧
  (∃ κ : ℕ, κ ≤ 1 ∧ (∀ u ∈ A, col u.s = κ) ∧ (∀ u ∈ B, col u.s = 1 - κ)) ∧
  (B = [] → A.length = 1) ∧
  (B ≠ [] → (∀ u ∈ A, ∃ v ∈ B, hit (F0 u) (F0 v) = true) ∧ (∀ v ∈ B, ∃ u ∈ A, hit (F0 u) (F0 v) = true))
def CmListOk (F0 : W → ℕ) (r : List W) (col : ℕ → ℕ) (cs : List Cm) : Prop :=
  ∃ ws : List (List W × List W),
    List.Forall₂ (fun c p => CmWOk F0 col c p.1 p.2) cs ws ∧
    (ws.flatMap (fun p => p.1 ++ p.2)).Nodup ∧
    (∀ w ∈ ws.flatMap (fun p => p.1 ++ p.2), w ∈ r)
lemma joinRN_spec {F0 : W → ℕ} {r : List W} {col : ℕ → ℕ} {w : W}
    (hwc : col w.s ≤ 1) (hwr : ∀ w' ∈ r, hit (F0 w) (F0 w') = true → col w.s ≠ col w'.s) :
    ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm) (A0 B0 : List W) (wsC wsQ : List (List W × List W)),
    List.Forall₂ (fun c p => CmWOk F0 col c p.1 p.2) cs wsC →
    List.Forall₂ (fun c p => CmWOk F0 col c p.1 p.2) Q wsQ →
    S = A0.map F0 → O = B0.map F0 →
    (∀ u ∈ A0, col u.s = col w.s) → (∀ u ∈ B0, col u.s = 1 - col w.s) →
    w ∈ A0 → (B0 = [] → A0 = [w]) →
    (B0 ≠ [] → (∀ u ∈ A0, ∃ v ∈ B0, hit (F0 u) (F0 v) = true) ∧ (∀ v ∈ B0, ∃ u ∈ A0, hit (F0 u) (F0 v) = true)) →
    (A0 ++ B0 ++ wsC.flatMap (fun p => p.1 ++ p.2) ++ wsQ.flatMap (fun p => p.1 ++ p.2)).Nodup →
    (∀ u ∈ A0 ++ B0, u ∈ w :: r) →
    (∀ u ∈ wsC.flatMap (fun p => p.1 ++ p.2), u ∈ r) →
    (∀ u ∈ wsQ.flatMap (fun p => p.1 ++ p.2), u ∈ r) →
    ∃ cs', CmListOk F0 (w :: r) col cs' ∧ ∀ k, joinRN k (F0 w) cs S O Q = k cs' := by
  classical
  intro cs; induction cs with
  | nil =>
    intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
    cases hcsW
    refine ⟨⟨S, O⟩ :: Q, ⟨(A0, B0) :: wsQ, List.Forall₂.cons ⟨hS, hO, ⟨col w.s, hwc, hAc, hBc⟩, fun h => by rw [hB0eq h]; rfl, hAB⟩ hqW, ?_, ?_⟩, fun k => rfl⟩
    · simpa [List.flatMap_cons, List.append_assoc] using hnd
    · intro u hu; simp only [List.flatMap_cons, List.mem_append] at hu
      rcases hu with (h | h) | h
      · exact hABr u (by simp [h])
      · exact hABr u (by simp [h])
      · exact List.mem_cons_of_mem _ (hQr u h)
  | cons c cs ih =>
    intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
    cases hcsW with
    | cons hc0 hcsW =>
      rename_i p0 wsC
      rcases p0 with ⟨Ca, Cb⟩
      obtain ⟨hca, hcb, ⟨κ, hκ, hκa, hκb⟩, hCb0, hCab⟩ := hc0
      have hCar : ∀ u ∈ Ca, u ∈ r := fun u hu => hCr u (by simp [List.flatMap_cons, hu])
      have hCbr : ∀ u ∈ Cb, u ∈ r := fun u hu => hCr u (by simp [List.flatMap_cons, hu])
      have hA_col : hits (F0 w) c.a = true → ∃ (k1 : ℕ), ∃ u0 ∈ Ca, hit (F0 w) (F0 u0) = true := by
        intro h; rw [hca] at h; obtain ⟨e, he, hhit⟩ := hits_trueK h
        obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 he
        exact ⟨col u0.s, u0, hu0, hhit⟩
      have hB_col : hits (F0 w) c.b = true → ∃ (k2 : ℕ), ∃ u0 ∈ Cb, hit (F0 w) (F0 u0) = true := by
        intro h; rw [hcb] at h; obtain ⟨e, he, hhit⟩ := hits_trueK h
        obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 he
        exact ⟨col u0.s, u0, hu0, hhit⟩
      have hstep : ∀ k, joinRN k (F0 w) (c :: cs) S O Q =
          Bool.rec (motive := fun _ => Nat)
            (Bool.rec (motive := fun _ => Nat) (joinRN k (F0 w) cs S O (c :: Q)) (joinRN k (F0 w) cs (app c.a S) (app c.b O) Q) (hits (F0 w) c.b))
            (Bool.rec (motive := fun _ => Nat) (joinRN k (F0 w) cs (app c.b S) (app c.a O) Q) 0 (hits (F0 w) c.b)) (hits (F0 w) c.a) := fun _ => rfl
      set rest := wsC.flatMap (fun p => p.1 ++ p.2) ++ wsQ.flatMap (fun p => p.1 ++ p.2)
      have hnd0 : (A0 ++ B0 ++ Ca ++ Cb ++ rest).Nodup := by simpa [rest, List.flatMap_cons, List.append_assoc] using hnd
      cases h1 : hits (F0 w) c.a with
      | true =>
        obtain ⟨k1, u0, hu0, hwu0⟩ := hA_col h1
        have hκne : col w.s ≠ κ := by have := hwr u0 (hCar u0 hu0) hwu0; rwa [hκa u0 hu0] at this
        cases h2 : hits (F0 w) c.b with
        | true =>
          obtain ⟨k2, u1, hu1, hwu1⟩ := hB_col h2
          have := hwr u1 (hCbr u1 hu1) hwu1; rw [hκb u1 hu1] at this; omega
        | false =>
          have hperm1 : (A0 ++ B0 ++ Ca ++ Cb ++ rest).Perm ((Cb ++ A0) ++ (Ca ++ B0) ++ rest) := by
            have p1 : (A0 ++ B0 ++ Ca ++ Cb).Perm ((Cb ++ A0) ++ (Ca ++ B0)) := by
              rw [List.perm_iff_count]; intro x; simp [List.count_append]; omega
            exact p1.append_right rest
          have hnd' : ((Cb ++ A0) ++ (Ca ++ B0) ++ wsC.flatMap (fun p => p.1 ++ p.2) ++ wsQ.flatMap (fun p => p.1 ++ p.2)).Nodup := by
            have := hperm1.nodup_iff.1 hnd0; simpa [rest, List.append_assoc] using this
          obtain ⟨cs', hok, heq⟩ := ih (app c.b S) (app c.a O) Q (Cb ++ A0) (Ca ++ B0) wsC wsQ hcsW hqW
            (by rw [app_eq, hcb, hS, List.map_append]) (by rw [app_eq, hca, hO, List.map_append])
            (fun u hu => by simp only [List.mem_append] at hu; rcases hu with hu | hu; have := hκb u hu; omega; exact hAc u hu)
            (fun u hu => by simp only [List.mem_append] at hu; rcases hu with hu | hu; have := hκa u hu; omega; exact hBc u hu)
            (by simp [hwA])
            (fun hnil => absurd (List.mem_append_left B0 hu0) (by rw [hnil]; simp))
            (fun _ => ⟨fun u hu => by
                simp only [List.mem_append] at hu
                rcases hu with hu | hu
                · obtain ⟨v, hv, hhv⟩ := (hCab (List.ne_nil_of_mem hu)).2 u hu
                  exact ⟨v, by simp [hv], by rwa [hit_symm]⟩
                · by_cases hB0 : B0 = []
                  · have huw : u = w := by rw [hB0eq hB0] at hu; simpa using hu
                    exact ⟨u0, by simp [hu0], huw ▸ hwu0⟩
                  · obtain ⟨v, hv, hhv⟩ := (hAB hB0).1 u hu; exact ⟨v, by simp [hv], hhv⟩,
              fun v hv => by
                simp only [List.mem_append] at hv
                rcases hv with hv | hv
                · by_cases hCb : Cb = []
                  · have hCa1 := hCb0 hCb
                    rcases Ca with _ | ⟨x, _ | _⟩
                    · simp at hCa1
                    · have hvx : v = x := by simpa using hv
                      have hu0x : u0 = x := by simpa using hu0
                      exact ⟨w, by simp [hwA], by rw [hvx, ← hu0x]; exact hwu0⟩
                    · simp at hCa1
                  · obtain ⟨u, hu, hhu⟩ := (hCab hCb).1 v hv
                    exact ⟨u, by simp [hu], by rwa [hit_symm]⟩
                · obtain ⟨u, hu, hhu⟩ := (hAB (List.ne_nil_of_mem hv)).2 v hv
                  exact ⟨u, by simp [hu], hhu⟩⟩)
            hnd'
            (fun u hu => by simp only [List.mem_append] at hu; rcases hu with (h | h) | (h | h); exact List.mem_cons_of_mem _ (hCbr u h); exact hABr u (by simp [h]); exact List.mem_cons_of_mem _ (hCar u h); exact hABr u (by simp [h]))
            (fun u hu => hCr u (by simp [List.flatMap_cons, hu])) hQr
          exact ⟨cs', hok, fun k => by rw [hstep, h1, h2]; exact heq k⟩
      | false =>
        cases h2 : hits (F0 w) c.b with
        | true =>
          obtain ⟨k2, u0, hu0, hwu0⟩ := hB_col h2
          have hCbne : Cb ≠ [] := List.ne_nil_of_mem hu0
          have hκeq : col w.s = κ := by have := hwr u0 (hCbr u0 hu0) hwu0; rw [hκb u0 hu0] at this; omega
          have hperm2 : (A0 ++ B0 ++ Ca ++ Cb ++ rest).Perm ((Ca ++ A0) ++ (Cb ++ B0) ++ rest) := by
            have p2 : (A0 ++ B0 ++ Ca ++ Cb).Perm ((Ca ++ A0) ++ (Cb ++ B0)) := by
              rw [List.perm_iff_count]; intro x; simp [List.count_append]; omega
            exact p2.append_right rest
          have hnd' : ((Ca ++ A0) ++ (Cb ++ B0) ++ wsC.flatMap (fun p => p.1 ++ p.2) ++ wsQ.flatMap (fun p => p.1 ++ p.2)).Nodup := by
            have := hperm2.nodup_iff.1 hnd0; simpa [rest, List.append_assoc] using this
          obtain ⟨cs', hok, heq⟩ := ih (app c.a S) (app c.b O) Q (Ca ++ A0) (Cb ++ B0) wsC wsQ hcsW hqW
            (by rw [app_eq, hca, hS, List.map_append]) (by rw [app_eq, hcb, hO, List.map_append])
            (fun u hu => by simp only [List.mem_append] at hu; rcases hu with hu | hu; have := hκa u hu; omega; exact hAc u hu)
            (fun u hu => by simp only [List.mem_append] at hu; rcases hu with hu | hu; have := hκb u hu; omega; exact hBc u hu)
            (by simp [hwA])
            (fun hnil => absurd (List.mem_append_left B0 hu0) (by rw [hnil]; simp))
            (fun _ => ⟨fun u hu => by
                simp only [List.mem_append] at hu
                rcases hu with hu | hu
                · obtain ⟨v, hv, hhv⟩ := (hCab hCbne).1 u hu; exact ⟨v, by simp [hv], hhv⟩
                · by_cases hB0 : B0 = []
                  · have huw : u = w := by rw [hB0eq hB0] at hu; simpa using hu
                    exact ⟨u0, by simp [hu0], huw ▸ hwu0⟩
                  · obtain ⟨v, hv, hhv⟩ := (hAB hB0).1 u hu; exact ⟨v, by simp [hv], hhv⟩,
              fun v hv => by
                simp only [List.mem_append] at hv
                rcases hv with hv | hv
                · obtain ⟨u, hu, hhu⟩ := (hCab hCbne).2 v hv; exact ⟨u, by simp [hu], hhu⟩
                · obtain ⟨u, hu, hhu⟩ := (hAB (List.ne_nil_of_mem hv)).2 v hv; exact ⟨u, by simp [hu], hhu⟩⟩)
            hnd'
            (fun u hu => by simp only [List.mem_append] at hu; rcases hu with (h | h) | (h | h); exact List.mem_cons_of_mem _ (hCar u h); exact hABr u (by simp [h]); exact List.mem_cons_of_mem _ (hCbr u h); exact hABr u (by simp [h]))
            (fun u hu => hCr u (by simp [List.flatMap_cons, hu])) hQr
          exact ⟨cs', hok, fun k => by rw [hstep, h1, h2]; exact heq k⟩
        | false =>
          have hperm3 : (A0 ++ B0 ++ Ca ++ Cb ++ rest).Perm (A0 ++ B0 ++ wsC.flatMap (fun p => p.1 ++ p.2) ++ (Ca ++ Cb) ++ wsQ.flatMap (fun p => p.1 ++ p.2)) := by
            rw [List.perm_iff_count]; intro x; simp [rest, List.count_append]; omega
          have hnd' : (A0 ++ B0 ++ wsC.flatMap (fun p => p.1 ++ p.2) ++ ((Ca, Cb) :: wsQ).flatMap (fun p => p.1 ++ p.2)).Nodup := by
            have := hperm3.nodup_iff.1 hnd0; simpa [List.flatMap_cons, List.append_assoc] using this
          obtain ⟨cs', hok, heq⟩ := ih S O (c :: Q) A0 B0 wsC ((Ca, Cb) :: wsQ) hcsW
            (List.Forall₂.cons ⟨hca, hcb, ⟨κ, hκ, hκa, hκb⟩, hCb0, hCab⟩ hqW)
            hS hO hAc hBc hwA hB0eq hAB hnd' hABr
            (fun u hu => hCr u (by simp [List.flatMap_cons, hu]))
            (fun u hu => by simp only [List.flatMap_cons, List.mem_append] at hu; rcases hu with (h | h) | h; exact hCar u h; exact hCbr u h; exact hQr u h)
          exact ⟨cs', hok, fun k => by rw [hstep, h1, h2]; exact heq k⟩
lemma bipRN_spec {F0 : W → ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm),
    (∀ w ∈ v, col w.s ≤ 1) → CmListOk F0 r col cs →
    (v ++ r).Nodup →
    (∀ w ∈ v, ∀ w' ∈ r, hit (F0 w) (F0 w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (F0 b) (F0 a) = true → col b.s ≠ col a.s) →
    ∃ cs', CmListOk F0 (v ++ r) col cs' ∧ bipRN (v.map F0) cs = (bif starCmNGo cs' false then 1 else 2) := by
  intro v; induction v with
  | nil => intro r cs _ hok _ _ _; exact ⟨cs, hok, by simp only [List.map_nil, bipRN]; cases starCmNGo cs false <;> rfl⟩
  | cons w v ih =>
    intro r cs h1 hok hnd h3 h4
    rw [List.pairwise_cons] at h4
    obtain ⟨ws, hcw, hwsnd, hwsr⟩ := hok
    have hnd_vr : w ∉ v ∧ w ∉ r ∧ (v ++ r).Nodup := by
      have h1' := List.nodup_cons.1 hnd
      exact ⟨fun hv => h1'.1 (List.mem_append_left r hv), fun hr => h1'.1 (List.mem_append_right v hr), h1'.2⟩
    have hw_not_ws : w ∉ ws.flatMap (fun p : List W × List W => p.1 ++ p.2) := fun h => hnd_vr.2.1 (hwsr w h)
    have hnd_j : ([w] ++ [] ++ ws.flatMap (fun p : List W × List W => p.1 ++ p.2) ++ ([] : List (List W × List W)).flatMap (fun p : List W × List W => p.1 ++ p.2)).Nodup := by
      simpa using List.nodup_cons.2 ⟨hw_not_ws, hwsnd⟩
    obtain ⟨cs1, hok1, heq1⟩ := joinRN_spec (F0 := F0) (r := r) (col := col) (w := w) (h1 w (by simp)) (h3 w (by simp))
      cs [F0 w] [] [] [w] [] ws [] hcw List.Forall₂.nil rfl rfl
      (by simp) (by simp) (by simp) (fun _ => rfl) (by simp) hnd_j (by simp) hwsr (by simp)
    have hnd2 : (v ++ (w :: r)).Nodup := (List.perm_middle (l₁ := v) (l₂ := r) (a := w)).symm.nodup_iff.1 hnd
    obtain ⟨cs2, hok2, heq2⟩ := ih (w :: r) cs1 (fun x hx => h1 x (by simp [hx])) hok1 hnd2
      (fun x hx w' hw' => by
        simp only [List.mem_cons] at hw'; rcases hw' with rfl | hw'
        · exact h4.1 x hx
        · exact h3 x (by simp [hx]) w' hw') h4.2
    obtain ⟨ws2, hcw2, hndws2, hmem2⟩ := hok2
    refine ⟨cs2, ⟨ws2, hcw2, hndws2, fun u hu => by
      have := hmem2 u hu; simp only [List.mem_append, List.mem_cons] at this ⊢
      rcases this with h | rfl | h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl rfl); exact Or.inr h⟩, ?_⟩
    change joinRN (bipRN (v.map F0)) (F0 w) cs [F0 w] [] [] = _
    rw [heq1, heq2]
lemma starCm_edge_avoid {F0 : W → ℕ} {col : ℕ → ℕ} {c : Cm} {A B : List W}
    (hok : CmWOk F0 col c A B) (hB : B ≠ []) (wa : W) (hnot : wa ∉ A ++ B) :
    ∃ p q : W, p ∈ A ++ B ∧ q ∈ A ++ B ∧ p ≠ q ∧ p ≠ wa ∧ q ≠ wa ∧ hit (F0 p) (F0 q) = true := by
  obtain ⟨_, _, ⟨κ, hκ, hκa, hκb⟩, _, hAB⟩ := hok
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil B hB
  obtain ⟨x, hx, hxy⟩ := (hAB hB).2 y hy
  have hne : x ≠ y := fun e => by have h1 := hκa x hx; have h2 := hκb y hy; rw [e] at h1; omega
  exact ⟨x, y, by simp [hx], by simp [hy], hne, fun e => hnot (by simp [e ▸ hx]), fun e => hnot (by simp [e ▸ hy]), hxy⟩
lemma starCm_edge_2x2 {F0 : W → ℕ} {col : ℕ → ℕ} {c : Cm} {A B : List W}
    (hok : CmWOk F0 col c A B) (hnd : (A ++ B).Nodup) (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length) (wa : W) :
    ∃ p q : W, p ∈ A ++ B ∧ q ∈ A ++ B ∧ p ≠ q ∧ p ≠ wa ∧ q ≠ wa ∧ hit (F0 p) (F0 q) = true := by
  obtain ⟨_, _, ⟨κ, hκ, hκa, hκb⟩, _, hAB⟩ := hok
  have hBne : B ≠ [] := by intro e; rw [e] at hB2; simp at hB2
  have hndA : A.Nodup := (List.nodup_append.1 hnd).1
  have hndB : B.Nodup := (List.nodup_append.1 hnd).2.1
  have hdisj : ∀ x ∈ A, x ∉ B := fun x hx hB => (List.nodup_append.1 hnd).2.2 x hx x hB rfl
  by_cases hwa : wa ∈ A
  · rcases A with _ | ⟨x1, _ | ⟨x2, At⟩⟩
    · simp at hA2
    · simp at hA2
    · have h12 : x1 ≠ x2 := fun e => (List.nodup_cons.1 hndA).1 (by simp [e])
      obtain ⟨x, hx, hxw⟩ : ∃ x ∈ x1 :: x2 :: At, x ≠ wa := by
        by_cases h : x1 = wa; exact ⟨x2, by simp, fun e => h12 (h.trans e.symm)⟩; exact ⟨x1, by simp, h⟩
      obtain ⟨y, hy, hxy⟩ := (hAB hBne).1 x hx
      exact ⟨x, y, List.mem_append_left _ hx, List.mem_append_right _ hy, fun e => hdisj x hx (e ▸ hy), hxw, fun e => hdisj wa hwa (e ▸ hy), hxy⟩
  · rcases B with _ | ⟨y1, _ | ⟨y2, Bt⟩⟩
    · simp at hB2
    · simp at hB2
    · have h12 : y1 ≠ y2 := fun e => (List.nodup_cons.1 hndB).1 (by simp [e])
      obtain ⟨y, hy, hyw⟩ : ∃ y ∈ y1 :: y2 :: Bt, y ≠ wa := by
        by_cases h : y1 = wa; exact ⟨y2, by simp, fun e => h12 (h.trans e.symm)⟩; exact ⟨y1, by simp, h⟩
      obtain ⟨x, hx, hxy⟩ := (hAB hBne).2 y hy
      exact ⟨x, y, List.mem_append_left _ hx, List.mem_append_right _ hy, fun e => hdisj x hx (e ▸ hy), fun e => hwa (e ▸ hx), hyw, hxy⟩
lemma starCmNGo_false {F0 : W → ℕ} {r : List W} {col : ℕ → ℕ} :
    ∀ (cs : List Cm) (ws : List (List W × List W)) (s : Bool) (wa : W),
    List.Forall₂ (fun c p => CmWOk F0 col c p.1 p.2) cs ws →
    (ws.flatMap (fun p => p.1 ++ p.2)).Nodup →
    (∀ w ∈ ws.flatMap (fun p => p.1 ++ p.2), w ∈ r) →
    (s = true → ∃ c0 A0 B0, CmWOk F0 col c0 A0 B0 ∧ B0 ≠ [] ∧ (∀ u ∈ A0 ++ B0, u ∈ r) ∧ (∀ u ∈ A0 ++ B0, u ∉ ws.flatMap (fun p => p.1 ++ p.2))) →
    starCmNGo cs s = false →
    ∃ p q : W, p ∈ r ∧ q ∈ r ∧ p ≠ q ∧ p ≠ wa ∧ q ≠ wa ∧ hit (F0 p) (F0 q) = true := by
  intro cs; induction cs with
  | nil => intro _ s _ _ _ _ _ h; simp [starCmNGo] at h
  | cons c cs ih =>
    intro ws s wa hcw hnd hr hs hst
    cases hcw with
    | cons hc0 hcsW =>
      rename_i p ws
      rcases p with ⟨A, B⟩
      rw [List.flatMap_cons] at hnd
      have hnd_sp := List.nodup_append.1 hnd
      have hABr : ∀ u ∈ A ++ B, u ∈ r := fun u hu => hr u (by rw [List.flatMap_cons]; exact List.mem_append_left _ hu)
      have hwsr : ∀ u ∈ ws.flatMap (fun p => p.1 ++ p.2), u ∈ r := fun u hu => hr u (by rw [List.flatMap_cons]; exact List.mem_append_right _ hu)
      have hdisjAB : ∀ u ∈ A ++ B, u ∉ ws.flatMap (fun p => p.1 ++ p.2) :=
        fun u hu hmem => hnd_sp.2.2 u hu u hmem rfl
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (starCmNGo cs true) (isLenLe1N c.b)) (starCmNGo cs true) (isLenLe1N c.a))
          false s)
        (starCmNGo cs s) (isNilN c.b) : Bool) = false at hst
      cases hnil : isNilN c.b with
      | true =>
        rw [hnil] at hst
        exact ih ws s wa hcsW hnd_sp.2.1 hwsr (fun hs1 => by
          obtain ⟨c0, A0, B0, h1, h2, h3, h4⟩ := hs hs1
          exact ⟨c0, A0, B0, h1, h2, h3, fun u hu hmem => h4 u hu (by rw [List.flatMap_cons]; exact List.mem_append_right _ hmem)⟩) hst
      | false =>
        have hBne : B ≠ [] := by intro e; have := isNilN_false hnil; rw [hc0.2.1, e] at this; exact this rfl
        rw [hnil] at hst
        cases s with
        | true =>
          obtain ⟨c0, A0, B0, h1, h2, h3, h4⟩ := hs rfl
          by_cases hwa0 : wa ∈ A0 ++ B0
          · have hwa1 : wa ∉ A ++ B := fun h => h4 wa hwa0 (by rw [List.flatMap_cons]; exact List.mem_append_left _ h)
            obtain ⟨p, q, hp, hq, hpq, hpw, hqw, hh⟩ := starCm_edge_avoid hc0 hBne wa hwa1
            exact ⟨p, q, hABr p hp, hABr q hq, hpq, hpw, hqw, hh⟩
          · obtain ⟨p, q, hp, hq, hpq, hpw, hqw, hh⟩ := starCm_edge_avoid h1 h2 wa hwa0
            exact ⟨p, q, h3 p hp, h3 q hq, hpq, hpw, hqw, hh⟩
        | false =>
          dsimp only at hst
          cases ha1 : isLenLe1N c.a with
          | true =>
            rw [ha1] at hst
            exact ih ws true wa hcsW hnd_sp.2.1 hwsr (fun _ => ⟨c, A, B, hc0, hBne, hABr, hdisjAB⟩) hst
          | false =>
            rw [ha1] at hst; dsimp only at hst
            cases hb1 : isLenLe1N c.b with
            | true =>
              rw [hb1] at hst
              exact ih ws true wa hcsW hnd_sp.2.1 hwsr (fun _ => ⟨c, A, B, hc0, hBne, hABr, hdisjAB⟩) hst
            | false =>
              have hA2 : 2 ≤ A.length := by have := isLenLe1N_false ha1; rw [hc0.1, List.length_map] at this; exact this
              have hB2 : 2 ≤ B.length := by have := isLenLe1N_false hb1; rw [hc0.2.1, List.length_map] at this; exact this
              obtain ⟨p, q, hp, hq, hpq, hpw, hqw, hh⟩ := starCm_edge_2x2 hc0 hnd_sp.1 hA2 hB2 wa
              exact ⟨p, q, hABr p hp, hABr q hq, hpq, hpw, hqw, hh⟩

lemma oaF_eq (u s' : ℕ) : oaF u s' = Nat.beq (Nat.xor (Nat.land u s') u) 0 := by
  unfold oaF; rw [bR]
  cases hu : Nat.beq u 0 with
  | true => have e := Nat.eq_of_beq_eq_true hu; subst e; simp [nl, nx]
  | false =>
    simp only [Bool.cond_false]
    cases h : Nat.beq (Nat.land u s') u with
    | true =>
      have e : u &&& s' = u := Nat.eq_of_beq_eq_true h
      symm; change Nat.beq ((u &&& s') ^^^ u) 0 = true; rw [e, Nat.xor_self]; rfl
    | false =>
      symm; apply Bool.eq_false_iff.2; intro h0
      have e0 : (u &&& s') ^^^ u = 0 := Nat.eq_of_beq_eq_true h0
      have eq1 : u &&& s' = u := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun n => n.testBit i) e0
        simp only [Nat.testBit_xor, Nat.zero_testBit] at this
        cases h1 : (u &&& s').testBit i <;> cases h2 : u.testBit i <;> simp_all
      rw [show Nat.land u s' = u from eq1, Nat.beq_refl] at h; simp at h
lemma oaT_eq (u q' : ℕ) : oaT u q' = Nat.beq (Nat.land u q') 0 := by
  unfold oaT; rw [bR]
  cases hu : Nat.beq u 0 with
  | true => have e := Nat.eq_of_beq_eq_true hu; subst e; simp [nl]
  | false => rfl
def modeF (n e : ℕ) : (W → W → Bool → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → Bool → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (hv : ∀ w ∈ v, SpOk l w) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq hv]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → Bool → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : Bool} {s p q x y : ℕ}
    (hf : modeF n e h a c da dc s p q x y = false) (h0 : ¬ n ≤ e → da = true ∧ dc = true) (h1 : ¬ n + 1 ≤ e → da = true ∨ dc = true) :
    h a c da dc s p q x y = false := by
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
      rcases this with rfl | rfl
      · exact hf
      · cases da <;> exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma land_sp_p {d : Bool} {l o : ℕ} {a c : W} (hc : SpOk l c) :
    Nat.land (Nat.land (sp d l a.s) o) c.p = Nat.land (Nat.land (sp d l a.s) o) c.s := by
  rw [hc.ep]; apply Nat.eq_of_testBit_eq; intro i
  simp only [nl, sp_bit, Nat.testBit_and]; cases l.testBit i <;> simp
lemma land_sp_q {d : Bool} {l o : ℕ} {a c : W} (hc : SpOk l c) :
    Nat.land (Nat.land (sp d l a.s) o) c.q = Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN) := by
  rw [hc.eq]; apply Nat.eq_of_testBit_eq; intro i
  simp only [nl, nsr, sp_bit, Nat.testBit_and]; cases l.testBit i <;> simp
lemma oaF_p {d : Bool} {l o : ℕ} {a c : W} (hc : SpOk l c) :
    oaF (Nat.land (sp d l a.s) o) c.p = oaF (Nat.land (sp d l a.s) o) c.s := by
  unfold oaF; rw [land_sp_p hc]
lemma oaT_q {d : Bool} {l o : ℕ} {a c : W} (hc : SpOk l c) :
    oaT (Nat.land (sp d l a.s) o) c.q = oaT (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN) := by
  unfold oaT; rw [land_sp_q hc]
lemma pair_false {h : W → W → Bool → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (ha : SpOk l a) (hc : SpOk l c)
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (Nat.beq (dfc d d' l o a c) 0) (Nat.beq (dfc d d' l o c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true, oaF_p hc, oaF_p ha, oaF_eq, oaF_eq] at h1; exact h1
    · rw [oaT_q hc, oaT_q ha, oaT_eq, oaT_eq] at hp; exact hp
lemma midR_false {nr : ℕ} {f : ℕ → List W → Bool} {m g e n z : ℕ} {v r0 : List W} {a c : W} {da dc : Bool} {d' : Bool}
    (h : midR nr f m g e n z v a c da dc (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b = false)
    (ho0 : (opW d' a c).s ≠ 0) (ho1 : (opW d' a c).s ≠ m)
    (hgb : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g = true)
    (hins : ∀ h', ins (opWR nr d' a c) v h' = h' r0) :
    kids f g e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s da dc r0 = false := by
  have hb0 : Nat.beq (opW d' a c).s 0 = false := Bool.eq_false_iff.2 fun h0 => ho0 (Nat.eq_of_beq_eq_true h0)
  have hb1 : Nat.beq (opW d' a c).s m = false := Bool.eq_false_iff.2 fun h1 => ho1 (Nat.eq_of_beq_eq_true h1)
  have heq : (⟨(opW d' a c).s, (opW d' a c).a, (opW d' a c).b, (opW d' a c).c, nr, (opW d' a c).p, (opW d' a c).q, Nat.xor (opW d' a c).p (Nat.land (opW d' a c).p (opW d' a c).q), Nat.xor (opW d' a c).q (Nat.land (opW d' a c).p (opW d' a c).q)⟩ : W) = opWR nr d' a c := by
    cases d' <;> rfl
  have hoc : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  have hzb : (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (Nat.sub (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) a.c) c.c) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) a.c) dc) (Bool.rec (motive := fun _ => Nat) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) c.c) (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) dc) da) =
      z + (a.c &&& c.c) - (opW d' a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c) := by
    cases da <;> cases dc <;> simp
  unfold midR at h; simp only [hoc, hzb, bR] at h
  have hgb' : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g = true := hgb
  rw [hgb'] at h; simp only [Bool.cond_true, hb0, hb1, Bool.cond_false] at h
  rw [heq, hins] at h; exact h
lemma kids_false {f : ℕ → List W → Bool} {g e n z x y a c : ℕ} {oa oc : Bool} {r0 : List W}
    (h : kids f g e n z x y a c oa oc r0 = false) :
    (oa = true → oc = true → rm a c r0 (f z) = false) ∧
    (oc = true → n + 1 ≤ e → Nat.beq (Nat.land (z - x) g) g = true → rm1 c r0 (f (z - x)) = false) ∧
    (oa = true → n + 1 ≤ e → child f g (rm1 a r0) (z - y) = false) ∧
    (n + 2 ≤ e → Nat.beq (Nat.land (z - x) g) g = true → child f g (fun h => h r0) (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases rm a c r0 (f z) <;> simp
  · intro h1 h2 hg; subst h1; rw [b1 h2] at h
    have hg' : Nat.beq (Nat.land (Nat.sub z x) g) g = true := hg
    rw [hg'] at h; revert h; simp only [Bool.cond_true]
    cases rm1 c r0 (f (Nat.sub z x)) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    cases hg' : Nat.beq (Nat.land (Nat.sub z x) g) g <;> rw [hg'] at h <;> revert h <;> simp only [Bool.cond_true, Bool.cond_false]
    · cases child f g (rm1 a r0) (Nat.sub z y) <;> simp
    · cases child f g (rm1 a r0) (Nat.sub z y) <;> simp
  · intro h2 hg; rw [b1 (by omega), b2 h2] at h
    have hg' : Nat.beq (Nat.land (Nat.sub z x) g) g = true := hg
    rw [hg'] at h; revert h; simp only [Bool.cond_true]
    cases child f g (fun h => h r0) (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma fhit_eq (F : W → ℕ) (f : ℕ) (t : List W) : fhit f (t.map F) = (t.filter (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (fhit f (t.map F)) (F x :: fhit f (t.map F)) (hit f (F x)) : List ℕ) = _
    rw [List.filter_cons]
    cases hit f (F x) <;> simp [ih]
lemma anyE_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 0)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : anyE (v.map F) = false := by
  refine anyE_false ?_
  rw [List.pairwise_map]
  refine hp.imp_of_mem fun {a b} ha hb h => ?_
  cases hh : hit (F a) (F b)
  · rfl
  · exfalso; have := h hh; have := hc a ha; have := hc b hb; omega
lemma clq_step {f_rec g : List ℕ → Bool} {c : ℕ}
    (hf0 : f_rec [] = false)
    (hfc : ∀ a t, f_rec (a :: t) = false ∨ f_rec (a :: t) = Bool.rec (motive := fun _ => Bool) (f_rec t) true (g (fhit a t)))
    (hg : ∀ {F : W → ℕ} {col : ℕ → ℕ} {v : List W}, (∀ w ∈ v, col w.s ≤ c) →
      v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s) → g (v.map F) = false)
    {F : W → ℕ} {col : ℕ → ℕ} : ∀ {v : List W}, (∀ w ∈ v, col w.s ≤ c + 1) →
    v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s) →
    f_rec (v.map F) = false := by
  intro v
  induction v with
  | nil => intros; exact hf0
  | cons w t ih =>
    intro hc hp
    rw [List.pairwise_cons] at hp
    rcases hfc (F w) (t.map F) with h0 | h1
    · exact h0
    · rw [List.map_cons, h1, bR, fhit_eq]
      have hsub : g ((t.filter (fun q => hit (F w) (F q))).map F) = false := by
        let col' : ℕ → ℕ := fun x => if col x < col w.s then col x else col x - 1
        refine hg (col := col') ?_ ?_
        · intro u hu; rw [List.mem_filter] at hu
          have h0 := hc w (by simp); have h1 := hc u (by simp [hu.1]); have h2 := hp.1 u hu.1 hu.2
          dsimp only [col']; split_ifs <;> omega
        · refine (hp.2.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab hh => ?_
          rw [List.mem_filter] at ha hb
          have h1 := hp.1 a ha.1 ha.2; have h2 := hp.1 b hb.1 hb.2; have h3 := hab hh
          dsimp only [col']; split_ifs <;> omega
      rw [hsub, Bool.cond_false]
      exact ih (fun u hu => hc u (by simp [hu])) hp.2
lemma clq3_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 1)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : clq3 (v.map F) = false :=
  clq_step (c := 0) rfl (fun a t => by cases t with | nil => left; rfl | cons b t => cases t with | nil => left; rfl | cons c t => right; rfl) (fun h1 h2 => anyE_col h1 h2) hc hp
lemma clq4_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 2)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : clq4 (v.map F) = false :=
  clq_step (c := 1) rfl (fun a t => by rcases t with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> [left; left; left; right] <;> rfl) (fun h1 h2 => clq3_col h1 h2) hc hp
lemma clq5_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 3)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : clq5 (v.map F) = false :=
  clq_step (c := 2) rfl (fun a t => by rcases t with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> [left; left; left; left; right] <;> rfl) (fun h1 h2 => clq4_col h1 h2) hc hp
lemma clq6_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 4)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : clq6 (v.map F) = false :=
  clq_step (c := 3) rfl (fun a t => by rcases t with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> [left; left; left; left; left; right] <;> rfl) (fun h1 h2 => clq5_col h1 h2) hc hp
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
lemma nk_ok_av {R : ℕ → ℕ} {m T k' t : ℕ} {S : Finset ℕ} (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t)
    (av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q) : NK R m T k' t S := by
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h; rcases h with h | h; exact Or.inl h; subst h
    rcases Nat.eq_zero_or_pos t with h | h; exact Or.inr h; exact Or.inl (by simp [pos', h])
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
    have m1 := phi_mem (g := op d a b) hp; have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; grind
      have h2' : q = b ∨ q ∈ U := by simp at hq; grind
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this; have c1 := h2 _ m1; have c2 := h2 _ m2; omega
  constructor
  · intro d a b S1 k0 hk' hb hl; by_contra hc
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
      · have : S.card = U.card + 2 := by rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl; by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by by_contra ha; rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1; rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this; have c1 := h2 _ m1; have c2 := h2 _ m2; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
def notW (l m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0, Nat.xor a.p l, Nat.xor a.q l, a.spN, a.sp0⟩
lemma notW_spok {l m : ℕ} {a : W} (hlm : ∀ i, l.testBit i = true → m.testBit i = true ∧ m.testBit (NN + i) = true) (ha : SpOk l a) :
    SpOk l (notW l m a) := by
  have ep : (notW l m a).p = Nat.land (notW l m a).s l := by
    change Nat.xor a.p l = Nat.land (a.s ^^^ m) l; rw [ha.ep]
    apply Nat.eq_of_testBit_eq; intro i; simp only [nl, nx, Nat.testBit_xor, Nat.testBit_and]
    cases hli : l.testBit i; · simp
    · simp [(hlm i hli).1]
  have eq : (notW l m a).q = Nat.land (Nat.shiftRight (notW l m a).s NN) l := by
    change Nat.xor a.q l = Nat.land (Nat.shiftRight (a.s ^^^ m) NN) l; rw [ha.eq]
    apply Nat.eq_of_testBit_eq; intro i; simp only [nl, nx, nsr, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
    cases hli : l.testBit i; · simp
    · simp [(hlm i hli).2]
  refine ⟨ep, eq, spN_eq hlm ha, ?_⟩
  change a.sp0 = Nat.xor (Nat.xor a.q l) (Nat.land (Nat.xor a.p l) (Nat.xor a.q l))
  rw [ha.es0, ha.ep, ha.eq]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [nl, nx, nsr, sp_bit, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
  cases l.testBit i
  · simp
  · simp only [Bool.and_true, Bool.true_and, sepb, Bool.cond_false]
    cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> rfl
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
lemma covTwGoW_eq {l : ℕ} {v : List W} (hv : ∀ w ∈ v, SpOk l w) :
    ∀ a b k, covTwGoW l v a b k = k (Nat.lor a (cov false l v)) (Nat.xor l (twiceGo false l v a b)) := by
  induction v with
  | nil => intro a b k; change k a (Nat.xor l b) = k (Nat.lor a 0) (Nat.xor l b); simp [no]
  | cons w v ih =>
    intro a b k
    have hw := (hv w (by simp)).es0
    change covTwGoW l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k = _
    rw [hw, ih (fun u hu => hv u (by simp [hu]))]; congr 1
    change Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v) = Nat.lor a (Nat.lor (sp false l w.s) (cov false l v))
    simp [no, Nat.or_assoc]
lemma covTwGoW_zero {l : ℕ} {v : List W} (hv : ∀ w ∈ v, SpOk l w) (k : ℕ → ℕ → Bool) :
    covTwGoW l v 0 0 k = k (cov false l v) (wst false l v) := by
  rw [covTwGoW_eq hv]; simp [no, wst, twice]
lemma nots0_ok_miss {R : ℕ → ℕ} {l m T k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hlg : ∀ i, l.testBit i = true → Lg NN m T i) (hsp : SpOk l a)
    (hrep : Rep v S) (hb : Un m a.s S S') (hl : Live R m T k' 0 S') :
    Nat.beq (Nat.land a.spN (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v)) = true := by
  have hlm : ∀ i, l.testBit i = true → m.testBit i = true ∧ m.testBit (NN + i) = true := fun i hi => ⟨(hlg i hi).1, (hlg i hi).2.1⟩
  rw [spN_eq hlm hsp, Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [nl, nx, Nat.testBit_and, Nat.testBit_xor]
  cases hli : l.testBit i
  · have hc0 : (cov false l v).testBit i = false := by
      cases hc : (cov false l v).testBit i; rfl
      obtain ⟨w, _, hw⟩ := (cov_bit false l i v).1 hc; rw [sp_bit, hli] at hw; simp at hw
    simp [hc0]
  · cases hc : (cov false l v).testBit i
    · simp only [Bool.bne_false, Bool.and_true]
      obtain ⟨m1, m2, t1, t2⟩ := hlg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      change sepb NN false w i = true at hs1
      have hw' := hb.sub.2 hw; simp only [Finset.mem_insert] at hw'
      rcases hw' with rfl | hwS
      · rw [sp_bit, hli, hs1]; rfl
      · obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hwS
        have hc1 : (cov false l v).testBit i = true := (cov_bit false l i v).2 ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
        rw [hc1] at hc; simp at hc
    · simp
lemma nots0_ok_rm {R : ℕ → ℕ} {l m T k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hlg : ∀ i, l.testBit i = true → Lg NN m T i) (hsp : SpOk l a)
    (hrep : Rep v S) (hb : Un m a.s S S') (hl : Live R m T k' 0 S') (ha : a ∈ v) (hna : a.s ∉ S') :
    Nat.beq (Nat.land a.sp0 (wst false l v)) 0 = true := by
  rw [hsp.es0, Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.zero_testBit]
  cases hu : (Nat.land (sp false l a.s) (wst false l v)).testBit i
  · rfl
  · exfalso
    obtain ⟨hli, hsep_a, huq⟩ := uq_of hrep ha hu
    obtain ⟨m1, m2, t1, t2⟩ := hlg i hli
    obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
    change sepb NN false w i = true at hs1
    have hw' := hb.sub.2 hw; simp only [Finset.mem_insert] at hw'
    rcases hw' with rfl | hwS
    · simp only [sepb, Bool.cond_false, Nat.testBit_xor, m1, m2] at hsep_a hs1
      cases h1 : a.s.testBit i <;> cases h2 : a.s.testBit (NN + i) <;> simp [h1, h2] at hsep_a hs1
    · exact absurd hs1 (by rw [huq w hwS (fun e => hna (e ▸ hw))]; simp)
lemma ins_mono {o : W} : ∀ {u : List W} {P1 P2 : List W → Bool},
    (∀ x, P1 x = true → P2 x = true) → ins o u P1 = true → ins o u P2 = true := by
  intro u; induction u with
  | nil => intro P1 P2 hi h; exact hi _ h
  | cons x t ihu =>
    intro P1 P2 hi h
    change (Bool.rec (motive := fun _ => Bool) (ins o t (fun r => P1 (x :: r)))
      (Bool.rec (motive := fun _ => Bool) (P1 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s) : Bool) = true at h
    change (Bool.rec (motive := fun _ => Bool) (ins o t (fun r => P2 (x :: r)))
      (Bool.rec (motive := fun _ => Bool) (P2 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s) : Bool) = true
    cases hble : Nat.ble x.s o.s with
    | false => rw [hble] at h; exact ihu (fun r hr => hi _ hr) h
    | true =>
      rw [hble] at h
      cases hbeq : Nat.beq o.s x.s with
      | true => rw [hbeq] at h; exact h
      | false => rw [hbeq] at h; exact hi _ h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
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
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hnd : (xs.map X.s).Nodup) (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have aux : ∀ ys, (ys.map X.s).Nodup → a ∈ ys →
      List.rec (motive := fun _ => Bool) false (fun u _ ih => Bool.rec (motive := fun _ => Bool) ih (scan (fun c => Bool.rec (motive := fun _ => Bool) (h u c) false (Nat.beq c.s q)) xs) (Nat.beq u.s q)) ys = false →
      scan (fun c => Bool.rec (motive := fun _ => Bool) (h a c) false (Nat.beq c.s q)) xs = false := by
    intro ys; induction ys with
    | nil => intro _ ha'; simp at ha'
    | cons u ys ih =>
      intro hnd' ha' hp'
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd'
      change Bool.rec (motive := fun _ => Bool) _ _ (Nat.beq u.s q) = false at hp'
      simp only [List.mem_cons] at ha'
      rcases ha' with rfl | ha'
      · rw [hq, Nat.beq_refl] at hp'; exact hp'
      · have hne : u.s ≠ q := fun e => hnd'.1 ⟨a, ha', hq.trans e.symm⟩
        rw [beq_f hne] at hp'; exact ih hnd'.2 ha' hp'
  have h2 := scan_false (aux xs hnd ha hp) c hc
  beta_reduce at h2; rw [bR, beq_f hcq, Bool.cond_false] at h2; exact h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hnd : (xs.map X.s).Nodup) (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have aux1 : ∀ ys, (ys.map X.s).Nodup → a ∈ ys →
      List.rec (motive := fun _ => Bool) false (fun u _ ih => Bool.rec (motive := fun _ => Bool) ih (List.rec (motive := fun _ => Bool) false (fun c _ jh => Bool.rec (motive := fun _ => Bool) jh (h u c) (Nat.beq c.s q')) xs) (Nat.beq u.s q)) ys = false →
      List.rec (motive := fun _ => Bool) false (fun c _ jh => Bool.rec (motive := fun _ => Bool) jh (h a c) (Nat.beq c.s q')) xs = false := by
    intro ys; induction ys with
    | nil => intro _ ha'; simp at ha'
    | cons u ys ih =>
      intro hnd' ha' hp'
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd'
      change Bool.rec (motive := fun _ => Bool) _ _ (Nat.beq u.s q) = false at hp'
      simp only [List.mem_cons] at ha'
      rcases ha' with rfl | ha'
      · rw [hq, Nat.beq_refl] at hp'; exact hp'
      · have hne : u.s ≠ q := fun e => hnd'.1 ⟨a, ha', hq.trans e.symm⟩
        rw [beq_f hne] at hp'; exact ih hnd'.2 ha' hp'
  have aux2 : ∀ ys, (ys.map X.s).Nodup → c ∈ ys →
      List.rec (motive := fun _ => Bool) false (fun u _ jh => Bool.rec (motive := fun _ => Bool) jh (h a u) (Nat.beq u.s q')) ys = false → h a c = false := by
    intro ys; induction ys with
    | nil => intro _ hc'; simp at hc'
    | cons u ys ih =>
      intro hnd' hc' hp'
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd'
      change Bool.rec (motive := fun _ => Bool) _ _ (Nat.beq u.s q') = false at hp'
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · rw [hcq, Nat.beq_refl] at hp'; exact hp'
      · have hne : u.s ≠ q' := fun e => hnd'.1 ⟨c, hc', hcq.trans e.symm⟩
        rw [beq_f hne] at hp'; exact ih hnd'.2 hc' hp'
  exact aux2 xs hnd hc (aux1 xs hnd ha hp)
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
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
  have : Std.Symm (fun a c : V_meta_96977__k14.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma frz_map_s (v : List W) : (frz v).map W.s = v.map W.s := by
  induction v with
  | nil => rfl
  | cons w v ih => change w.s :: (frz v).map W.s = _; rw [ih]; rfl
lemma frz_len (v : List W) : (frz v).length = v.length := by
  have := congrArg List.length (frz_map_s v); simpa using this
lemma frz_mem {v : List W} {w : W} (hw : w ∈ frz v) : ∃ w0 ∈ v, w = ⟨w0.s, w0.a, w0.b, w0.c, 3, w0.p, w0.q, w0.sp0, w0.spN⟩ := by
  induction v with
  | nil => simp [frz] at hw
  | cons u v ih =>
    change w ∈ (⟨u.s, u.a, u.b, u.c, 3, u.p, u.q, u.sp0, u.spN⟩ :: frz v) at hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨u, by simp, rfl⟩
    · obtain ⟨w0, h1, h2⟩ := ih hw; exact ⟨w0, by simp [h1], h2⟩
lemma frz_cnt (v : List W) (j : ℕ) : cnt (frz v) j = cnt v j := by
  induction v with
  | nil => rfl
  | cons w v ih => change fl ⟨w.s, w.a, w.b, w.c, 3, w.p, w.q, w.sp0, w.spN⟩ j + cnt (frz v) j = _; rw [ih]; rfl
lemma frz_rep {v : List W} {S : Finset ℕ} (h : Rep v S) : Rep (frz v) S := by
  refine ⟨?_, ?_⟩ <;> rw [frz_map_s]; exact h.1; exact h.2
lemma frz_wok {P : List ℕ} {v : List W} (h : ∀ w ∈ v, WOk P w) : ∀ w ∈ frz v, WOk P w := by
  intro w hw; obtain ⟨w0, hw0, rfl⟩ := frz_mem hw
  have h0 := h w0 hw0; exact ⟨h0.pa, h0.pb, h0.ec, h0.ca, h0.cb⟩
lemma frz_good {l : ℕ} {v : List W} (h : ∀ w ∈ v, Good l w.s) : ∀ w ∈ frz v, Good l w.s := by
  intro w hw; obtain ⟨w0, hw0, rfl⟩ := frz_mem hw; exact h w0 hw0
lemma frz_spok {l : ℕ} {v : List W} (h : ∀ w ∈ v, SpOk l w) : ∀ w ∈ frz v, SpOk l w := by
  intro w hw; obtain ⟨w0, hw0, rfl⟩ := frz_mem hw; have h0 := h w0 hw0; exact ⟨h0.ep, h0.eq, h0.es0, h0.esN⟩
lemma max0_le {v : List W} {thr : ℕ} (h : ∀ w ∈ v, w.r = 0 → w.s ≤ thr) : max0 v ≤ thr := by
  induction v with
  | nil => simp [max0]
  | cons w v ih =>
    change (Bool.rec (motive := fun _ => ℕ) (max0 v) (Bool.rec (motive := fun _ => ℕ) w.s (max0 v) (Nat.ble w.s (max0 v))) (Nat.beq w.r 0) : ℕ) ≤ thr
    have ih' := ih fun u hu => h u (by simp [hu])
    cases hr : Nat.beq w.r 0 with
    | false => exact ih'
    | true =>
      have hw := h w (by simp) (Nat.eq_of_beq_eq_true hr)
      cases Nat.ble w.s (max0 v) <;> simpa using (by omega : _)
lemma max0_mem_le {v : List W} {w : W} (hw : w ∈ v) (hr : w.r = 0) : w.s ≤ max0 v := by
  induction v with
  | nil => simp at hw
  | cons u v ih =>
    change w.s ≤ Bool.rec (motive := fun _ => ℕ) (max0 v) (Bool.rec (motive := fun _ => ℕ) u.s (max0 v) (Nat.ble u.s (max0 v))) (Nat.beq u.r 0)
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · rw [hr, Nat.beq_refl]
      cases hb : Nat.ble w.s (max0 v)
      · exact le_rfl
      · exact Nat.le_of_ble_eq_true hb
    · have ih' := ih hw
      cases Nat.beq u.r 0
      · exact ih'
      · cases hb : Nat.ble u.s (max0 v)
        · have : max0 v < u.s := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at hb; simp at hb
          change w.s ≤ u.s; omega
        · exact ih'
lemma max0_zero {v : List W} (h : ∀ w ∈ v, w.r ≠ 0) : max0 v = 0 :=
  Nat.eq_zero_of_le_zero (max0_le fun w hw hr => absurd hr (h w hw))
lemma nodeO_eq (thr : ℕ) (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (hv : ∀ w ∈ v, SpOk l w) (go : (X → X → Bool) → List X → Bool) :
    nodeO thr f d l m g e n z v go = go (pair (modeF n e (midO thr f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq hv]; unfold nodeO modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma midO_eq {thr : ℕ} {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : Bool} {s p q x y : ℕ} (hlt : thr < s) :
    midO thr f m g e n z v a c da dc s p q x y = mid f m g e n z v a c da dc s p q x y := by
  have hb : Nat.ble s thr = false := Bool.eq_false_iff.2 fun h => by have := Nat.le_of_ble_eq_true h; omega
  unfold midO; rw [hb]
lemma modeF_midO {thr n e : ℕ} {f : ℕ → List W → Bool} {m g n' z : ℕ} {v : List W} {a c : W} {da dc : Bool} {s p q x y : ℕ}
    (hlt : thr < s) (h : modeF n e (midO thr f m g e n' z v) a c da dc s p q x y = false) :
    modeF n e (mid f m g e n' z v) a c da dc s p q x y = false := by
  unfold modeF at h ⊢
  cases b1 : Nat.ble n e <;> cases b2 : Nat.ble (Nat.succ n) e <;> simp only [b1, b2, Bool.cond_false, Bool.cond_true, f0, f1, f2, bR, midO_eq hlt] at h ⊢ <;> exact h
lemma frontR {R0 R1 : ℕ → ℕ} {m T : ℕ} (hR1 : ∀ d a b, (R1 a = 0 ∨ R1 b = 0) → Al R1 d a b) {k t : ℕ} {S : Finset ℕ}
    (hl : Live R0 m T k t S) (hm : NoShort m T k t (C m ({x | R1 x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R1 m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R1 a ≠ 0 ∧ R1 b ≠ 0 ∧ Bi R0 d a b S S1 ∧ Live R0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R1 x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg; apply hm k t (by omega) (by omega) (by omega)
      refine hl.steps.widen fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R1 (a ^^^ m) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hqt hs
      refine hm (q + 1) (u + 1) (by omega) (by omega) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this; rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z; by_cases hz : z = a ^^^ m
        · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; grind
      · ext z; simp only [Finset.mem_insert]; grind
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R1 x ≠ 0} with hQ
    have hb0 : Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R1 a ≠ 0 ∧ R1 b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R1 d0 a b := hR1 _ _ _ (by by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg; apply hm k t (by omega) (by omega) (by omega)
      refine hl.steps.widen fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R1 (op d0 a b) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hqt hs
      refine hm (q + 1) u hu (by omega) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this; rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z; by_cases hz : z = o
        · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1
inductive LiveGt (R : ℕ → ℕ) (thr m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : LiveGt R thr m T 0 0 {T}
  | un {k t a : ℕ} {U : Finset ℕ} : LiveGt R thr m T k t (insert (a ^^^ m) U) → LiveGt R thr m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → ((R a = 0 ∨ R b = 0) ∨ thr < op d a b) →
      LiveGt R thr m T k t (insert (op d a b) U) → LiveGt R thr m T (k + 1) t (insert a (insert b U))
lemma LiveGt.toZ0 {R : ℕ → ℕ} {thr m T k t : ℕ} {S : Finset ℕ} (h : LiveGt R thr m T k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
lemma LiveGt.mono {R : ℕ → ℕ} {t1 t2 m T k t : ℕ} {S : Finset ℕ} (h : LiveGt R t2 m T k t S) (hle : t1 ≤ t2) : LiveGt R t1 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | @bi _ _ d _ _ _ hab hg _ ih => exact .bi (d := d) hab (hg.imp id fun hh => by omega) ih
lemma Live.toGt {R : ℕ → ℕ} (hR : RR R) {thr m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : LiveGt R thr m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | @bi k t d a b U hab hal _ ih =>
    refine .bi hab (Or.inl ?_) ih
    by_contra hc; push Not at hc; exact hR d a b hc.1 hc.2 hal
lemma Live.toGt0 {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : NoShort m T k t (C m S)) : LiveGt R 0 m T k t S := by
  induction hl with
  | stop => exact .stop
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    exact .un (ih (hu.min hl hm).2)
  | @bi k t d a b U hab hal hl ih =>
    have hb : Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have h0 : op d a b ≠ 0 := fun e => hb.fresh hl hm (by rw [e]; simp [C])
    exact .bi hab (Or.inr (by omega)) (ih (hb.min hl hm).2)
lemma frontGt {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {thr m T : ℕ}
    {k t : ℕ} {S : Finset ℕ} (hl : LiveGt R thr m T k t S)
    (hm : NoShort m T k t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ thr < op d a b ∧
      Bi Z0 d a b S S1 ∧ LiveGt R (op d a b) m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg; apply hm k t (by omega) (by omega) (by omega)
      refine hl.toZ0.steps.widen fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hqt hs
      refine hm (q + 1) (u + 1) (by omega) (by omega) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hgt, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this; rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z; by_cases hz : z = a ^^^ m
        · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy, hgt,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; grind
      · ext z; simp only [Finset.mem_insert]; grind
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hgt0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, al0 _ _ _⟩
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg; apply hm k t (by omega) (by omega) (by omega)
      refine hl.toZ0.steps.widen fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hqt hs
      refine hm (q + 1) u hu (by omega) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · have hlt0 : thr < op d0 a b := hgt0.resolve_left (by push Not; exact hW)
      rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hgt1, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
      · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hlt0, hb0, h.toGt hR⟩
      · have hne_o : op d x y ≠ op d0 a b := by
          intro e
          have hb1 : Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V) := ⟨hxy, V, e1, rfl, hal'⟩
          exact hb1.fresh hl1.toZ0 (hm'.mono (C_mono Set.subset_union_right)) (sub_C _ _ (by rw [e]; simp))
        rcases lt_or_gt_of_ne hne_o with hlt | hgt
        · set o := op d0 a b with ho
          have nx : x ≠ o := fun e => hx (e ▸ hfR)
          have ny : y ≠ o := fun e => hy (e ▸ hfR)
          have hmV : o ∈ V := by
            have : o ∈ insert x (insert y V) := by rw [← e1]; simp
            simp at this; rcases this with h | h | h
            · exact absurd h.symm nx
            · exact absurd h.symm ny
            · exact h
          have eU : U = insert x (insert y (V.erase o)) := by
            ext z; by_cases hz : z = o
            · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
            · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
              simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
              exact this
          refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hgt1,
            ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
          · rw [eU]; ext z; simp only [Finset.mem_insert]
            constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
          · ext z; simp only [Finset.mem_insert]
            constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
          · refine .bi (d := d0) hab (Or.inr hlt) ?_
            have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
              rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
            rw [this]; exact hl1
        · refine Or.inr ⟨k0 + 1, d0, a, b, insert (op d0 a b) U, rfl, hW.1, hW.2, hlt0, hb0, ?_⟩
          rw [e1]
          exact .bi (d := d) hxy (Or.inr hgt) (hl1.mono (le_of_lt hgt))
    · have hW' : R a = 0 ∨ R b = 0 := by by_contra hc; push Not at hc; exact hW hc
      have hal : Al R d0 a b := hR2 _ _ _ hW'
      rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hgt1, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
      · exact Or.inl (.bi hab hal h)
      · set o := op d0 a b with ho
        have nx : x ≠ o := fun e => hx (e ▸ hfR)
        have ny : y ≠ o := fun e => hy (e ▸ hfR)
        have hmV : o ∈ V := by
          have : o ∈ insert x (insert y V) := by rw [← e1]; simp
          simp at this; rcases this with h | h | h
          · exact absurd h.symm nx
          · exact absurd h.symm ny
          · exact h
        have eU : U = insert x (insert y (V.erase o)) := by
          ext z; by_cases hz : z = o
          · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
          · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
            simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
            exact this
        refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hgt1,
          ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
        · rw [eU]; ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
        · ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
        · refine .bi (d := d0) hab (Or.inl hW') ?_
          have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
            rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
          rw [this]; exact hl1
lemma frontR_bi {R0 R1 : ℕ → ℕ} {m T : ℕ} (hR1 : ∀ d a b, (R1 a = 0 ∨ R1 b = 0) → Al R1 d a b)
    {k t : ℕ} {d0 : Bool} {a b : ℕ} {S S1 : Finset ℕ}
    (hba : R1 a = 0 ∨ R1 b = 0) (hb : Bi R0 d0 a b S S1) (hl : Live R0 m T k t S1)
    (hm : NoShort m T (k + 1) t (C m ({x | R1 x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R1 m T k t S1 ∨ ∃ k0 d x y S', k + 1 = k0 + 1 ∧ R1 x ≠ 0 ∧ R1 y ≠ 0 ∧ Bi R0 d x y S S' ∧ Live R0 m T k0 t S' := by
  obtain ⟨hab, U, rfl, rfl, hal0⟩ := hb
  set Q : Set ℕ := {x | R1 x ≠ 0} with hQ
  have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
    intro hg; apply hm k t (by omega) (by omega) (by omega)
    refine hl.steps.widen fun x hx => ?_
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hg
    · exact Or.inl (Or.inr (by simp [hx]))
  have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
  have hfR : R1 (op d0 a b) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
  have hm' : NoShort m T k t (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
    intro q u hu hq hqt hs
    refine hm (q + 1) u hu (by omega) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
    rintro x ((hx | hx) | hx)
    · exact Or.inr (Or.inl (Or.inl hx))
    · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
    · exact Or.inr (Or.inr hx)
  rcases frontR hR1 hl hm' with h | ⟨k0, d, x, y, S2, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
  · exact Or.inl h
  · set o := op d0 a b with ho
    have nx : x ≠ o := fun e => hx (e ▸ hfR)
    have ny : y ≠ o := fun e => hy (e ▸ hfR)
    have hmV : o ∈ V := by
      have : o ∈ insert x (insert y V) := by rw [← e1]; simp
      simp at this; rcases this with h | h | h
      · exact absurd h.symm nx
      · exact absurd h.symm ny
      · exact h
    have eU : U = insert x (insert y (V.erase o)) := by
      ext z; by_cases hz : z = o
      · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
      · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
        simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
        exact this
    refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
      ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
    · rw [eU]; ext z; simp only [Finset.mem_insert]
      constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
    · ext z; simp only [Finset.mem_insert]
      constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
    · refine .bi hab hal0 ?_
      have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
        rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
      rw [this]; exact hl1

lemma comm_un_bi {R0 : ℕ → ℕ} {m T a k t : ℕ} {d' : Bool} {x y : ℕ} {S S1 S2 : Finset ℕ}
    (hu : Un m a S S1) (hfS : a ^^^ m ∉ S) (nx : x ≠ a ^^^ m) (ny : y ≠ a ^^^ m)
    (hb : Bi R0 d' x y S1 S2) (hl : Live R0 m T k t S2) :
    ∃ S', Bi R0 d' x y S S' ∧ Live R0 m T (k + 1) (t + 1) S' := by
  obtain ⟨U, eS, eS1⟩ := hu
  obtain ⟨hxy, V, e1, e2, hal'⟩ := hb
  have hfU : a ^^^ m ∉ U := fun h => hfS (by rw [eS]; simp [h])
  have hmV : a ^^^ m ∈ V := by
    have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1, eS1]; simp
    simp at this; rcases this with h | h | h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
  have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
    ext z; by_cases hz : z = a ^^^ m
    · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
    · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [← eS1, e1]
      simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
      exact this
  refine ⟨insert a (insert (op d' x y) (V.erase (a ^^^ m))),
    ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal'⟩, ?_⟩
  · rw [eS, eU]; ext z; simp only [Finset.mem_insert]; grind
  · ext z; simp only [Finset.mem_insert]; grind
  · refine .un ?_
    have : insert (a ^^^ m) (insert (op d' x y) (V.erase (a ^^^ m))) = insert (op d' x y) V := by
      rw [Finset.insert_comm, Finset.insert_erase hmV]
    rw [this, ← e2]; exact hl
lemma StOk.frz {k z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) : StOk P T l k z (frz v) S := by
  obtain ⟨b, h1, h2, h3⟩ := hs.bud
  refine ⟨frz_rep hs.rep, frz_wok hs.wok, frz_good hs.good, frz_spok hs.spok, b, h1, h2, ?_⟩
  rw [h3]; exact pk_congr fun j _ => by rw [frz_cnt]
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
end sound
def rawP : List ℕ := [0x7fc1d800081d03b8000bdddfff775eedfff6efffb77ffddffea7dcf85af85af897d6311fa595a5aabf8a8fd2cad2d4b6a7faaed55d000000000000000000000000000000003940d951280d01b9c221ccce3b330e64e4f2672793395cce56001ff81ff85ff8001630000181a18bff8a0000c0d0c4363ff88ec45daaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x7fdc1bffebc17bbbffe81dc0007740ec0006efffb77ffddffed9d73a9f3b173af9d2b5f38cb18cabeba2f5c658c65596b87aa2d55d00000000000000000000000000000000178c086fc9c03a98afc815c5945540ac5e04a2faa517ad45ea0000001ffb0000ffc035ff8c318c23ffa2ffc618c61186800220d11dcccccccccccccccccccccccccccccccc, 0x7fddc0000bdd783bffebc1dfff705e0dfff60fffb07ffdc000ef99f0d3f15bf2af8695bf2134ad82ff28df909a56c1b2aff02e541c000000000000000000000000000000004bdd4215a2d5582a57eac152df7056092f76097db04bf5d2f0ffc000c0001ffa000681ffa0340d83ffa8ffd01a06c1b0bff82e141cf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0x7fdddbffe0017b80000bdc0000775ee00006e000370001dffef05e0a1c0a1e0af05021d0ad810dab0882e456c086d404b52a809545000000000000000000000000000000006eddd39ee0017b0364abd81b86665ec1ba26cdd1366ec19bbcffdffa00001ffaffd001ffad800da80000ffd6c006d400bffa801540ff00ff00ff00ff00ff00ff00ff00ff00, 0x7fdddbffebdc0000000bdddfff005eedfff00000377ffc0000f69ed2ded35cd0c68401dd2db5a1033508ee96dad08020b7b2aec0080000000000000000000000000000000072dd9be6ebd8000384ab5d9ce7005aedcbb00e513772f81cb0ffdffadffb4000000001ffadb5a0000000ffd6dad00000bffaaec000ffff0000ffff0000ffff0000ffff0000, 0x7fdddbffebdd7bbbffe0000000005eedfff6efff8000000000fb1f62df635f62fb16b5e608200803c620f716dad6d5b639c0040010000000000000000000000000000000007c95dbf8cb5d6bb3f8c0001f04005cedf3c6ef9e007c801f20ffdffadffb5ffaffd6b400000000000000ffd6dad6d5b60000000000ffffffff00000000ffffffff00000000, 0x7fdddbffebdd7bbbffebdddfff770000000000000000000000fc1f82df835f82fc16b5f82db5adabf82af804100401003e00080000000000000000000000000000000000007f19dbff0b9d73bbff0b9ddff8770001fc000fe0007f001fc0ffdffadffb5ffaffd6b5ffadb5adabffaa0000000000000000000000ffffffffffffffff0000000000000000]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 128 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := 0x7fdddbffebdd7bbbffebdddfff775eedfff6efffb77ffddffeffdffadffb5ffaffd6b5ffadb5adabffaaffd6dad6d5b6bffaaed55d131f373f575f77ff575f777f777f77ff
def kz (Z : Nat) : Nat := Nat.lor (0x7fc1d951281d03b9c22bdddfff775eedfff6efffb77ffddffea7dff85ff85ff897d6311fa595a5abff8a8fd2cad2d4b6bffaaed55daaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa * (Z % 2)) (Nat.lor (0x7fdc1bffebc17bbbffe81dc5947740ec5e06efffb77ffddffed9d73a9ffb173affd2b5ff8cb18cabffa2ffc658c65596b87aa2d55dcccccccccccccccccccccccccccccccc * (Z / 2 % 2)) (Nat.lor (0x7fddc215abdd783bffebc1dfff705e0dfff60fffb07ffdd2f0ffd9f0d3f15ffaaf8695ffa134ad83ffa8ffd09a56c1b2bff82e541cf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 * (Z / 4 % 2)) (Nat.lor (0x7fdddbffe0017b8364abdc1b86775ee1ba26edd1376ec1dffeffdffa1c0a1ffaffd021ffad810dab0882ffd6c086d404bffa809545ff00ff00ff00ff00ff00ff00ff00ff00 * (Z / 8 % 2)) (Nat.lor (0x7fdddbffebdc000384abdddfff005eedfff00e51377ffc1cb0ffdffadffb5cd0c68401ffadb5a1033508ffd6dad08020bffaaec008ffff0000ffff0000ffff0000ffff0000 * (Z / 16 % 2)) (Nat.lor (0x7fdddbffebdd7bbbffe0001f04005eedfff6efff807c801f20ffdffadffb5ffaffd6b5e608200803c620ffd6dad6d5b639c0040010ffffffff00000000ffffffff00000000 * (Z / 32 % 2)) (Nat.lor (0x7fdddbffebdd7bbbffebdddfff770001fc000fe0007f001fc0ffdffadffb5ffaffd6b5ffadb5adabffaaf804100401003e00080000ffffffffffffffff0000000000000000 * (Z / 64 % 2)) (Nat.lor (0xc6bf27fff7f2fe47fffe3331c4ccf19b1b0d98d86cc6a331a9ffe307e507a507ffe9cffffe7e5e754075ffff3f2f3bc9d807713ba255555555555555555555555555555555 * (Z / 128 % 2)) (Nat.lor (0xe873f790363fc5675037ea3fffaabf53fffb5d055ae852ba15ffffffe0c4ffff063fca0c73ce73dc145d0a39e739ee797ffddf2ee233333333333333333333333333333333 * (Z / 256 % 2)) (Nat.lor (0xb422bffffd2aa7d5a8153ead208fa9f6d089f6824fb40a3fff107fff3fffe40dfff97e40dfcbf27d00d7206fe5f93e4f500fd1ebe30f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f * (Z / 512 % 2)) (Nat.lor (0x91222c611ffe84fffff427ffff99a13ffff93fffc9fffe64430fa1f5ffffe1f50faffe2f527ff257ffff1ba93ff92bff4ad57feabf00ff00ff00ff00ff00ff00ff00ff00ff * (Z / 1024 % 2)) (Nat.lor (0x8d2264191427fffffff4a26318ffa512344fffffc88d07ffff09612d212cbffffffffe22d24a5fffffff1169252fffff484d513fff0000ffff0000ffff0000ffff0000ffff * (Z / 2048 % 2)) (Nat.lor (0x836a240734a2944c073fffffffffa3120c391061ffffffffff04e09d209ca09d04e94bffffffffffffff08e925292a49ffffffffff00000000ffffffff00000000ffffffff * (Z / 4096 % 2)) (0x80e62400f4628c4400f462200788ffffffffffffffffffffff03e07d207ca07d03e94a07d24a525407d5ffffffffffffffffffffff0000000000000000ffffffffffffffff * (Z / 8192 % 2))))))))))))))
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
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
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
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
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (l : ℕ) (P : List ℕ) (s : ℕ) : W := mkWC l s (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)))
  (Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)))) 3
lemma mkW_spok (l : ℕ) (P : List ℕ) (s : ℕ) : SpOk l (mkW l P s) := mkWC_spok l _ _ _ _ _
lemma mkW_ok (l : ℕ) (P : List ℕ) (s : ℕ) : WOk P (mkW l P s) := by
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
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (l : ℕ) (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW l P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r, w.p, w.q, w.sp0, w.spN⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun c h => Bool.rec (motive := fun _ => Bool) false (h []) (Nat.beq c l))
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 73
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r, w.p, w.q, w.sp0, w.spN⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil =>
    intro c h hcl hh r hr hcov
    have hr0 := List.sublist_nil.1 hr
    subst hr0
    have hce : Nat.beq c l = true := by
      rw [Nat.beq_eq]
      apply Nat.eq_of_testBit_eq; intro i
      cases hli : l.testBit i with
      | false =>
        cases hci : c.testBit i with
        | false => rfl
        | true => rw [hcl i hci] at hli; simp at hli
      | true =>
        rcases hcov i hli with h1 | h1
        · exact h1
        · simp [cov] at h1
    change (Bool.rec (motive := fun _ => Bool) false (h []) (Nat.beq c l) : Bool) = false at hh
    rw [hce] at hh
    exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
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
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; grind⟩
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
lemma avl_spec (l : ℕ) (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl l P m L) ∧ (∀ w ∈ avl l P m L, ∃ x ∈ L, w = mkW l P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl l P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl l P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl l P m L else bif Nat.beq (Nat.land y m) m then avl l P m L else addS (mkW l P (Nat.land y m)) (avl l P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW l P (Nat.land y m)) (avl l P m L)) (avl l P m L) (Nat.beq (Nat.land y m) m)) (avl l P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl l P m L, ∃ x ∈ y :: L, w = mkW l P (x &&& m) := fun w hw => by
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
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW l P (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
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
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
lemma Steps.liveCount {m T q u S} (h : Steps m T q u S) :
    ∃ k t, ∃ S0 : Finset ℕ, k ≤ q ∧ t ≤ u ∧ u + k ≤ q + t ∧
      (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k t S0 := by
  induction h with
  | @done S h => exact ⟨0, 0, {T}, le_rfl, le_rfl, le_rfl, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k+1, t+1, insert a (S1.erase (a ^^^ m)), by omega, by omega, by omega, ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1,h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩
  | @bi q u S d a b ha hb _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).elim (fun e => e ▸ ha) id,hl⟩
      refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1,h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩

namespace BinarySearch
noncomputable section core
def nots (f : Nat → Nat → List W → Bool) (l m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0, Nat.xor a.p l, Nat.xor a.q l, a.spN, a.sp0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm1 a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def nots0Go (f : Nat → Nat → List W → Bool) (l m g e n z q miss o0 : Nat) (v r : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => Bool.rec (motive := fun _ => Bool) ih true
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        ((fun okRm => (fun okKp =>
          Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor a.s m) (fun s => st z (fun z =>
              ins ⟨s, a.b, a.a, a.c, 0, Nat.xor a.p l, Nat.xor a.q l, a.spN, a.sp0⟩ v (fun v' =>
                Bool.rec (motive := fun _ => Bool)
                  (Bool.rec (motive := fun _ => Bool) false (child (f s) g (fun h => h v') (Nat.sub z a.c)) okKp)
                  true
                  (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm1 a.s v') z) okRm)))))
            (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land (Nat.sub z a.c) g) g) okKp) true okRm))
          (Nat.ble (Nat.succ n) e))
          (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
        (Nat.beq (Nat.land a.spN miss) miss))
      false (Nat.beq (Nat.succ a.s) q))) r
def nots0 (f : Nat → Nat → List W → Bool) (l m g e n z q : Nat) (v : List W) : Bool :=
  covTwGoW l v 0 0 (fun c0 o0 => nots0Go f l m g e n z q (Nat.xor l c0) o0 v v)
def notsC (d : Bool) (l : Nat) (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (nots0 f l m g e n z q v) (nots (fun q z v => cv true l v (f q z v)) l m g e n z q v v) d
def dem2W (w : W) : W := Bool.rec (motive := fun _ => W) w ⟨w.s, w.a, w.b, w.c, 0, w.p, w.q, w.sp0, w.spN⟩ (Nat.beq w.r 2)
def dem2 (v : List W) : List W := List.rec (motive := fun _ => List W) [] (fun w _ ih => dem2W w :: ih) v
def last2 (v : List W) : Nat := List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Bool.rec (motive := fun _ => Nat) ih w.s (Nat.beq w.r 2)) v
def midO2 (thr : Nat) (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (oa oc : Bool) (s p q x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (midR 2 f m g e n z v a c oa oc s p q x y) false (Nat.ble s thr)
def node2 (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (V_meta_96977__k14.X → V_meta_96977__k14.X → Bool) → List V_meta_96977__k14.X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wstW d l v) v))
  (midR 2 f m g e (Nat.pred n) z v)
def pairsNP (hf ho : V_meta_96977__k14.X → V_meta_96977__k14.X → Bool) (xs : List V_meta_96977__k14.X) : Bool :=
  List.rec (motive := fun _ => List V_meta_96977__k14.X → List V_meta_96977__k14.X → Bool) (fun _ _ => false)
    (fun a r ih z0 z3 =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih z0 (a :: z3)) true (scan (ho a) z0))
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) (ih (a :: z0) z3) true (scan (ho a) z3))
            true (scan (ho a) z0))
          (Nat.beq a.w.r 0))
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) (ih z0 z3) true (scan (hf a) z3))
            true (scan (hf a) z0))
          true (scan (hf a) r))
        (Nat.beq a.w.r 2)) xs [] []
def nodeNP (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) : Bool :=
  (fun v1 => (fun thr => (fun hf => (fun ho => (fun xs =>
    Bool.rec (motive := fun _ => Bool) (pairsNP (pair (f0 hf)) (pair (f0 ho)) xs)
      (Bool.rec (motive := fun _ => Bool) (pairsNP (pair (f1 hf)) (pair (f1 ho)) xs) (pairsNP (pair (f2 hf)) (pair (f2 ho)) xs) (Nat.ble (Nat.succ n) e))
      (Nat.ble n e))
    (mkX d l (wstW d l v) v))
    (midO2 thr f m g e (Nat.pred n) z v1))
    (midR 2 f m g e (Nat.pred n) z v1))
    (last2 v))
    (dem2 v)
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => (fun v' => notsC (pos s) l (fun q z v => tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => notsC (pos s) l (fun q' z v => tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q')))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v)) true
        (node2 (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true
    (nodeNP (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO (max0 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < P.length, ∀ q u, u ≤ t → q + b j + t < k + u →
    ¬ Steps (P.getD j 0) (T &&& P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  spok : ∀ w ∈ v, SpOk l w
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q,u,hu,hq,hs⟩ := hm.projectCount p1 p2 p3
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
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {nr k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opWR nr d' a c) a c v ka kc r) :
    StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    (∀ da dc : Bool, (da = false → ka = true) → (dc = false → kc = true) →
      Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g = true) := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opWR nr d' a c).s ∉ S := by rw [opWR_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opWR_ok nr d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opWR_s] at hfS ⊢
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
    · rw [opWR_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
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
      refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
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
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 : fl (opWR nr d' a c) j ≤ 1 := fl_le (opWR nr d' a c) j
    have eflO : fl (opWR nr d' a c) j = fl (opW d' a c) j := by simp [fl, opWR_c]
    rw [eflO] at q5 q8
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, ← opWR_c nr, fl_pk wo, pk_add, pk_sub]
    · exact pk_congr fun j _ => by simp [fl, opWR_c]
    · intro j hj; have := num j hj; simp [fl, opWR_c] at *; omega
  have hspok : ∀ w ∈ r, SpOk l w := fun w hw => by
    rcases hsh.mem hw with rfl | hw; exact opWR_spok nr d' (hs.spok a ha) (hs.spok c hc); exact hs.spok w hw
  refine ⟨⟨hrep, hwok, hgood, hspok, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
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
  · intro da dc hda hdc
    have e2 : (bif da then 0 else a.c) = pk P.length (fun j => bif da then 0 else fl a j) := by cases da with | false => exact fl_pk wa | true => simp [pk]
    have e3 : (bif dc then 0 else c.c) = pk P.length (fun j => bif dc then 0 else fl c j) := by cases dc with | false => exact fl_pk wc | true => simp [pk]
    rw [e1, e2, e3, pk_sub, pk_sub, nl, X.hg, pk_guard]; · simp
    · intro j hj; have q2 := hle' j hj; have q4 := hb15 j hj; have q6 := fl_le a j; have q7 := fl_le c j
      have hn := num j hj; simp only [b'] at q2 hn
      cases da <;> cases dc <;> cases ka <;> cases kc <;> simp at hda hdc hn ⊢ <;> omega
    · intro j hj; have := num j hj; have := fl_le a j; have := fl_le c j; cases da <;> cases dc <;> simp <;> omega
    · intro j hj; have := num j hj; have := fl_le a j; cases da <;> simp <;> omega
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rectUW (pos' t) (wst (pos' t) l r) r [] = false := by
  cases hrect : rectUW (pos' t) (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rectUW_false hr.spok] at hrect; · simp at hrect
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
    (h : hit (flag2 d l (wst d l r) a) (flag2 d l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨ua, pa, efa, hua⟩ := flag2_pol hr.rep ha
  obtain ⟨ub, pb, efb, hub⟩ := flag2_pol hr.rep hb
  rw [efa, efb] at h
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hAa : ∀ i, ua.testBit i = true → AA.testBit i = true := fun i hi => (X.lg i (hua i hi).1).2
  have hAb : ∀ i, ub.testBit i = true → AA.testBit i = true := fun i hi => (X.lg i (hub i hi).1).2
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok hAa hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok hAb hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok hAa hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok hAb hs2 y2
  obtain ⟨l1, u1, p1⟩ := hua i1 a3
  obtain ⟨l2, u2, p2⟩ := hub i2 b3
  obtain ⟨l3, u3, p3⟩ := hua j1 c3
  obtain ⟨l4, u4, p4⟩ := hub j2 d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size; have hcard := hs.rep.card
  let d := pos' t; let o := wst d l v
  let v' := v.filter (fun w => !Nat.beq (Nat.land w.sp0 o) 0 || (d && !Nat.beq (Nat.land w.spN o) 0))
  let F0 : W → ℕ := fun w => flag2 d l o w
  have hv'_sub : v'.Sublist v := List.filter_sublist
  have hchr : ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k' + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧
      v'.Pairwise (fun a b => hit (F0 a) (F0 b) = true → f a.s ≠ f b.s) := by
    obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := d) hm.1 hm.2 (by
      rcases Nat.eq_zero_or_pos t with h | h; exact Or.inr h; exact Or.inl (by simp [d, pos', h]))
    have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
    refine ⟨x, f, q1, q2, (hnd.sublist hv'_sub).imp_of_mem fun {a b} ha hb hab hh => ?_⟩
    exact q3 a.s (hs.rep.mem.2 ⟨a, hv'_sub.subset ha, rfl⟩) b.s (hs.rep.mem.2 ⟨b, hv'_sub.subset hb, rfl⟩) hab (hit_ht X hs (hv'_sub.subset ha) (hv'_sub.subset hb) hh)
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F =
      bif Nat.beq v.length (k + 1 - t) then (bif rectUW (pos' t) o v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then
        (bif isLenLe2N (v'.map F0) then F 0 else
          (fun r => bif Nat.beq r 0 then false else bif Nat.beq r 1 then F 0 else F 1) (bipRN (v'.map F0) [])) else
      (bif Nat.beq (v.length + 2) (k + 1 - t) then (bif Nat.ble 4 v.length then (bif clq4 (v'.map F0) then false else F 0) else F 0) else
      (bif Nat.beq (v.length + 3) (k + 1 - t) then (bif Nat.ble 5 v.length then (bif clq5 (v'.map F0) then false else F 0) else F 0) else
      (bif Nat.beq (v.length + 4) (k + 1 - t) then (bif Nat.ble 6 v.length then (bif clq6 (v'.map F0) then false else F 0) else F 0) else F 0)))) := by
    intro F; unfold tst; simp only [wstW_eq hs.spok, flkListW_eq hs.spok, bR]; rfl
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      cases hle2 : isLenLe2N (v'.map F0) with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hle2]; rfl, Or.inl rfl⟩
      | false =>
        obtain ⟨x, f, q1, q2, q3⟩ := hchr
        have hpw_rev : v'.Pairwise (fun a b => hit (F0 b) (F0 a) = true → f b.s ≠ f a.s) :=
          q3.imp fun h hh => Ne.symm (h (by rwa [hit_symm]))
        have hnd' : (v' ++ []).Nodup := by simpa using hs.rep.nodup.sublist hv'_sub
        obtain ⟨cs, hcsOk, hbip⟩ := bipRN_spec (F0 := F0) (col := f) v' [] [] (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hv'_sub.subset hw, rfl⟩); omega)
          ⟨[], List.Forall₂.nil, List.nodup_nil, by simp⟩ hnd' (by simp) hpw_rev
        cases hst : starCmNGo cs false with
        | true => exact ⟨0, fun F => by rw [e, h1, h2, hle2, hbip, hst]; rfl, Or.inl rfl⟩
        | false =>
          refine ⟨1, fun F => by rw [e, h1, h2, hle2, hbip, hst]; rfl, Or.inr ⟨rfl, by omega, nk_ok_av hm (by omega) fun a ha => ?_⟩⟩
          obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
          obtain ⟨ws, hcw, hndws, hrws⟩ := hcsOk
          obtain ⟨p, q, hp, hq, hpq, hpw, hqw, hh⟩ := starCmNGo_false cs ws false wa hcw hndws hrws (by simp) hst
          have hpv : p ∈ v := hv'_sub.subset (by simpa using hp)
          have hqv : q ∈ v := hv'_sub.subset (by simpa using hq)
          exact ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hpv, rfl⟩, hs.rep.mem.2 ⟨q, hqv, rfl⟩,
            fun eq => hpq (hs.rep.inj hpv hqv eq), fun eq => hpw (hs.rep.inj hpv hwa eq),
            fun eq => hqw (hs.rep.inj hqv hwa eq), hit_ht X hs hpv hqv hh⟩
    | false =>
      cases h3 : Nat.beq (v.length + 2) (k + 1 - t) with
      | true =>
        have h3' := Nat.eq_of_beq_eq_true h3; obtain ⟨x, f, q1, q2, q3⟩ := hchr
        have hcl : clq4 (v'.map F0) = false := clq4_col (col := f) (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hv'_sub.subset hw, rfl⟩); omega) q3
        exact ⟨0, fun F => by rw [e, h1, h2, h3]; cases Nat.ble 4 v.length <;> simp [hcl], Or.inl rfl⟩
      | false =>
        cases h4 : Nat.beq (v.length + 3) (k + 1 - t) with
        | true =>
          have h4' := Nat.eq_of_beq_eq_true h4; obtain ⟨x, f, q1, q2, q3⟩ := hchr
          have hcl : clq5 (v'.map F0) = false := clq5_col (col := f) (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hv'_sub.subset hw, rfl⟩); omega) q3
          exact ⟨0, fun F => by rw [e, h1, h2, h3, h4]; cases Nat.ble 5 v.length <;> simp [hcl], Or.inl rfl⟩
        | false =>
          cases h5 : Nat.beq (v.length + 4) (k + 1 - t) with
          | true =>
            have h5' := Nat.eq_of_beq_eq_true h5; obtain ⟨x, f, q1, q2, q3⟩ := hchr
            have hcl : clq6 (v'.map F0) = false := clq6_col (col := f) (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hv'_sub.subset hw, rfl⟩); omega) q3
            exact ⟨0, fun F => by rw [e, h1, h2, h3, h4, h5]; cases Nat.ble 6 v.length <;> simp [hcl], Or.inl rfl⟩
          | false => exact ⟨0, fun F => by rw [e, h1, h2, h3, h4, h5]; rfl, Or.inl rfl⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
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
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound_mid {nr : ℕ} {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : modeF n e (midR nr f m g e (Nat.pred n) z v) a c (Nat.beq (dfc d d' l (wst d l v) a c) 0) (Nat.beq (dfc d d' l (wst d l v) c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opWR nr d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opWR nr d' a c).s := fun w hw e => hfr (by rw [← opWR_s nr, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opWR nr d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  generalize hoa : Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) a c) 0 = da at hp
  generalize hoc : Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) c a) 0 = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu; unfold dfc; generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢; apply Nat.eq_of_testBit_eq; intro i; have := hu i; rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢; apply Nat.eq_of_testBit_eq; intro i; have := hu i; rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = true := fun h => by rw [← hoa, filt fun i hi => drop_ok X hs.rep hb hl ha h hi]; rfl
  have fc : c.s ∉ S' → dc = true := fun h => by rw [← hoc, filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi]; rfl
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]; have : ({a.s, c.s} : Finset ℕ) ⊆ S := by intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this; rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opWR nr d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opWR nr d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3; have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1; exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opWR nr d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opWR nr d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4; have hlen := s4.len; simp at hlen
    have hg_ := (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    have hza : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - a.c) g) g = true := by simpa using hg_ false true (fun _ => rfl) (fun h => by simp at h)
    have hmid := midR_false (modeF_false hp (fun h => by omega) (fun h => by omega)) ho0 ho1 (hg_ da dc (fun _ => rfl) (fun _ => rfl)) hins
    exact fin (fun _ => rfl) c3 c4 ((kids_false hmid).2.2.2 (by omega) hza)
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2; have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hg_ := (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    have hza : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - a.c) g) g = true := by simpa using hg_ false true (fun _ => rfl) (fun h => by simp at h)
    have hmid := midR_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) ho0 ho1 (hg_ da dc (fun _ => rfl) (fun h => by rw [fc q2] at h; simp at h)) hins
    have hk1 := (kids_false hmid).2.1 (fc q2) (by omega) hza; rw [rm1_eq] at hk1; exact ⟨_, _, hk1, by simpa using c3, c4⟩
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3; have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hg_ := (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    have hmid := midR_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) ho0 ho1 (hg_ da dc (fun h => by rw [fa q1] at h; simp at h) (fun _ => rfl)) hins
    exact fin (fun h => rm1_eq _ _ h) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (fa q1) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1; have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hg_ := (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
    have hmid := midR_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) ho0 ho1 (hg_ da dc (fun h => by rw [fa q1] at h; simp at h) (fun h => by rw [fc q2] at h; simp at h)) hins
    have hk1 := (kids_false hmid).1 (fa q1) (fc q2); rw [rm_eq] at hk1; exact ⟨_, _, hk1, by simpa using c3, c4⟩
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
  gate_sound_mid X (nr := 0) hs hm hk hd hn hSe hb hl ha hc (pair_false (hs.spok a ha) (hs.spok c hc) hp d')
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW l m a :: v) else (a :: r).Perm (notW l m a :: v)) :
    StOk P T l k t (z - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW l m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW l m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW l m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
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
  have hmem : ∀ w ∈ r, w = notW l m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW l m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW l m a) j = fl a j := rfl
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
    by_cases hkill : a.c.testBit (5*j) = true
    · exact hcl j hj q u (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
    · exact hcl j hj (q+1) (u+1) (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepIm (X.hP j hj).1 hsol)
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  have hspok : ∀ w ∈ r, SpOk l w := fun w hw => by
    rcases hmem w hw with rfl | hw; exact notW_spok (fun i hi => ⟨(X.lg i hi).1.1, (X.lg i hi).1.2.1⟩) (hs.spok a ha); exact hs.spok w hw
  refine ⟨hrep, hwok, hgood, hspok, b', fun j hj => ?_, hcl', ?_⟩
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
lemma nots_false {f : ℕ → ℕ → List W → Bool} {l m g e n z q : ℕ} {v r : List W} (h : nots f l m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW l m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm1 a.s v) z else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f l m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st z (fun z => ins ⟨s, w.b, w.a, w.c, 0, Nat.xor w.p l, Nat.xor w.q l, w.spN, w.sp0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm1 w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW l m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm1 a.s v) z else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW l m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm1 a.s v) z else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) then true
          else nots f l m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f l m g e n z q v r <;> simp
lemma nots0Go_false {f : ℕ → ℕ → List W → Bool} {l m g e n z q miss o0 : ℕ} {v r : List W}
    (h : nots0Go f l m g e n z q miss o0 v r = false) {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q)
    (hmiss : Nat.beq (Nat.land a.spN miss) miss = true) :
    (Nat.ble n e = true → Nat.beq (Nat.land a.sp0 o0) 0 = true →
      ins (notW l m a) v (fun v' => child (f (a.s ^^^ m)) g (rm1 a.s v') z) = false) ∧
    (Nat.ble (n + 1) e = true → Nat.beq (Nat.land (z - a.c) g) g = true →
      ins (notW l m a) v (fun v' => child (f (a.s ^^^ m)) g (fun h => h v') (z - a.c)) = false) := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots0Go f l m g e n z q miss o0 v r) true
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          ((fun okRm => (fun okKp =>
            Bool.rec (motive := fun _ => Bool) false
              (st (Nat.xor w.s m) (fun s => st z (fun z =>
                ins ⟨s, w.b, w.a, w.c, 0, Nat.xor w.p l, Nat.xor w.q l, w.spN, w.sp0⟩ v (fun v' =>
                  Bool.rec (motive := fun _ => Bool)
                    (Bool.rec (motive := fun _ => Bool) false (child (f s) g (fun h => h v') (Nat.sub z w.c)) okKp)
                    true
                    (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm1 w.s v') z) okRm)))))
              (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land (Nat.sub z w.c) g) g) okKp) true okRm))
            (Nat.ble (Nat.succ n) e))
            (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land w.sp0 o0) 0) (Nat.ble n e)))
          (Nat.beq (Nat.land w.spN miss) miss))
        false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR] at h; simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have hq0 : Nat.beq (Nat.succ a.s) q = false := Bool.eq_false_iff.2 fun e => hq (Nat.eq_of_beq_eq_true e)
      have h1 : (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          ((fun okRm => (fun okKp =>
            Bool.rec (motive := fun _ => Bool) false
              (st (Nat.xor a.s m) (fun s => st z (fun z =>
                ins ⟨s, a.b, a.a, a.c, 0, Nat.xor a.p l, Nat.xor a.q l, a.spN, a.sp0⟩ v (fun v' =>
                  Bool.rec (motive := fun _ => Bool)
                    (Bool.rec (motive := fun _ => Bool) false (child (f s) g (fun h => h v') (Nat.sub z a.c)) okKp)
                    true
                    (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm1 a.s v') z) okRm)))))
              (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land (Nat.sub z a.c) g) g) okKp) true okRm))
            (Nat.ble (Nat.succ n) e))
            (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
          (Nat.beq (Nat.land a.spN miss) miss))
        false (Nat.beq (Nat.succ a.s) q) : Bool) = false := by revert h; cases nots0Go f l m g e n z q miss o0 v r <;> simp
      rw [hq0] at h1; dsimp only at h1; rw [hmiss] at h1; dsimp only at h1
      constructor
      · intro hne hrm
        rw [hne] at h1; dsimp only at h1; rw [hrm] at h1; dsimp only [st_eq] at h1
        by_contra hc
        have hbad := ins_mono (P2 := fun v' => Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false (child (f (a.s ^^^ m)) g (fun h => h v') (z - a.c)) (Nat.ble (Nat.succ n) e))
          true (child (f (a.s ^^^ m)) g (rm1 a.s v') z))
          (fun v' hv' => by rw [bR, hv', Bool.cond_true]) (Bool.eq_true_of_not_eq_false hc)
        exact Bool.noConfusion (hbad.symm.trans h1)
      · intro hkp hgd
        have hkp' : Nat.ble (Nat.succ n) e = true := hkp
        have hgd' : Nat.beq (Nat.land (Nat.sub z a.c) g) g = true := hgd
        rw [hkp'] at h1; dsimp only at h1; rw [hgd'] at h1
        have hor : Bool.rec (motive := fun _ => Bool) true true (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)) = true := by
          cases Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e) <;> rfl
        rw [hor] at h1; dsimp only [st_eq] at h1
        by_contra hc
        have hbad := ins_mono (P2 := fun v' => Bool.rec (motive := fun _ => Bool)
          (child (f (a.s ^^^ m)) g (fun h => h v') (z - a.c)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f (a.s ^^^ m)) g (rm1 a.s v') z)
            (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))))
          (fun v' hv' => by
            rw [hv']
            cases Bool.rec (motive := fun _ => Bool) false (child (f (a.s ^^^ m)) g (rm1 a.s v') z)
              (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)) <;> rfl) (Bool.eq_true_of_not_eq_false hc)
        exact Bool.noConfusion (hbad.symm.trans h1)
    · refine ih ?_ ha
      revert h; cases nots0Go f l m g e n z q miss o0 v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f l m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW l m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW l m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW l m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW l m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW l m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm1 a.s r0) z = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm1 a.s r0) z <;> simp
    exact ⟨_, _, child_sound X (rm1_eq _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
lemma notsC_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q)
    (hp : notsC (pos' t) l f m g e n z q v = false) :
    ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW l m a ∨ w ∈ v := by
  cases t with
  | succ t0 =>
    obtain ⟨z', r, hf, hst, hmem⟩ := nots_sound X hs hm hk hn hSe hb hl ha hq ha hp
    exact ⟨z', r, cv_ok X hst hl hf, hst, hmem⟩
  | zero =>
    subst hn
    change nots0 f l m g e v.length z q v = false at hp
    unfold nots0 at hp; rw [covTwGoW_zero hs.spok] at hp
    have hmin := hb.min hl hm.2
    have hfr := hb.fresh hl hm.2
    have hosS : ∀ w ∈ v, w.s ≠ (notW l m a).s := fun w hw e => hfr (by
      change a.s ^^^ m ∈ _; have : w.s = a.s ^^^ m := e
      rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
    obtain ⟨r0, hr0, hins⟩ := ins_spec (notW l m a) v hosS
    have hmiss := nots0_ok_miss (fun i hi => (X.lg i hi).1) (hs.spok a ha) hs.rep hb hl
    obtain ⟨hRm, hKp⟩ := nots0Go_false hp ha hq hmiss
    have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
    have hnd : (r0.map W.s).Nodup := by
      refine (hr0.map W.s).nodup_iff.2 ?_
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
      exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
    have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
    have hmem : ∀ w ∈ r0, w = notW l m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
    by_cases q1 : a.s ∈ S'
    · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
      have hc := hst.rep.card
      have hgd : Nat.beq (Nat.land (z - a.c) g) g = true := guard_ok X hst hmin hk
      have h := hKp (Nat.ble_eq_true_of_le (by omega)) hgd
      rw [hins] at h
      exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
    · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW l m a :: v) := by
        rw [filter1]; exact (filter_perm hnd har).trans hr0
      have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
      simp only [Bool.cond_false, Nat.sub_zero] at hst
      have hc := hst.rep.card; have hlen := hperm.length_eq; simp only [List.length_cons] at hlen
      have h := hRm (Nat.ble_eq_true_of_le (by omega)) (nots0_ok_rm (fun i hi => (X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1)
      rw [hins] at h
      exact ⟨_, _, child_sound X (rm1_eq _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma StOk.frz {k t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) : StOk P T l k t z (frz v) S := by
  obtain ⟨b, h1, h2, h3⟩ := hs.bud
  refine ⟨frz_rep hs.rep, frz_wok hs.wok, frz_good hs.good, frz_spok hs.spok, b, h1, h2, ?_⟩
  rw [h3]; exact pk_congr fun j _ => by rw [frz_cnt]
lemma dem2W_s (w : W) : (dem2W w).s = w.s := by unfold dem2W; cases Nat.beq w.r 2 <;> rfl
lemma dem2W_a (w : W) : (dem2W w).a = w.a := by unfold dem2W; cases Nat.beq w.r 2 <;> rfl
lemma dem2W_b (w : W) : (dem2W w).b = w.b := by unfold dem2W; cases Nat.beq w.r 2 <;> rfl
lemma dem2W_c (w : W) : (dem2W w).c = w.c := by unfold dem2W; cases Nat.beq w.r 2 <;> rfl
lemma dem2W_p (w : W) : (dem2W w).p = w.p := by unfold dem2W; cases Nat.beq w.r 2 <;> rfl
lemma dem2W_q (w : W) : (dem2W w).q = w.q := by unfold dem2W; cases Nat.beq w.r 2 <;> rfl
lemma dem2W_sp0 (w : W) : (dem2W w).sp0 = w.sp0 := by unfold dem2W; cases Nat.beq w.r 2 <;> rfl
lemma dem2W_spN (w : W) : (dem2W w).spN = w.spN := by unfold dem2W; cases Nat.beq w.r 2 <;> rfl
lemma dem2W_ne2 (w : W) : (dem2W w).r ≠ 2 := by
  unfold dem2W; cases h : Nat.beq w.r 2 with
  | true => simp
  | false => exact fun e => by rw [e, Nat.beq_refl] at h; simp at h
lemma dem2W_r (w : W) : (dem2W w).r = 0 ∨ (dem2W w).r = w.r := by
  unfold dem2W; cases Nat.beq w.r 2 <;> simp
lemma dem2_eq (v : List W) : dem2 v = v.map dem2W := by
  induction v with | nil => rfl | cons w t ih => change dem2W w :: dem2 t = _; rw [ih]; rfl
lemma dem2_mem {v : List W} {w : W} (hw : w ∈ dem2 v) : ∃ w0 ∈ v, w = dem2W w0 := by
  rw [dem2_eq, List.mem_map] at hw; obtain ⟨w0, hw0, rfl⟩ := hw; exact ⟨w0, hw0, rfl⟩
lemma dem2_map_s (v : List W) : (dem2 v).map W.s = v.map W.s := by
  rw [dem2_eq, List.map_map]; exact List.map_congr_left fun w _ => dem2W_s w
lemma dem2_len (v : List W) : (dem2 v).length = v.length := by
  have := congrArg List.length (dem2_map_s v); simpa using this
lemma dem2_cnt (v : List W) (j : ℕ) : cnt (dem2 v) j = cnt v j := by
  induction v with
  | nil => rfl
  | cons w t ih => change fl (dem2W w) j + cnt (dem2 t) j = fl w j + cnt t j; simp only [fl, dem2W_c, ih]
lemma dem2_wst (d : Bool) (l : ℕ) (v : List W) : wst d l (dem2 v) = wst d l v := by
  have aux : ∀ a b, twiceGo d l (dem2 v) a b = twiceGo d l v a b := by
    induction v with
    | nil => intro a b; rfl
    | cons w t ih =>
      intro a b
      change twiceGo d l (dem2 t) (Nat.lor a (sp d l (dem2W w).s)) (Nat.lor b (Nat.land a (sp d l (dem2W w).s))) = _
      rw [dem2W_s, ih]; rfl
  unfold wst twice; exact congrArg (Nat.xor l) (aux 0 0)
lemma StOk.dem2_ok {P : List ℕ} {T l k t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) :
    StOk P T l k t z (dem2 v) S := by
  have hrep : Rep (dem2 v) S := ⟨by rw [dem2_map_s]; exact hs.rep.1, by rw [dem2_map_s]; exact hs.rep.2⟩
  have hwok : ∀ w ∈ dem2 v, WOk P w := fun w hw => by
    obtain ⟨w0, hw0, rfl⟩ := dem2_mem hw; have h0 := hs.wok w0 hw0
    exact ⟨by rw [dem2W_a]; exact h0.pa, by rw [dem2W_b]; exact h0.pb, by rw [dem2W_c, dem2W_a, dem2W_b]; exact h0.ec,
      fun j hj h => by rw [dem2W_s]; exact h0.ca j hj (by rwa [dem2W_a] at h),
      fun j hj h => by rw [dem2W_s]; exact h0.cb j hj (by rwa [dem2W_b] at h)⟩
  have hgood : ∀ w ∈ dem2 v, Good l w.s := fun w hw => by
    obtain ⟨w0, hw0, rfl⟩ := dem2_mem hw; rw [dem2W_s]; exact hs.good w0 hw0
  have hspok : ∀ w ∈ dem2 v, SpOk l w := fun w hw => by
    obtain ⟨w0, hw0, rfl⟩ := dem2_mem hw; have h0 := hs.spok w0 hw0
    exact ⟨by rw [dem2W_p, dem2W_s]; exact h0.ep, by rw [dem2W_q, dem2W_s]; exact h0.eq,
      by rw [dem2W_sp0, dem2W_s]; exact h0.es0, by rw [dem2W_spN, dem2W_q, dem2W_p]; exact h0.esN⟩
  obtain ⟨b, hb1, hb2, hb3⟩ := hs.bud
  refine ⟨hrep, hwok, hgood, hspok, b, hb1, hb2, ?_⟩
  rw [hb3]; exact pk_congr fun j _ => by rw [dem2_cnt]
lemma last2_eq_zero {v : List W} (h : ∀ w ∈ v, w.r ≠ 2) : last2 v = 0 := by
  induction v with
  | nil => rfl
  | cons w t ih =>
    change Bool.rec (motive := fun _ => Nat) (last2 t) w.s (Nat.beq w.r 2) = 0
    have hne : Nat.beq w.r 2 = false := beq_f (h w (by simp))
    rw [hne]; exact ih (fun u hu => h u (by simp [hu]))
lemma last2_le {v : List W} {last : ℕ} (h : ∀ w ∈ v, w.r = 2 → w.s = last) : last2 v ≤ last := by
  induction v with
  | nil => simp [last2]
  | cons w t ih =>
    change Bool.rec (motive := fun _ => Nat) (last2 t) w.s (Nat.beq w.r 2) ≤ last
    cases h2 : Nat.beq w.r 2 with
    | true => simp only [h w (by simp) (Nat.eq_of_beq_eq_true h2), le_rfl]
    | false => exact ih (fun u hu => h u (by simp [hu]))
lemma midR_dem2W {nr : ℕ} {f : ℕ → List W → Bool} {m g e n z : ℕ} {v1 : List W} {a c : W} {da dc : Bool} {s p q x y : ℕ} :
    midR nr f m g e n z v1 (dem2W a) (dem2W c) da dc s p q x y = midR nr f m g e n z v1 a c da dc s p q x y := by
  unfold midR; simp only [dem2W_c, dem2W_s]
lemma modeF_midR_dem2W {nr n e : ℕ} {f : ℕ → List W → Bool} {m g n' z : ℕ} {v1 : List W} {a c : W} {da dc : Bool} {s p q x y : ℕ} :
    modeF n e (midR nr f m g e n' z v1) (dem2W a) (dem2W c) da dc s p q x y =
    modeF n e (midR nr f m g e n' z v1) a c da dc s p q x y := by
  unfold modeF
  cases b1 : Nat.ble n e <;> cases b2 : Nat.ble (Nat.succ n) e <;> simp only [b1, b2, Bool.cond_false, Bool.cond_true, f0, f1, f2, bR, midR_dem2W]
lemma midO2_eq {thr : ℕ} {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : Bool} {s p q x y : ℕ} (hlt : thr < s) :
    midO2 thr f m g e n z v a c da dc s p q x y = midR 2 f m g e n z v a c da dc s p q x y := by
  have hb : Nat.ble s thr = false := Bool.eq_false_iff.2 fun h => by have := Nat.le_of_ble_eq_true h; omega
  unfold midO2; rw [hb]
lemma modeF_midO2 {thr n e : ℕ} {f : ℕ → List W → Bool} {m g n' z : ℕ} {v : List W} {a c : W} {da dc : Bool} {s p q x y : ℕ}
    (hlt : thr < s) (h : modeF n e (midO2 thr f m g e n' z v) a c da dc s p q x y = false) :
    modeF n e (midR 2 f m g e n' z v) a c da dc s p q x y = false := by
  unfold modeF at h ⊢
  cases b1 : Nat.ble n e <;> cases b2 : Nat.ble (Nat.succ n) e <;> simp only [b1, b2, Bool.cond_false, Bool.cond_true, f0, f1, f2, bR, midO2_eq hlt] at h ⊢ <;> exact h
lemma node2_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (hv : ∀ w ∈ v, SpOk l w) (go : (V_meta_96977__k14.X → V_meta_96977__k14.X → Bool) → List V_meta_96977__k14.X → Bool) :
    node2 f d l m g e n z v go = go (pair (modeF n e (midR 2 f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq hv]; unfold node2 modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma nodeNP_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (hv : ∀ w ∈ v, SpOk l w) :
    nodeNP f d l m g e n z v =
      pairsNP (pair (modeF n e (midR 2 f m g e (Nat.pred n) z (dem2 v))))
              (pair (modeF n e (midO2 (last2 v) f m g e (Nat.pred n) z (dem2 v))))
              (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq hv]; unfold nodeNP modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma pairsNP_aux {hf ho : V_meta_96977__k14.X → V_meta_96977__k14.X → Bool} : ∀ (xs z0 z3 : List V_meta_96977__k14.X),
    List.rec (motive := fun _ => List V_meta_96977__k14.X → List V_meta_96977__k14.X → Bool) (fun _ _ => false)
      (fun a r ih z0 z3 =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) (ih z0 (a :: z3)) true (scan (ho a) z0))
            (Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) (ih (a :: z0) z3) true (scan (ho a) z3))
              true (scan (ho a) z0))
            (Nat.beq a.w.r 0))
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) (ih z0 z3) true (scan (hf a) z3))
              true (scan (hf a) z0))
            true (scan (hf a) r))
          (Nat.beq a.w.r 2)) xs z0 z3 = false →
    (∀ a ∈ xs, a.w.r = 2 → ∀ c ∈ z0, hf a c = false) ∧
    (∀ a ∈ xs, a.w.r = 2 → ∀ c ∈ z3, hf a c = false) ∧
    (∀ a ∈ xs, a.w.r = 0 → ∀ c ∈ z0, ho a c = false) ∧
    (∀ a ∈ xs, a.w.r = 0 → ∀ c ∈ z3, ho a c = false) ∧
    (∀ a ∈ xs, a.w.r ≠ 2 → a.w.r ≠ 0 → ∀ c ∈ z0, ho a c = false) ∧
    (∀ a ∈ xs, ∀ c ∈ xs, a ≠ c → (a.w.r = 2 ∨ c.w.r = 2) → hf a c = false ∨ hf c a = false) ∧
    (∀ a ∈ xs, ∀ c ∈ xs, a ≠ c → a.w.r ≠ 2 → c.w.r ≠ 2 → (a.w.r = 0 ∨ c.w.r = 0) → ho a c = false ∨ ho c a = false) := by
  intro xs; induction xs with
  | nil => intro z0 z3 _; exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | cons u r ih =>
    intro z0 z3 hp
    change Bool.rec (motive := fun _ => Bool) _ _ (Nat.beq u.w.r 2) = false at hp
    cases hu2 : Nat.beq u.w.r 2 with
    | true =>
      have eu2 : u.w.r = 2 := Nat.eq_of_beq_eq_true hu2
      rw [hu2] at hp; dsimp only at hp
      cases hsr : scan (hf u) r with
      | true => rw [hsr] at hp; simp at hp
      | false =>
        rw [hsr] at hp; dsimp only at hp
        cases hs0 : scan (hf u) z0 with
        | true => rw [hs0] at hp; simp at hp
        | false =>
          rw [hs0] at hp; dsimp only at hp
          cases hs3 : scan (hf u) z3 with
          | true => rw [hs3] at hp; simp at hp
          | false =>
            rw [hs3] at hp; dsimp only at hp
            obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := ih z0 z3 hp
            refine ⟨fun a ha ha2 c hc => ?_, fun a ha ha2 c hc => ?_, fun a ha ha0 c hc => ?_, fun a ha ha0 c hc => ?_, fun a ha ha2 ha0 c hc => ?_, fun a ha c hc hne hr => ?_, fun a ha c hc hne ha2 hc2 hr => ?_⟩
            · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact scan_false hs0 c hc; exact q1 a ha ha2 c hc
            · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact scan_false hs3 c hc; exact q2 a ha ha2 c hc
            · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; omega; exact q3 a ha ha0 c hc
            · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; omega; exact q4 a ha ha0 c hc
            · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact absurd eu2 ha2; exact q5 a ha ha2 ha0 c hc
            · simp only [List.mem_cons] at ha hc; rcases ha with rfl | ha <;> rcases hc with rfl | hc
              · exact absurd rfl hne
              · exact Or.inl (scan_false hsr c hc)
              · exact Or.inr (scan_false hsr a ha)
              · exact q6 a ha c hc hne hr
            · simp only [List.mem_cons] at ha hc; rcases ha with rfl | ha <;> rcases hc with rfl | hc
              · exact absurd rfl hne
              · exact absurd eu2 ha2
              · exact absurd eu2 hc2
              · exact q7 a ha c hc hne ha2 hc2 hr
    | false =>
      have hu2ne : u.w.r ≠ 2 := fun e => by rw [e, Nat.beq_refl] at hu2; simp at hu2
      rw [hu2] at hp; dsimp only at hp
      cases hu0 : Nat.beq u.w.r 0 with
      | true =>
        have eu0 : u.w.r = 0 := Nat.eq_of_beq_eq_true hu0
        rw [hu0] at hp; dsimp only at hp
        cases hs0 : scan (ho u) z0 with
        | true => rw [hs0] at hp; simp at hp
        | false =>
          rw [hs0] at hp; dsimp only at hp
          cases hs3 : scan (ho u) z3 with
          | true => rw [hs3] at hp; simp at hp
          | false =>
            rw [hs3] at hp; dsimp only at hp
            obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := ih (u :: z0) z3 hp
            refine ⟨fun a ha ha2 c hc => ?_, fun a ha ha2 c hc => ?_, fun a ha ha0 c hc => ?_, fun a ha ha0 c hc => ?_, fun a ha ha2 ha0 c hc => ?_, fun a ha c hc hne hr => ?_, fun a ha c hc hne ha2 hc2 hr => ?_⟩
            · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact absurd ha2 hu2ne; exact q1 a ha ha2 c (by simp [hc])
            · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact absurd ha2 hu2ne; exact q2 a ha ha2 c hc
            · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact scan_false hs0 c hc; exact q3 a ha ha0 c (by simp [hc])
            · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact scan_false hs3 c hc; exact q4 a ha ha0 c hc
            · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact absurd eu0 ha0; exact q5 a ha ha2 ha0 c (by simp [hc])
            · simp only [List.mem_cons] at ha hc; rcases ha with rfl | ha <;> rcases hc with rfl | hc
              · exact absurd rfl hne
              · exact Or.inr (q1 c hc (hr.resolve_left hu2ne) a (by simp))
              · exact Or.inl (q1 a ha (hr.resolve_right hu2ne) c (by simp))
              · exact q6 a ha c hc hne hr
            · simp only [List.mem_cons] at ha hc; rcases ha with rfl | ha <;> rcases hc with rfl | hc
              · exact absurd rfl hne
              · by_cases hc0 : c.w.r = 0
                · exact Or.inr (q3 c hc hc0 a (by simp))
                · exact Or.inr (q5 c hc hc2 hc0 a (by simp))
              · by_cases ha0 : a.w.r = 0
                · exact Or.inl (q3 a ha ha0 c (by simp))
                · exact Or.inl (q5 a ha ha2 ha0 c (by simp))
              · exact q7 a ha c hc hne ha2 hc2 hr
      | false =>
        have hu0ne : u.w.r ≠ 0 := fun e => by rw [e, Nat.beq_refl] at hu0; simp at hu0
        rw [hu0] at hp; dsimp only at hp
        cases hs0 : scan (ho u) z0 with
        | true => rw [hs0] at hp; simp at hp
        | false =>
          rw [hs0] at hp; dsimp only at hp
          obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := ih z0 (u :: z3) hp
          refine ⟨fun a ha ha2 c hc => ?_, fun a ha ha2 c hc => ?_, fun a ha ha0 c hc => ?_, fun a ha ha0 c hc => ?_, fun a ha ha2 ha0 c hc => ?_, fun a ha c hc hne hr => ?_, fun a ha c hc hne ha2 hc2 hr => ?_⟩
          · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact absurd ha2 hu2ne; exact q1 a ha ha2 c hc
          · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact absurd ha2 hu2ne; exact q2 a ha ha2 c (by simp [hc])
          · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact absurd ha0 hu0ne; exact q3 a ha ha0 c hc
          · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact absurd ha0 hu0ne; exact q4 a ha ha0 c (by simp [hc])
          · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact scan_false hs0 c hc; exact q5 a ha ha2 ha0 c hc
          · simp only [List.mem_cons] at ha hc; rcases ha with rfl | ha <;> rcases hc with rfl | hc
            · exact absurd rfl hne
            · exact Or.inr (q2 c hc (hr.resolve_left hu2ne) a (by simp))
            · exact Or.inl (q2 a ha (hr.resolve_right hu2ne) c (by simp))
            · exact q6 a ha c hc hne hr
          · simp only [List.mem_cons] at ha hc; rcases ha with rfl | ha <;> rcases hc with rfl | hc
            · exact absurd rfl hne
            · exact Or.inr (q4 c hc (hr.resolve_left hu0ne) a (by simp))
            · exact Or.inl (q4 a ha (hr.resolve_right hu0ne) c (by simp))
            · exact q7 a ha c hc hne ha2 hc2 hr
lemma pairsNP_free {hf ho : V_meta_96977__k14.X → V_meta_96977__k14.X → Bool} {xs : List V_meta_96977__k14.X} (hp : pairsNP hf ho xs = false)
    {a c : V_meta_96977__k14.X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) (hr : a.w.r = 2 ∨ c.w.r = 2) :
    hf a c = false ∨ hf c a = false := (pairsNP_aux xs [] [] hp).2.2.2.2.2.1 a ha c hc hne hr
lemma pairsNP_ord {hf ho : V_meta_96977__k14.X → V_meta_96977__k14.X → Bool} {xs : List V_meta_96977__k14.X} (hp : pairsNP hf ho xs = false)
    {a c : V_meta_96977__k14.X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) (ha2 : a.w.r ≠ 2) (hc2 : c.w.r ≠ 2) (hr : a.w.r = 0 ∨ c.w.r = 0) :
    ho a c = false ∨ ho c a = false := (pairsNP_aux xs [] [] hp).2.2.2.2.2.2 a ha c hc hne ha2 hc2 hr
def CodPor (R : ℕ → ℕ) (last : ℕ) (v : List W) : Prop :=
  (∀ w ∈ v, w.r = 0 ∨ w.r = 2 ∨ w.r = R w.s) ∧
  (∀ w ∈ v, w.r = 2 → w.s = last ∧ last ≠ 0) ∧
  (last ≠ 0 → ∀ w ∈ v, w.s = last → w.r = 2)
inductive HasRun (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → ℕ → Prop
  | zero {k t : ℕ} {S : Finset ℕ} : Live R m T k t S → HasRun R m T k t S 0
  | succ {k t r : ℕ} {d : Bool} {a b : ℕ} {S S1 : Finset ℕ} :
      Bi R d a b S S1 → HasRun R m T k t S1 r → HasRun R m T (k + 1) t S (r + 1)
lemma HasRun.live {R : ℕ → ℕ} {m T k t r : ℕ} {S : Finset ℕ} (h : HasRun R m T k t S r) : Live R m T k t S := by
  induction h with
  | zero hl => exact hl
  | succ hb _ ih => exact hb.live ih
lemma HasRun.le {R : ℕ → ℕ} {m T k t r : ℕ} {S : Finset ℕ} (h : HasRun R m T k t S r) : r ≤ k := by
  induction h with
  | zero _ => exact Nat.zero_le _
  | succ _ _ ih => omega
lemma swap_bi {R : ℕ → ℕ} {d1 d2 : Bool} {u1 v1 a c : ℕ} {S S1 S2 : Finset ℕ}
    (hb1 : Bi R d1 u1 v1 S S1) (hb2 : Bi R d2 a c S1 S2)
    (hg1S : op d1 u1 v1 ∉ S) (hag : a ≠ op d1 u1 v1) (hcg : c ≠ op d1 u1 v1) :
    ∃ S1', Bi R d2 a c S S1' ∧ Bi R d1 u1 v1 S1' S2 := by
  classical
  obtain ⟨huv, U1, eS, eS1, hal1⟩ := hb1
  obtain ⟨hac, U2, eS1', eS2, hal2⟩ := hb2
  set g1 := op d1 u1 v1; set g2 := op d2 a c
  have haS : a ∈ S := by
    have ha1 : a ∈ S1 := by rw [eS1']; simp
    rw [eS1, Finset.mem_insert] at ha1; have := ha1.resolve_left hag
    rw [eS]; simp [this]
  have hcS : c ∈ S := by
    have hc1 : c ∈ S1 := by rw [eS1']; simp
    rw [eS1, Finset.mem_insert] at hc1; have := hc1.resolve_left hcg
    rw [eS]; simp [this]
  have hg1U2 : g1 ∈ U2 := by
    have : g1 ∈ S1 := by rw [eS1]; simp
    rw [eS1', Finset.mem_insert, Finset.mem_insert] at this
    exact (this.resolve_left hag.symm).resolve_left hcg.symm
  let U1' : Finset ℕ := S.filter (fun x => (x ≠ a ∧ x ≠ c) ∨ x ∈ S2 ∨ x = u1 ∨ x = v1)
  let S1' : Finset ℕ := insert g2 U1'
  let U2' : Finset ℕ := insert g2 (U2.erase g1)
  refine ⟨S1', ⟨hac, U1', ?_, rfl, hal2⟩, ⟨huv, U2', ?_, ?_, hal1⟩⟩
  · ext x; simp only [Finset.mem_insert, U1', Finset.mem_filter]
    constructor
    · intro hx; rcases eq_or_ne x a with rfl | hxa; exact Or.inl rfl
      rcases eq_or_ne x c with rfl | hxc; exact Or.inr (Or.inl rfl)
      exact Or.inr (Or.inr ⟨hx, Or.inl ⟨hxa, hxc⟩⟩)
    · rintro (rfl | rfl | ⟨hx, _⟩); exact haS; exact hcS; exact hx
  · ext x; simp only [S1', U1', U2', Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
    rcases eq_or_ne x g2 with rfl | hxg2
    · simp
    · rcases eq_or_ne x u1 with rfl | hxu
      · have : x ∈ S := by rw [eS]; simp
        simp [this]
      · rcases eq_or_ne x v1 with rfl | hxv
        · have : x ∈ S := by rw [eS]; simp
          simp [this]
        · simp only [hxg2, hxu, hxv, false_or, or_false]
          have hSU1 : x ∈ S ↔ x ∈ U1 := by rw [eS]; simp [hxu, hxv]
          constructor
          · rintro ⟨hxS, hcond⟩
            have hne1 : x ≠ g1 := fun e => hg1S (e ▸ hxS)
            have hxS1 : x ∈ S1 := by rw [eS1]; exact Finset.mem_insert_of_mem (hSU1.1 hxS)
            refine ⟨hne1, ?_⟩
            rw [eS1', Finset.mem_insert, Finset.mem_insert] at hxS1
            rcases hcond with ⟨hxa, hxc⟩ | hxS2
            · exact (hxS1.resolve_left hxa).resolve_left hxc
            · rw [eS2, Finset.mem_insert] at hxS2; exact hxS2.resolve_left hxg2
          · rintro ⟨hne1, hxU2⟩
            have hxS1 : x ∈ S1 := by rw [eS1']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxU2)
            rw [eS1, Finset.mem_insert] at hxS1
            have hxS : x ∈ S := hSU1.2 (hxS1.resolve_left hne1)
            exact ⟨hxS, Or.inr (by rw [eS2]; exact Finset.mem_insert_of_mem hxU2)⟩
  · change S2 = insert g1 U2'
    ext x; simp only [U2', Finset.mem_insert, Finset.mem_erase, eS2]
    rcases eq_or_ne x g1 with rfl | hne
    · simp [hg1U2]
    · simp [hne]
inductive RunPor (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → ℕ → Finset ℕ → Prop
  | stop {last : ℕ} : RunPor R m T last 0 0 {T}
  | bi {last k t : ℕ} {d : Bool} {a b : ℕ} {S S1 : Finset ℕ} :
      Bi R d a b S S1 → (last = 0 ∨ a = last ∨ b = last ∨ last < op d a b) →
      RunPor R m T (op d a b) k t S1 → RunPor R m T last (k + 1) t S
  | un {last k t : ℕ} {a : ℕ} {S S1 : Finset ℕ} :
      Un m a S S1 →
      (∀ k0 d x y S', k + 1 = k0 + 1 → Bi R d x y S S' → ¬ Live R m T k0 (t + 1) S') →
      Live R m T k t S1 → RunPor R m T last (k + 1) (t + 1) S
lemma RunPor.live {R : ℕ → ℕ} {m T last k t : ℕ} {S : Finset ℕ} (h : RunPor R m T last k t S) : Live R m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hb _ _ ih => exact hb.live ih
  | un hu _ hl => exact hu.live hl
lemma hasRun_to_runPor {R : ℕ → ℕ} {m T : ℕ} :
    ∀ (r k t last : ℕ) (S : Finset ℕ),
    HasRun R m T k t S r → ¬ HasRun R m T k t S (r + 1) →
    NoShort m T k t (C m (S : Set ℕ)) →
    (last = 0 ∨ ∀ d a b S1, a ≠ last → b ≠ last → k ≥ 1 → r ≥ 1 → Bi R d a b S S1 → HasRun R m T (k - 1) t S1 (r - 1) → last < op d a b) →
    RunPor R m T last k t S := by
  classical
  intro r; induction r with
  | zero =>
    intro k t last S hr hmax _ _
    have hnoBi : ∀ k0 d x y S', k = k0 + 1 → Bi R d x y S S' → ¬ Live R m T k0 t S' := by
      rintro k0 d x y S' rfl hb hl; exact hmax (.succ hb (.zero hl))
    cases hl : hr.live with
    | stop => exact .stop
    | bi hab hal hl1 => exact absurd hl1 (hnoBi _ _ _ _ _ rfl ⟨hab, _, rfl, rfl, hal⟩)
    | un hl1 => exact .un ⟨_, rfl, rfl⟩ hnoBi hl1
  | succ r ih =>
    intro k t last S hr hmax hns hmin
    have hex : ∃ g, ∃ d a b S1, op d a b = g ∧ Bi R d a b S S1 ∧ HasRun R m T (k - 1) t S1 r := by
      cases hr with | succ hb hr1 => exact ⟨_, _, _, _, _, rfl, hb, hr1⟩
    let g1 := Nat.find hex
    obtain ⟨d1, u1, v1, S1, eg1, hb1, hr1⟩ := Nat.find_spec hex
    have hk1 : k = (k - 1) + 1 := by cases hr; simp
    have hcond : last = 0 ∨ u1 = last ∨ v1 = last ∨ last < op d1 u1 v1 := by
      rcases hmin with rfl | hmin; · exact Or.inl rfl
      by_cases hu : u1 = last; · exact Or.inr (Or.inl hu)
      by_cases hv : v1 = last; · exact Or.inr (Or.inr (Or.inl hv))
      exact Or.inr (Or.inr (Or.inr (hmin d1 u1 v1 S1 hu hv (by omega) (by omega) hb1 hr1)))
    have hmax1 : ¬ HasRun R m T (k - 1) t S1 (r + 1) := fun h => hmax (by rw [hk1]; exact .succ hb1 h)
    have hns1 : NoShort m T (k - 1) t (C m (S1 : Set ℕ)) := (hb1.min hr1.live (by rw [← hk1]; exact hns)).2
    have hg1S : op d1 u1 v1 ∉ S := fun h => hb1.fresh hr1.live (by rw [← hk1]; exact hns) (sub_C _ _ (by simpa using h))
    have hmin1 : op d1 u1 v1 = 0 ∨ ∀ d a b S2, a ≠ op d1 u1 v1 → b ≠ op d1 u1 v1 → k - 1 ≥ 1 → r ≥ 1 → Bi R d a b S1 S2 → HasRun R m T (k - 1 - 1) t S2 (r - 1) → op d1 u1 v1 < op d a b := by
      right; intro d2 a c S2 ha hc hk2 hr2 hb2 hr2'
      obtain ⟨S1', hb2', hb1'⟩ := swap_bi hb1 hb2 hg1S ha hc
      have hrun' : HasRun R m T (k - 1) t S1' r := by
        have e1 : k - 1 = (k - 1 - 1) + 1 := by omega
        have e2 : r = (r - 1) + 1 := by omega
        rw [e1, e2]; exact .succ hb1' hr2'
      have hle : g1 ≤ op d2 a c := Nat.find_min' hex ⟨d2, a, c, S1', rfl, hb2', hrun'⟩
      have hne : op d1 u1 v1 ≠ op d2 a c := by
        intro eq
        have hmem1 : op d1 u1 v1 ∈ S1 := by obtain ⟨_, U, _, e2, _⟩ := hb1; rw [e2]; simp
        have e1 : k - 1 = (k - 1 - 1) + 1 := by omega
        have hfr2 : op d2 a c ∉ S1 := fun h => hb2.fresh hr2'.live (e1 ▸ hns1) (sub_C _ _ (by simpa using h))
        exact hfr2 (eq ▸ hmem1)
      omega
    rw [hk1]
    exact .bi hb1 hcond (ih (k - 1) t (op d1 u1 v1) S1 hr1 hmax1 hns1 hmin1)
lemma live_to_runPor {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ}
    (hl : Live R m T k t S) (hns : NoShort m T k t (C m (S : Set ℕ))) : RunPor R m T 0 k t S := by
  classical
  have aux : ∀ n, HasRun R m T k t S (k - n) → ∃ r, HasRun R m T k t S r ∧ ¬ HasRun R m T k t S (r + 1) := by
    intro n; induction n with
    | zero => intro h; exact ⟨k, by simpa using h, fun h1 => by have := h1.le; omega⟩
    | succ n ih =>
      intro h
      by_cases h1 : HasRun R m T k t S (k - n)
      · exact ih h1
      · by_cases hkn : k - (n + 1) + 1 = k - n
        · exact ⟨k - (n + 1), h, by rwa [hkn]⟩
        · exact ih (by have heq : k - (n + 1) = k - n := (by omega); rw [← heq]; exact h)
  obtain ⟨r, hr, hmax⟩ := aux k (by simp; exact .zero hl)
  exact hasRun_to_runPor r k t 0 S hr hmax hns (Or.inl rfl)
lemma live_bi_to_runPor {R : ℕ → ℕ} {m T k0 t : ℕ} {d : Bool} {a b : ℕ} {S S1 : Finset ℕ}
    (hb : Bi R d a b S S1) (hl : Live R m T k0 t S1) (hns : NoShort m T (k0 + 1) t (C m (S : Set ℕ))) :
    ∃ d1 x y S2, Bi R d1 x y S S2 ∧ RunPor R m T (op d1 x y) k0 t S2 := by
  classical
  have aux : ∀ n, HasRun R m T (k0 + 1) t S (k0 + 1 - n) → ∃ r, 1 ≤ r ∧ HasRun R m T (k0 + 1) t S r ∧ ¬ HasRun R m T (k0 + 1) t S (r + 1) := by
    intro n; induction n with
    | zero => intro h; exact ⟨k0 + 1, by omega, by simpa using h, fun h1 => by have := h1.le; omega⟩
    | succ n ih =>
      intro h
      by_cases h1 : HasRun R m T (k0 + 1) t S (k0 + 1 - n)
      · exact ih h1
      · by_cases hkn : k0 + 1 - (n + 1) + 1 = k0 + 1 - n
        · have hge : 1 ≤ k0 + 1 - (n + 1) := by
            by_contra hc; have h0 : k0 + 1 - (n + 1) = 0 := by omega
            have h1' : k0 + 1 - n = 1 := by omega
            exact h1 (by rw [h1']; exact .succ hb (.zero hl))
          exact ⟨k0 + 1 - (n + 1), hge, h, by rwa [hkn]⟩
        · exact ih (by have heq : k0 + 1 - (n + 1) = k0 + 1 - n := (by omega); rw [← heq]; exact h)
  obtain ⟨r, hr1, hr, hmax⟩ := aux k0 (by simp; exact .succ hb (.zero hl))
  cases r with
  | zero => omega
  | succ r =>
    have hp := hasRun_to_runPor (r + 1) (k0 + 1) t 0 S hr hmax hns (Or.inl rfl)
    cases hp with
    | bi hb' _ hr' => exact ⟨_, _, _, _, hb', hr'⟩
    | un _ hnoBi _ => exact absurd hl (hnoBi k0 d a b S1 rfl hb)
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    nodeNP (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v = false ∧
    ∀ s, t = s + 1 → notsC (pos' s) l (fun q z v => tst (pos' s) l (k - s) v (fun y =>
      bif node2 (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => notsC (pos' s) l (fun q' z v => tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q')))
        m g (k - 1 - s - y) v.length z (q + 1) v))) m g (k - s - y) v.length z 0 (frz v) = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => (fun v' => notsC (pos s) l (fun q z v => tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => notsC (pos s) l (fun q' z v => tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q')))
        m g (k - 1 - s - y) v.length z (q + 1) v)) true
        (node2 (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool))) m g (k - s - y) v.length z 0 v')
      (frz v))) true
      (nodeNP (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : nodeNP (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    dsimp only [prd] at h
    cases hp : pos' s <;> simp only [hp, cond_true, cond_false] at h ⊢ <;> exact h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (V_meta_96977__k14.X → V_meta_96977__k14.X → Bool) → List V_meta_96977__k14.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq _ _ _ _ _ _ _ _ _ hs.spok] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma gate_soundO {thr : ℕ} {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hlt : thr < (opW d' a c).s)
    (hp : pair (modeF n e (midO thr f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
  gate_sound_mid X (nr := 0) hs hm hk hd hn hSe hb hl ha hc (modeF_midO hlt (pair_false (hs.spok a ha) (hs.spok c hc) hp d'))
lemma nodeO_bi {thr : ℕ} {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (V_meta_96977__k14.X → V_meta_96977__k14.X → Bool) → List V_meta_96977__k14.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S') (hlt : thr < op d' x y)
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeO thr f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeO_eq _ _ _ _ _ _ _ _ _ _ hs.spok] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_soundO X hs hm hk hd hn hSe hb hl ha hc (by rw [opW_s]; exact hlt) h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_soundO X hs hm hk hd hn hSe hb.symm hl hc ha (by rw [opW_s, op_comm]; exact hlt) h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma node2_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (V_meta_96977__k14.X → V_meta_96977__k14.X → Bool) → List V_meta_96977__k14.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node2 f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 2) ∨ w ∈ v := by
  rw [node2_eq _ _ _ _ _ _ _ _ _ hs.spok] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_mid X (nr := 2) hs hm hk hd hn hSe hb hl ha hc (pair_false (hs.spok a ha) (hs.spok c hc) h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opWR_s], by rw [e, opWR_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_mid X (nr := 2) hs hm hk hd hn hSe hb.symm hl hc ha (pair_false (hs.spok c hc) (hs.spok a ha) h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opWR_s, op_comm], by rw [e, opWR_r]⟩) id⟩
lemma nodeNP_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' last : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    (hR : RR R) (hs : StOk P T l (k + 1) t z v S) (hcod : CodPor R last v)
    (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hpor : last = 0 ∨ x = last ∨ y = last ∨ last < op d' x y)
    (hp : nodeNP f d l m g e n z v = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ CodPor R (op d' x y) r := by
  rw [nodeNP_eq _ _ _ _ _ _ _ _ _ hs.spok] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  have hneX : mkx d l (wst d l v) a ≠ mkx d l (wst d l v) c := fun e => hb.1 (congrArg V_meta_96977__k14.X.s e)
  have hsD := hs.dem2_ok
  have haD : dem2W a ∈ dem2 v := by rw [dem2_eq]; exact List.mem_map_of_mem ha
  have hcD : dem2W c ∈ dem2 v := by rw [dem2_eq]; exact List.mem_map_of_mem hc
  have hnD : n = (dem2 v).length := by rw [hn, dem2_len]
  have hfr : (opW d' a c).s ≠ 0 := fun e => hb.fresh hl hm.2 (by rw [← opW_s, e]; simp [C])
  have hfr' : op d' a.s c.s ≠ 0 := by rwa [← opW_s]
  have hmem_cod : ∀ {r : List W}, (∀ w ∈ r, (w.s = op d' a.s c.s ∧ w.r = 2) ∨ w ∈ dem2 v) →
      (∀ w ∈ dem2 v, w.s ≠ op d' a.s c.s) → CodPor R (op d' a.s c.s) r := by
    intro r hr hosD
    refine ⟨fun w hw => ?_, fun w hw hw2 => ?_, fun _ w hw hws => ?_⟩
    · rcases hr w hw with ⟨_, e2⟩ | hwD
      · exact Or.inr (Or.inl e2)
      · obtain ⟨w0, hw0, rfl⟩ := dem2_mem hwD
        rcases dem2W_r w0 with h0 | h0
        · exact Or.inl h0
        · rw [h0, dem2W_s]; exact hcod.1 w0 hw0
    · rcases hr w hw with ⟨e1, _⟩ | hwD
      · exact ⟨e1, hfr'⟩
      · obtain ⟨w0, _, rfl⟩ := dem2_mem hwD; exact absurd hw2 (dem2W_ne2 w0)
    · rcases hr w hw with ⟨_, e2⟩ | hwD
      · exact e2
      · exact absurd hws (hosD w hwD)
  have hosD : ∀ w ∈ dem2 v, w.s ≠ op d' a.s c.s := fun w hw e => hb.fresh hl hm.2 (by
    rw [← e]; exact sub_C _ _ (by simpa using hsD.rep.mem.2 ⟨w, hw, rfl⟩))
  have finish_free : pair (modeF n e (midR 2 f m g e (Nat.pred n) z (dem2 v))) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨
      pair (modeF n e (midR 2 f m g e (Nat.pred n) z (dem2 v))) (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false →
      ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ CodPor R (op d' a.s c.s) r := by
    rintro (h | h)
    · have hp' := pair_false (hs.spok a ha) (hs.spok c hc) h d'
      have eop : opW d' (dem2W a) (dem2W c) = opW d' a c := by cases d' <;> simp [opW, opWR, dem2W_s, dem2W_a, dem2W_b, dem2W_p, dem2W_q]
      rw [← modeF_midR_dem2W, ← dem2_wst, ← eop] at hp'
      have hbd' : Bi R d' (dem2W a).s (dem2W c).s S S' := by simpa [dem2W_s] using hb
      have hhp' : modeF n e (midR 2 f m g e (Nat.pred n) z (dem2 v)) (dem2W a) (dem2W c)
          (Nat.beq (dfc d d' l (wst d l (dem2 v)) (dem2W a) (dem2W c)) 0)
          (Nat.beq (dfc d d' l (wst d l (dem2 v)) (dem2W c) (dem2W a)) 0)
          (opW d' (dem2W a) (dem2W c)).s (opW d' (dem2W a) (dem2W c)).p (opW d' (dem2W a) (dem2W c)).q
          (opW d' (dem2W a) (dem2W c)).a (opW d' (dem2W a) (dem2W c)).b = false := by
        simpa [dfc, dem2W_s, dem2_wst] using hp'
      obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_mid X (nr := 2) hsD hm hk hd hnD hSe hbd' hl haD hcD hhp'
      exact ⟨z', r, h1, h2, hmem_cod (fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opWR_s, dem2W_s, dem2W_s], by rw [e, opWR_r]⟩) id) hosD⟩
    · have hp' := pair_false (hs.spok c hc) (hs.spok a ha) h d'
      have eop : opW d' (dem2W c) (dem2W a) = opW d' c a := by cases d' <;> simp [opW, opWR, dem2W_s, dem2W_a, dem2W_b, dem2W_p, dem2W_q]
      rw [← modeF_midR_dem2W, ← dem2_wst, ← eop] at hp'
      have hbd' : Bi R d' (dem2W c).s (dem2W a).s S S' := by simpa [dem2W_s] using hb.symm
      have hhp' : modeF n e (midR 2 f m g e (Nat.pred n) z (dem2 v)) (dem2W c) (dem2W a)
          (Nat.beq (dfc d d' l (wst d l (dem2 v)) (dem2W c) (dem2W a)) 0)
          (Nat.beq (dfc d d' l (wst d l (dem2 v)) (dem2W a) (dem2W c)) 0)
          (opW d' (dem2W c) (dem2W a)).s (opW d' (dem2W c) (dem2W a)).p (opW d' (dem2W c) (dem2W a)).q
          (opW d' (dem2W c) (dem2W a)).a (opW d' (dem2W c) (dem2W a)).b = false := by
        simpa [dfc, dem2W_s, dem2_wst] using hp'
      obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_mid X (nr := 2) hsD hm hk hd hnD hSe hbd' hl hcD haD hhp'
      exact ⟨z', r, h1, h2, hmem_cod (fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opWR_s, dem2W_s, dem2W_s, op_comm], by rw [e, opWR_r]⟩) id) hosD⟩
  by_cases h2 : a.r = 2 ∨ c.r = 2
  · exact finish_free (pairsNP_free hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) hneX h2)
  · push Not at h2
    have hr0 : a.r = 0 ∨ c.r = 0 := by
      by_contra h0; push Not at h0
      have h1 : a.r = R a.s := ((hcod.1 a ha).resolve_left h0.1).resolve_left h2.1
      have h2' : c.r = R c.s := ((hcod.1 c hc).resolve_left h0.2).resolve_left h2.2
      exact hR _ _ _ (by rw [← h1]; exact h0.1) (by rw [← h2']; exact h0.2) hb.2.choose_spec.2.2
    have hlt : last2 v < op d' a.s c.s := by
      rcases hpor with rfl | rfl | rfl | hlt
      · rw [last2_eq_zero (fun w hw hw2 => (hcod.2.1 w hw hw2).2 rfl)]; omega
      · by_cases hl0 : a.s = 0
        · rw [last2_eq_zero (fun w hw hw2 => (hcod.2.1 w hw hw2).2 hl0)]; omega
        · exact absurd (hcod.2.2 hl0 a ha rfl) h2.1
      · by_cases hl0 : c.s = 0
        · rw [last2_eq_zero (fun w hw hw2 => (hcod.2.1 w hw hw2).2 hl0)]; omega
        · exact absurd (hcod.2.2 hl0 c hc rfl) h2.2
      · have := last2_le (fun w hw hw2 => (hcod.2.1 w hw hw2).1); omega
    rcases pairsNP_ord hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) hneX h2.1 h2.2 hr0 with h | h
    · have hp' := modeF_midO2 (by simpa [opW_s] using hlt) (pair_false (hs.spok a ha) (hs.spok c hc) h d')
      have eop : opW d' (dem2W a) (dem2W c) = opW d' a c := by cases d' <;> simp [opW, opWR, dem2W_s, dem2W_a, dem2W_b, dem2W_p, dem2W_q]
      rw [← modeF_midR_dem2W, ← dem2_wst, ← eop] at hp'
      have hbd' : Bi R d' (dem2W a).s (dem2W c).s S S' := by simpa [dem2W_s] using hb
      have hhp' : modeF n e (midR 2 f m g e (Nat.pred n) z (dem2 v)) (dem2W a) (dem2W c)
          (Nat.beq (dfc d d' l (wst d l (dem2 v)) (dem2W a) (dem2W c)) 0)
          (Nat.beq (dfc d d' l (wst d l (dem2 v)) (dem2W c) (dem2W a)) 0)
          (opW d' (dem2W a) (dem2W c)).s (opW d' (dem2W a) (dem2W c)).p (opW d' (dem2W a) (dem2W c)).q
          (opW d' (dem2W a) (dem2W c)).a (opW d' (dem2W a) (dem2W c)).b = false := by
        simpa [dfc, dem2W_s, dem2_wst] using hp'
      obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_mid X (nr := 2) hsD hm hk hd hnD hSe hbd' hl haD hcD hhp'
      exact ⟨z', r, h1, h2, hmem_cod (fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opWR_s, dem2W_s, dem2W_s], by rw [e, opWR_r]⟩) id) hosD⟩
    · have hp' := modeF_midO2 (by simpa [opW_s, op_comm] using hlt) (pair_false (hs.spok c hc) (hs.spok a ha) h d')
      have eop : opW d' (dem2W c) (dem2W a) = opW d' c a := by cases d' <;> simp [opW, opWR, dem2W_s, dem2W_a, dem2W_b, dem2W_p, dem2W_q]
      rw [← modeF_midR_dem2W, ← dem2_wst, ← eop] at hp'
      have hbd' : Bi R d' (dem2W c).s (dem2W a).s S S' := by simpa [dem2W_s] using hb.symm
      have hhp' : modeF n e (midR 2 f m g e (Nat.pred n) z (dem2 v)) (dem2W c) (dem2W a)
          (Nat.beq (dfc d d' l (wst d l (dem2 v)) (dem2W c) (dem2W a)) 0)
          (Nat.beq (dfc d d' l (wst d l (dem2 v)) (dem2W a) (dem2W c)) 0)
          (opW d' (dem2W c) (dem2W a)).s (opW d' (dem2W c) (dem2W a)).p (opW d' (dem2W c) (dem2W a)).q
          (opW d' (dem2W c) (dem2W a)).a (opW d' (dem2W c) (dem2W a)).b = false := by
        simpa [dfc, dem2W_s, dem2_wst] using hp'
      obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_mid X (nr := 2) hsD hm hk hd hnD hSe hbd' hl hcD haD hhp'
      exact ⟨z', r, h1, h2, hmem_cod (fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opWR_s, dem2W_s, dem2W_s, op_comm], by rw [e, opWR_r]⟩) id) hosD⟩
lemma mv_sound {R : ℕ → ℕ} (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ {R' : ℕ → ℕ} {last' : ℕ}, RR R' → ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → CodPor R' last' v → ∀ k' ≤ k, RunPor R' m T last' k' t S → NoShort m T k' t (C m (S : Set ℕ)) → False)
    {k t z y last : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : CodPor R last v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, RunPor R m T last k' t S → NoShort m T k' t (C m (S : Set ℕ)) → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hpor hns hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  cases hpor with
  | stop =>
    have := hs.rep.card; simp at this; omega
  | bi hb hcond hpor1 =>
    rename_i k0 d a b S1
    have hl := hpor1.live
    have hm : Min R m T (k0 + 1) t S := ⟨hb.live hl, hns⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hcod'⟩ := nodeNP_bi X hR hs hcod hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl hcond hA
    exact hF hR _ _ _ _ _ hf hst hcod' k0 (by simpa using hk) hpor1 (hb.min hl hns).2
  | un hu0 hnoBi hl0 =>
    rename_i k0_u t0_u a0_u S1_u
    have hm : Min R m T (k0_u + 1) (t0_u + 1) S := ⟨hu0.live hl0, hns⟩
    classical
    let R1 : ℕ → ℕ := fun x => if x ∈ S then 3 else 0
    have hR1 : RR R1 := by
      intro d' x y hx hy hal
      have hx' : x ∈ S := by by_contra h'; simp [R1, h'] at hx
      have hy' : y ∈ S := by by_contra h'; simp [R1, h'] at hy
      simp only [Al, R1, if_pos hx', if_pos hy'] at hal
      cases d' <;> simp at hal
    have hR1_2 : ∀ d' x y, (R1 x = 0 ∨ R1 y = 0) → Al R1 d' x y := by
      intro d' x y hxy; unfold Al; rcases hxy with h | h <;> rw [h] <;> cases d' <;> simp
    have hcodF : ∀ w ∈ frz v, w.r = R1 w.s ∧ w.r ≠ 2 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := frz_mem hw
      have hws : w0.s ∈ S := hs.rep.mem.2 ⟨w0, hw0, rfl⟩
      exact ⟨by simp [R1, hws], by simp⟩
    rcases first_move (k0_u + 1) (t0_u + 1) S hm (by omega) with
      ⟨k0, d, a, b, S1, hk0, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, hk0, ht0, hu, hb, hl⟩ |
      ⟨k0, t0, a, a', d, S1, S2, S3, hk0, ht0, hu, hne, hu', hb, hl⟩
    · exact hnoBi k0 d a b S1 hk0 hb hl
    · have ek : k0_u = k0 + 1 := by omega
      have et : t0 = t0_u := by omega
      subst ek et
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have hl1 := hb.live hl
      have hfS : a ^^^ m ∉ S := fun h => hu.fresh hl1 hm.2 (sub_C _ _ (by simpa using h))
      have hmW1 : NoShort m T (k0 + 1) t0 (C m ({x | R1 x ≠ 0} ∪ (S1 : Set ℕ))) := by
        intro q u hu' hq hqt hsol
        refine hm.2 (q + 1) (u + 1) (by omega) (by omega) (by omega) (.un (a := a) (sub_C _ _ (by simpa using hu.sub.1)) (hsol.widen ?_))
        rintro x ((hx | hx) | hx)
        · have hxS : x ∈ S := by by_contra h'; simp [R1, h'] at hx
          exact Or.inr (Or.inl hxS)
        · have hsub := hu.sub.2 hx; simp only [Finset.mem_insert] at hsub
          rcases hsub with rfl | hsub
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsub)
        · exact Or.inr (Or.inr hx)
      have hba : R1 (a ^^^ m) = 0 ∨ R1 c = 0 := Or.inl (by simp [R1, hfS])
      rcases frontR_bi hR1_2 hba hb hl hmW1 with hl' | ⟨k1, d', x, y, S1', hk1, hx, hy', hb1, hl1'⟩
      · have hb1 : Bi R1 d (a ^^^ m) c S1 S2 := by
          obtain ⟨hab, U, e1, e2, _⟩ := hb
          exact ⟨hab, U, e1, e2, hR1_2 _ _ _ (Or.inl (by simp [R1, hfS]))⟩
        obtain ⟨d1, x1, y1, S2', hb1', hpor2⟩ := live_bi_to_runPor hb1 hl' (hu.min hl1 hm.2).2
        have hhl2 := hpor2.live
        have hxy1 : x1 = a ^^^ m ∨ y1 = a ^^^ m := by
          by_contra hne'
          push Not at hne'
          have hxS : x1 ∈ S := by
            have := hu.sub.2 hb1'.sub.1; simp only [Finset.mem_insert] at this; exact this.resolve_left hne'.1
          have hyS : y1 ∈ S := by
            have := hu.sub.2 hb1'.sub.2.1; simp only [Finset.mem_insert] at this; exact this.resolve_left hne'.2
          exact hR1 d1 x1 y1 (by simp [R1, hxS]) (by simp [R1, hyS]) hb1'.2.choose_spec.2.2
        have hsF := hs.frz
        obtain ⟨wa, hwa, rfl⟩ := hsF.rep.mem.1 hu.sub.1
        have h2 := hN t0 rfl
        obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := notsC_sound X (k := k + 1) hsF hm (by omega) (frz_len v).symm (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) h2
        have hm1 : Min R1 m T (k0 + 1) t0 S1 := ⟨hb1'.live hhl2, (hu.min hl1 hm.2).2⟩
        obtain ⟨y1_, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
        have hf1 := (hF1 _).symm.trans hf1
        beta_reduce at hf1
        rw [Bool.cond_eq_ite] at hf1
        split_ifs at hf1 with hf2
        rw [Bool.not_eq_true] at hf2
        have hstep : ∃ z' r, F k t0 z' r = false ∧ StOk P T l k t0 z' r S2' ∧ ∀ w ∈ r, (w.s = op d1 x1 y1 ∧ w.r = 2) ∨ w ∈ r1 := by
          rcases hxy1 with rfl | rfl
          · exact node2_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1' hhl2 hy1) hb1' hhl2 (fun h xs hp a c ha hc hax hcy hxs => by
              subst hxs
              exact Or.inl (pairsP_false (by rw [List.map_map]; simpa [Function.comp_def, mkx] using hst1.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb1'.1 (by rw [← hcy, ← e]; rfl)))) hf2
          · obtain ⟨z', r, hf, hst, hmem⟩ := node2_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1'.symm hhl2 hy1) hb1'.symm hhl2 (fun h xs hp a c ha hc hax hcy hxs => by
              subst hxs
              exact Or.inl (pairsP_false (by rw [List.map_map]; simpa [Function.comp_def, mkx] using hst1.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb1'.symm.1 (by rw [← hcy, ← e]; rfl)))) hf2
            exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun ⟨e1, e2⟩ => ⟨by rw [e1, op_comm], e2⟩) id⟩
        obtain ⟨z', r, hf, hst, hmem⟩ := hstep
        have hfr1 : op d1 x1 y1 ≠ 0 := fun e => hb1'.fresh hhl2 hm1.2 (by rw [e]; simp [C])
        have hos1 : ∀ w ∈ r1, w.s ≠ op d1 x1 y1 := fun w hw e => hb1'.fresh hhl2 hm1.2 (by
          rw [← e]; exact sub_C _ _ (by simpa using hst1.rep.mem.2 ⟨w, hw, rfl⟩))
        have hr1_ne2 : ∀ w ∈ r1, w.r ≠ 2 := fun w hw => by
          rcases hmem1 w hw with rfl | hwF
          · simp [notW]
          · exact (hcodF w hwF).2
        have hcod2 : CodPor R1 (op d1 x1 y1) r := by
          refine ⟨fun w hw => ?_, fun w hw hw2 => ?_, fun _ w hw hws => ?_⟩
          · rcases hmem w hw with ⟨_, e2⟩ | hw1
            · exact Or.inr (Or.inl e2)
            · rcases hmem1 w hw1 with rfl | hwF
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (hcodF w hwF).1)
          · rcases hmem w hw with ⟨e1, _⟩ | hw1
            · exact ⟨e1, hfr1⟩
            · exact absurd hw2 (hr1_ne2 w hw1)
          · rcases hmem w hw with ⟨_, e2⟩ | hw1
            · exact e2
            · exact absurd hws (hos1 w hw1)
        exact hF hR1 _ _ _ _ _ hf hst hcod2 k0 (by simpa using hk) hpor2 (hb1'.min hhl2 hm1.2).2
      · have hxS : x ∈ S := by by_contra h'; simp [R1, h'] at hx
        have hyS : y ∈ S := by by_contra h'; simp [R1, h'] at hy'
        obtain ⟨S', hbC, hlC⟩ := comm_un_bi hu hfS (fun e => hfS (e ▸ hxS)) (fun e => hfS (e ▸ hyS)) hb1 hl1'
        exact hnoBi (k1 + 1) d' x y S' (by omega) hbC hlC
    · have ek : k0_u = k0 + 2 := by omega
      have et : t0_u = t0 + 1 := by omega
      subst ek et
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      have hl1 := hb.live hl
      have hl2 := hu'.live hl1
      have hfS : a ^^^ m ∉ S := fun h => hu.fresh hl2 hm.2 (sub_C _ _ (by simpa using h))
      have hfS1 : a' ^^^ m ∉ S1 := fun h => hu'.fresh hl1 (hu.min hl2 hm.2).2 (sub_C _ _ (by simpa using h))
      have hfS' : a' ^^^ m ∉ S := by
        intro hmem
        have hne_a : a' ^^^ m ≠ a := by
          intro eq; apply hne
          have := congrArg (· ^^^ m) eq
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
          exact this
        obtain ⟨U, eS, eS1⟩ := hu
        rw [eS, Finset.mem_insert] at hmem
        rcases hmem with h1 | h1
        · exact hne_a h1
        · exact hfS1 (by rw [eS1]; simp [h1])
      have hmW2 : NoShort m T (k0 + 1) t0 (C m ({x | R1 x ≠ 0} ∪ (S2 : Set ℕ))) := by
        intro q u hu1 hq hqt hsol
        refine hm.2 (q + 2) (u + 2) (by omega) (by omega) (by omega)
          (.un (a := a) (sub_C _ _ (by simpa using hu.sub.1))
            (.un (a := a') (by
              have h1 := hu.sub.2 hu'.sub.1; simp only [Finset.mem_insert] at h1
              rcases h1 with rfl | h1
              · exact Or.inl rfl
              · exact Or.inr (sub_C _ _ (by simpa using h1))) (hsol.widen ?_)))
        rintro x ((hx | hx) | hx)
        · have hxS : x ∈ S := by by_contra h'; simp [R1, h'] at hx
          exact Or.inr (Or.inr (Or.inl hxS))
        · have hsub2 := hu'.sub.2 hx; simp only [Finset.mem_insert] at hsub2
          rcases hsub2 with rfl | hsub2
          · exact Or.inl rfl
          · have hsub1 := hu.sub.2 hsub2; simp only [Finset.mem_insert] at hsub1
            rcases hsub1 with rfl | hsub1
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl hsub1))
        · exact Or.inr (Or.inr (Or.inr hx))
      have hba : R1 (a ^^^ m) = 0 ∨ R1 (a' ^^^ m) = 0 := Or.inl (by simp [R1, hfS])
      rcases frontR_bi hR1_2 hba hb hl hmW2 with hl' | ⟨k1, d', x, y, S2', hk1, hx, hy', hb2, hl2'⟩
      · have hb1 : Bi R1 d (a ^^^ m) (a' ^^^ m) S2 S3 := by
          obtain ⟨hab, U, e1, e2, _⟩ := hb
          exact ⟨hab, U, e1, e2, hR1_2 _ _ _ (Or.inl (by simp [R1, hfS]))⟩
        have hsF := hs.frz
        obtain ⟨wa, hwa, rfl⟩ := hsF.rep.mem.1 hu.sub.1
        have h2 := hN (t0 + 1) rfl
        obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := notsC_sound X (k := k + 2) hsF hm (by omega) (frz_len v).symm (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) h2
        have hm1 : Min R1 m T (k0 + 2) (t0 + 1) S1 := ⟨hu'.live (hb1.live hl'), (hu.min hl2 hm.2).2⟩
        obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
        have hf1 := (hF1 _).symm.trans hf1
        beta_reduce at hf1
        rw [Bool.cond_eq_ite] at hf1
        split_ifs at hf1 with hf2
        obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
        obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := notsC_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' (hb1.live hl') hy1) hu' (hb1.live hl') hwa' (by omega) hf1
        have hm2 : Min R1 m T (k0 + 1) t0 S2 := ⟨hb1.live hl', (hu'.min (hb1.live hl') hm1.2).2⟩
        obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
        have hf3 := (hF3 _).symm.trans hf3
        beta_reduce at hf3
        obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb1 hl' hy2) hb1 hl' (fun h xs hp a c ha hc hax hcy hxs => by
          subst hxs
          exact Or.inl (pairsQ_false (by rw [List.map_map]; simpa [Function.comp_def, mkx] using hst2.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
        have hcod3 : CodPor R1 0 r := by
          refine ⟨fun w hw => ?_, fun w hw hw2 => ?_, fun h => absurd rfl h⟩
          · rcases hmem w hw with ⟨_, e0⟩ | hw2'
            · exact Or.inl e0
            · rcases hmem2 w hw2' with rfl | hw1
              · exact Or.inl rfl
              · rcases hmem1 w hw1 with rfl | hwF
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (hcodF w hwF).1)
          · rcases hmem w hw with ⟨_, e0⟩ | hw2'
            · omega
            · rcases hmem2 w hw2' with rfl | hw1
              · simp [notW] at hw2
              · rcases hmem1 w hw1 with rfl | hwF
                · simp [notW] at hw2
                · exact absurd hw2 (hcodF w hwF).2
        have hns3 := (hb1.min hl' hm2.2).2
        exact hF hR1 _ _ _ _ _ hf hst hcod3 k0 (by simpa using hk) (live_to_runPor hl' hns3) hns3
      · have hxS : x ∈ S := by by_contra h'; simp [R1, h'] at hx
        have hyS : y ∈ S := by by_contra h'; simp [R1, h'] at hy'
        obtain ⟨S1', hb1', hl1'⟩ := comm_un_bi hu' hfS1 (fun e => hfS' (e ▸ hxS)) (fun e => hfS' (e ▸ hyS)) hb2 hl2'
        obtain ⟨S', hbC, hlC⟩ := comm_un_bi hu hfS (fun e => hfS (e ▸ hxS)) (fun e => hfS (e ▸ hyS)) hb1' hl1'
        exact hnoBi (k1 + 2) d' x y S' (by omega) hbC hlC
theorem look_sound : ∀ (fuel : ℕ) {R : ℕ → ℕ} {last : ℕ}, RR R → ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ),
    look l m g fuel k t z v = false → StOk P T l k t z v S → CodPor R last v →
    ∀ k' ≤ k, RunPor R m T last k' t S → NoShort m T k' t (C m (S : Set ℕ)) → False := by
  intro fuel
  induction fuel with
  | zero => intro R last _ k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro R last hR k t z v S h hs hcod k' hk hpor hns
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hm : Min R m T k' t S := ⟨hpor.live, hns⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR (fun hR' => ih hR') hs hcod hlen hy k' hk hpor hns hyk
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) (hRne2 : ∀ x, R x ≠ 2) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveGt R (max0 v) m T k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveGt R (max0 v) m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ (k0 : ℕ) (d : Bool) (a b : ℕ) (S1 : Finset ℕ), k' = k0 + 1 → R a ≠ 0 → R b ≠ 0 → max0 v < op d a b →
      Bi Z0 d a b S S1 → Live Z0 m T k0 t S1 →
      ∃ z' r, f (k - 1) t z' r = false ∧ StOk P T l (k - 1) t z' r S1 ∧ ∀ w ∈ r, (w.s = op d a b ∧ w.r = 0) ∨ w ∈ v) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, hmW.mono (C_mono Set.subset_union_right)⟩
  rcases frontGt hR hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlt, hb, hl1⟩
  · exact mv_sound X hR (fun hR' => look_sound X K hR') hs ⟨fun w hw => Or.inr (Or.inr (hcod w hw)), fun w hw h2 => absurd ((hcod w hw).symm.trans h2) (hRne2 w.s), fun h => absurd rfl h⟩ hlen h2 k' hk (live_to_runPor hlR hmin.2) hmin.2 (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
    have hfr : R (op d a b) = 0 := by
      by_contra hne
      refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    have hmaxr : max0 r ≤ op d a b := max0_le fun w hw hr0 => by
      rcases hmem w hw with ⟨e1, _⟩ | hwv
      · omega
      · have hle : w.s ≤ max0 v := max0_mem_le hwv hr0
        omega
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) (hl1.mono hmaxr) ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q u hu' hq hqt hs'
      refine hmW (q + 1) u hu' (by omega) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
theorem look1_sound {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) (hRne2 : ∀ x, R x ≠ 2) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveGt R (max0 v) m T k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO (max0 v) (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, hmW.mono (C_mono Set.subset_union_right)⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 hRne2 ih hs hcod hlen hk hl hmW hyk hy2 fun k0 d a b S1 hk' ha hb' hlt hb hl1 => ?_
      subst hk'
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hcard := hs.rep.card
      exact nodeO_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hyk) hb hl1 hlt (fun h xs hp wa wc hwa hwc hax hcy hxs => by
        subst hxs
        have har : wa.r ≠ 0 := by rw [hcod wa hwa, hax]; exact ha
        have hcr : wc.r ≠ 0 := by rw [hcod wc hwc, hcy]; exact hb'
        exact pairs_any hp (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr) (fun e => hb.1 (by rw [← hax, ← hcy]; exact congrArg V_meta_96977__k14.X.s e))) hy1
end sound
noncomputable section
end
noncomputable section
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) (hRne2 : ∀ x, R x ≠ 2) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    (hmax0 : max0 v = 0)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, hmW.mono (C_mono Set.subset_union_right)⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  have hlgt : LiveGt R (max0 v) m T k' t S := by rw [hmax0]; exact hl.toGt0 hmin.2
  refine one_sound X hR hR2 hRne2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 hRne2 (K := K) K) hs hcod (un p0 hp0).1 hk hlgt hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro k0 d a b S1 hk' ha hb' _ hbi hl1
    subst hk'
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hcard := hs.rep.card
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a + b) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    exact node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl1 hyk) hbi hl1 (fun h xs hp wa wc hwa hwc hax hcy hxs => by
      subst hxs
      have har : wa.r ≠ 0 := by rw [hcod wa hwa, hax]; exact ha
      have hcr : wc.r ≠ 0 := by rw [hcod wc hwc, hcy]; exact hb'
      have hpw := pairsC_false hp
      have : Std.Symm (fun u w : V_meta_96977__k14.X => hb p.1 (u.s + w.s) = true → (h u w = false ∨ h w u = false)) :=
        ⟨fun u w h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
      exact (hpw.imp (S := fun u w => hb p.1 (u.s + w.s) = true → (h u w = false ∨ h w u = false)) fun h e => Or.inl (h e)).forall
        (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr)
        (fun e => hbi.1 (by rw [← hax, ← hcy]; exact congrArg V_meta_96977__k14.X.s e)) (by change hb p.1 (wa.s + wc.s) = true; rw [hax, hcy]; exact hpb)) (or_false' X (un2 p hpM)).1
end sound
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl l P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimumS {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : NoShort (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, lower.mono (C_mono hSW)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S := Or.inl rfl
  obtain ⟨a1, a2, a3⟩ := avl_spec (lz Z) (PZ Q) (mz Z) (rawL [])
  set v := (avl (lz Z) (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _ _
  have hcod : ∀ w ∈ v, w.r = RZ [] Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ [] Z := ⟨x, hx, rfl⟩
    change 3 = RZ [] Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
    have hspok : ∀ w ∈ v, SpOk (lz Z) w := fun w hw => by obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_spok _ _ _
    refine ⟨hrep, hwok, hgood, hspok, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  have hmax0 : max0 v = 0 := max0_zero fun w hw => by obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); simp [mkW, mkWC]
  refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) (fun x => by simp only [RZ]; split_ifs <;> omega) hMf all hst hcod hmax0 (by omega) hl ?_
  intro q u hu hq hqt hs
  rw [RZ_set] at hs
  refine lower q u hu hq hqt (hs.widen ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx

lemma rejectMinimum {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false) : False :=
  rejectMinimumS hp hL hk hI hSW hl (NoShort.of_sol lower) M hMf hchk

end BinarySearch
lemma Steps.signCount {m T q u S} (h : Steps m T q u S) : u ≤ q := by
  induction h <;> omega

noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  BinarySearch.chk E (Q.map fun e => (e.1, e.2 - t)) Z K t H ph
lemma pOk_map (Z : ℕ) (Q : List (ℕ × ℕ)) (t : ℕ) : pOk Z (Q.map fun e => (e.1, e.2 - t)) = pOk Z Q := by
  simp only [pOk, List.all_map]; rfl
theorem imp_of_live {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15)
    (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : False := by
  rcases hE with rfl | ⟨e0, he0, _⟩
  swap
  · simp [six] at he0
  have hp' := hp
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ [] Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hlow : NoShort (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)) := NoShort.of_sol hmin
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, hlow.mono hCS⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ [] Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  rcases hb with ⟨e, he, hle⟩ | ⟨M, hMf, hchk⟩
  · have hproj : mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
      obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
      exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
    have htk := hm.size.2
    obtain ⟨q', hq', hs'⟩ := hm.const hproj.1 (by rw [tz_sub hproj.1]; exact hproj.2.1) (by rw [tz_sub hproj.1]; exact hproj.2.2)
    rw [tz_sub hproj.1] at hs'
    exact hI e he q' (by omega) (hs'.mono le_rfl (C_mono (Im_WZ hproj.1 hSW)))
  · have hchk' : ∀ p ∈ M, BinarySearch.chk [] (Q.map fun e => (e.1, e.2 - t)) Z (L - 1) t p.1 p.2 = false := hchk
    refine BinarySearch.rejectMinimumS (by rw [pOk_map]; exact hp') hL hk ?_ hSW hl hlow M hMf hchk'
    intro e' he' q u hu hq hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    have huq := hs.signCount
    exact hI e he q (by simp only at hq; omega) hs.sol
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S :=
    ⟨hl, (NoShort.of_sol fun q' hq' => Nat.find_min hex (by omega)).mono (by rintro x (hx | hx); exact hS hx; exact Or.inr hx)⟩
  have htk := hm.size.2
  exact imp_of_live hE hp hL hI (by omega) hS hl (fun q' hq' => Nat.find_min hex (by omega))
    (hb.imp id (fun h => h t (by omega)))
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {E A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp E e.1 e.2) (hb : ∀ e ∈ B, Imp E e.1 e.2) : ∀ e ∈ A ++ B, Imp E e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
noncomputable def okS (T : List (ℕ × ℕ)) (Z K : ℕ) (p : ℕ × ℕ × ℕ) : Bool := !chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M : List (ℕ × ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) := (M.filter (fun p => Nat.beq p.1 t)).map Prod.snd
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool := pOk Z (pr T Z) && Nat.ble L 15 && (List.range L).all (fun t => mFull (selT M t))
lemma imp_run {T : List (ℕ × ℕ)} {Z L : ℕ} (M : List (ℕ × ℕ × ℕ)) (hT : ∀ e ∈ T, Imp [] e.1 e.2) (hp : okP T Z L M = true) (h : M.all (okS T Z (L - 1)) = true) : Imp [] Z L := by
  simp only [okP, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hp
  refine imp_of (Or.inl rfl) hp.1.1 (Nat.le_of_ble_eq_true hp.1.2) (fun e he => hT e (List.mem_of_mem_filter he)) (Or.inr fun t ht => ⟨selT M t, hp.2 t ht, fun p hq => ?_⟩)
  simp only [selT, List.mem_map, List.mem_filter] at hq
  obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hq
  have h1 := List.all_eq_true.1 h q hq1
  have h2 : q.1 = t := Nat.eq_of_beq_eq_true hq2
  simp only [okS, Bool.not_eq_true'] at h1
  rw [← h2]; exact h1
def cut0 : List (ℕ × ℕ) := []
lemma bounds0 : ∀ e ∈ cut0, Imp [] e.1 e.2 := by simp [cut0]
def face1part0 : List (ℕ × ℕ) := [(25,4), (42,4), (52,3), (74,4), (84,3), (88,4), (100,3), (104,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part0Test : face1part0.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part0Bound : ∀ e ∈ face1part0, Imp [] e.1 e.2 := okAll face1part0Test bounds0
def face1part1 : List (ℕ × ℕ) := [(112,3), (138,4), (148,2), (152,3), (162,3), (164,2), (168,4), (176,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part1Test : face1part1.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part1Bound : ∀ e ∈ face1part1, Imp [] e.1 e.2 := okAll face1part1Test bounds0
def face1part2 : List (ℕ × ℕ) := [(194,3), (196,2), (200,6), (208,4), (224,4), (261,4), (265,3), (273,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part2Test : face1part2.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part2Bound : ∀ e ∈ face1part2, Imp [] e.1 e.2 := okAll face1part2Test bounds0
def face1part3 : List (ℕ × ℕ) := [(276,2), (280,4), (292,2), (296,3), (304,2), (324,2), (328,4), (336,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part3Test : face1part3.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part3Bound : ∀ e ∈ face1part3, Imp [] e.1 e.2 := okAll face1part3Test bounds0
def face1part4 : List (ℕ × ℕ) := [(352,4), (392,3), (400,3), (416,3), (448,4), (521,3), (522,4), (529,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part4Test : face1part4.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part4Bound : ∀ e ∈ face1part4, Imp [] e.1 e.2 := okAll face1part4Test bounds0
def face1part5 : List (ℕ × ℕ) := [(536,4), (546,3), (552,4), (560,3), (578,3), (584,6), (592,4), (608,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part5Test : face1part5.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part5Bound : ∀ e ∈ face1part5, Imp [] e.1 e.2 := okAll face1part5Test bounds0
def face1part6 : List (ℕ × ℕ) := [(642,3), (648,6), (656,3), (672,5), (704,6), (776,5), (784,5), (800,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part6Test : face1part6.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part6Bound : ∀ e ∈ face1part6, Imp [] e.1 e.2 := okAll face1part6Test bounds0
def face1part7 : List (ℕ × ℕ) := [(832,4), (896,3), (1029,4), (1041,4), (1044,2), (1058,4), (1060,2), (1072,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part7Test : face1part7.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part7Bound : ∀ e ∈ face1part7, Imp [] e.1 e.2 := okAll face1part7Test bounds0
def face1part8 : List (ℕ × ℕ) := [(1090,4), (1092,2), (1154,4), (1184,4), (1216,4), (1281,4), (1284,4), (1296,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part8Test : face1part8.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part8Bound : ∀ e ∈ face1part8, Imp [] e.1 e.2 := okAll face1part8Test bounds0
def face1part9 : List (ℕ × ℕ) := [(1537,3), (1538,4), (1552,4), (1568,4), (1600,4), (1664,4), (1792,3), (2053,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part9Test : face1part9.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part9Bound : ∀ e ∈ face1part9, Imp [] e.1 e.2 := okAll face1part9Test bounds0
def face1part10 : List (ℕ × ℕ) := [(2057,4), (2058,4), (2082,3), (2084,3), (2088,4), (2114,3), (2116,3), (2120,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part10Test : face1part10.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part10Bound : ∀ e ∈ face1part10, Imp [] e.1 e.2 := okAll face1part10Test bounds0
def face1part11 : List (ℕ × ℕ) := [(2144,4), (2178,3), (2180,2), (2184,4), (2208,5), (2240,5), (2305,4), (2308,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part11Test : face1part11.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part11Bound : ∀ e ∈ face1part11, Imp [] e.1 e.2 := okAll face1part11Test bounds0
def face1part12 : List (ℕ × ℕ) := [(2312,4), (2336,3), (2368,3), (2432,2), (2561,3), (2562,3), (2568,7), (2592,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part12Test : face1part12.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part12Bound : ∀ e ∈ face1part12, Imp [] e.1 e.2 := okAll face1part12Test bounds0
def face1part13 : List (ℕ × ℕ) := [(2624,3), (2688,3), (2816,3), (3073,3), (3074,4), (3076,4), (3104,4), (3136,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part13Test : face1part13.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part13Bound : ∀ e ∈ face1part13, Imp [] e.1 e.2 := okAll face1part13Test bounds0
def face1part14 : List (ℕ × ℕ) := [(3200,4), (3328,3), (3584,7), (4101,4), (4105,3), (4106,3), (4113,3), (4116,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part14Test : face1part14.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part14Bound : ∀ e ∈ face1part14, Imp [] e.1 e.2 := okAll face1part14Test bounds0
def face1part15 : List (ℕ × ℕ) := [(4120,4), (4162,3), (4164,3), (4168,4), (4176,4), (4226,2), (4228,2), (4232,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part15Test : face1part15.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part15Bound : ∀ e ∈ face1part15, Imp [] e.1 e.2 := okAll face1part15Test bounds0
def face1part16 : List (ℕ × ℕ) := [(4240,3), (4288,5), (4353,4), (4356,4), (4360,3), (4368,5), (4416,3), (4480,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part16Test : face1part16.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part16Bound : ∀ e ∈ face1part16, Imp [] e.1 e.2 := okAll face1part16Test bounds0
def face1part17 : List (ℕ × ℕ) := [(4609,2), (4610,2), (4616,5), (4624,3), (4672,3), (5121,4), (5122,3), (5124,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part17Test : face1part17.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part17Bound : ∀ e ∈ face1part17, Imp [] e.1 e.2 := okAll face1part17Test bounds0
def face1part18 : List (ℕ × ℕ) := [(5136,4), (5184,4), (5248,3), (5376,4), (5632,5), (6145,4), (6146,2), (6148,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part18Test : face1part18.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part18Bound : ∀ e ∈ face1part18, Imp [] e.1 e.2 := okAll face1part18Test bounds0
def face1part19 : List (ℕ × ℕ) := [(6152,4), (6208,4), (6272,3), (6400,4), (6656,3), (7168,5), (8197,4), (8201,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part19Test : face1part19.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part19Bound : ∀ e ∈ face1part19, Imp [] e.1 e.2 := okAll face1part19Test bounds0
def face1part20 : List (ℕ × ℕ) := [(8202,3), (8209,3), (8212,3), (8216,3), (8226,3), (8228,3), (8232,3), (8240,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part20Test : face1part20.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part20Bound : ∀ e ∈ face1part20, Imp [] e.1 e.2 := okAll face1part20Test bounds0
def face1part21 : List (ℕ × ℕ) := [(8322,2), (8328,4), (8336,4), (8352,4), (8449,4), (8452,4), (8456,4), (8464,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part21Test : face1part21.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part21Bound : ∀ e ∈ face1part21, Imp [] e.1 e.2 := okAll face1part21Test bounds0
def face1part22 : List (ℕ × ℕ) := [(8480,4), (8576,4), (8706,2), (8712,4), (8720,4), (8736,4), (8832,4), (8960,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part22Test : face1part22.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part22Bound : ∀ e ∈ face1part22, Imp [] e.1 e.2 := okAll face1part22Test bounds0
def face1part23 : List (ℕ × ℕ) := [(9217,4), (9218,3), (9220,4), (9232,4), (9248,4), (9472,4), (9728,5), (10241,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part23Test : face1part23.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part23Bound : ∀ e ∈ face1part23, Imp [] e.1 e.2 := okAll face1part23Test bounds0
def face1part24 : List (ℕ × ℕ) := [(10242,2), (10244,4), (10248,4), (10272,4), (10368,3), (10496,4), (10752,3), (11264,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part24Test : face1part24.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part24Bound : ∀ e ∈ face1part24, Imp [] e.1 e.2 := okAll face1part24Test bounds0
def face1part25 : List (ℕ × ℕ) := [(12289,4), (12290,3), (12292,4), (12296,4), (12304,4), (12416,5), (12544,4), (12800,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part25Test : face1part25.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part25Bound : ∀ e ∈ face1part25, Imp [] e.1 e.2 := okAll face1part25Test bounds0
def face1part26 : List (ℕ × ℕ) := [(13312,7), (14336,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part26Test : face1part26.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part26Bound : ∀ e ∈ face1part26, Imp [] e.1 e.2 := okAll face1part26Test bounds0
def cut1 := (face1part0 ++ (face1part1 ++ (face1part2 ++ (face1part3 ++ (face1part4 ++ (face1part5 ++ (face1part6 ++ (face1part7 ++ (face1part8 ++ (face1part9 ++ (face1part10 ++ (face1part11 ++ (face1part12 ++ (face1part13 ++ (face1part14 ++ (face1part15 ++ (face1part16 ++ (face1part17 ++ (face1part18 ++ (face1part19 ++ (face1part20 ++ (face1part21 ++ (face1part22 ++ (face1part23 ++ (face1part24 ++ (face1part25 ++ (face1part26))))))))))))))))))))))))))) ++ cut0
lemma bounds1 : ∀ e ∈ cut1, Imp [] e.1 e.2 := apI (apI face1part0Bound (apI face1part1Bound (apI face1part2Bound (apI face1part3Bound (apI face1part4Bound (apI face1part5Bound (apI face1part6Bound (apI face1part7Bound (apI face1part8Bound (apI face1part9Bound (apI face1part10Bound (apI face1part11Bound (apI face1part12Bound (apI face1part13Bound (apI face1part14Bound (apI face1part15Bound (apI face1part16Bound (apI face1part17Bound (apI face1part18Bound (apI face1part19Bound (apI face1part20Bound (apI face1part21Bound (apI face1part22Bound (apI face1part23Bound (apI face1part24Bound (apI face1part25Bound (face1part26Bound))))))))))))))))))))))))))) bounds0
def face2part0 : List (ℕ × ℕ) := [(192,8), (8448,8), (5,5), (10,5), (24,5), (40,5), (72,7), (80,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part0Test : face2part0.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part0Bound : ∀ e ∈ face2part0, Imp [] e.1 e.2 := okAll face2part0Test bounds1
def face2part1 : List (ℕ × ℕ) := [(96,5), (136,7), (160,6), (257,5), (260,5), (264,6), (272,6), (320,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part1Test : face2part1.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part1Bound : ∀ e ∈ face2part1, Imp [] e.1 e.2 := okAll face2part1Test bounds1
def face2part2 : List (ℕ × ℕ) := [(520,8), (528,6), (544,6), (576,7), (640,7), (768,6), (1025,5), (1026,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part2Test : face2part2.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part2Bound : ∀ e ∈ face2part2, Imp [] e.1 e.2 := okAll face2part2Test bounds1
def face2part3 : List (ℕ × ℕ) := [(1028,5), (1040,5), (1056,5), (1088,5), (1152,5), (1280,5), (1536,8), (2049,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part3Test : face2part3.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part3Bound : ∀ e ∈ face2part3, Imp [] e.1 e.2 := okAll face2part3Test bounds1
def face2part4 : List (ℕ × ℕ) := [(2052,5), (2056,8), (2080,6), (2112,6), (2176,6), (2304,5), (3072,8), (4097,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part4Test : face2part4.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part4Bound : ∀ e ∈ face2part4, Imp [] e.1 e.2 := okAll face2part4Test bounds1
def face2part5 : List (ℕ × ℕ) := [(4100,5), (4104,6), (4112,6), (4160,6), (4352,6), (5120,8), (6144,6), (8193,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part5Test : face2part5.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part5Bound : ∀ e ∈ face2part5, Imp [] e.1 e.2 := okAll face2part5Test bounds1
def face2part6 : List (ℕ × ℕ) := [(8196,5), (8200,5), (8208,5), (8224,5), (8320,6), (8704,6), (9216,8), (10240,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part6Test : face2part6.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part6Bound : ∀ e ∈ face2part6, Imp [] e.1 e.2 := okAll face2part6Test bounds1
def face2part7 : List (ℕ × ℕ) := [(12288,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part7Test : face2part7.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part7Bound : ∀ e ∈ face2part7, Imp [] e.1 e.2 := okAll face2part7Test bounds1
def cut2 := (face2part0 ++ (face2part1 ++ (face2part2 ++ (face2part3 ++ (face2part4 ++ (face2part5 ++ (face2part6 ++ (face2part7)))))))) ++ cut1
lemma bounds2 : ∀ e ∈ cut2, Imp [] e.1 e.2 := apI (apI face2part0Bound (apI face2part1Bound (apI face2part2Bound (apI face2part3Bound (apI face2part4Bound (apI face2part5Bound (apI face2part6Bound (face2part7Bound)))))))) bounds1
def face3part0 : List (ℕ × ℕ) := [(1024,11), (4096,10), (2048,10), (512,10), (8192,10), (1,6), (4,6), (8,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face3part0Test : face3part0.all (fun e => okE [] (pr cut2 e.1) e) = true := by decide +kernel
lemma face3part0Bound : ∀ e ∈ face3part0, Imp [] e.1 e.2 := okAll face3part0Test bounds2
def face3part1 : List (ℕ × ℕ) := [(16,7), (32,7), (64,9), (128,9), (256,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face3part1Test : face3part1.all (fun e => okE [] (pr cut2 e.1) e) = true := by decide +kernel
lemma face3part1Bound : ∀ e ∈ face3part1, Imp [] e.1 e.2 := okAll face3part1Test bounds2
def cut3 := (face3part0 ++ (face3part1)) ++ cut2
lemma bounds3 : ∀ e ∈ cut3, Imp [] e.1 e.2 := apI (apI face3part0Bound (face3part1Bound)) bounds2
def gradedRow (t : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (e.1,e.2+1-t)
def HasGrade (t : ℕ) (g : ℕ × ℕ) : Prop :=
  ∀ q u, u ≤ t → q < g.2 + u → ¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))

lemma gradeFromFloor {z h t : ℕ} (floor : Imp [] z h) (h0 : tz z ≠ 0) (h1 : tz z ≠ mz z)
    (no : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] z → Live Z0 (mz z) (tz z) h t S → False) :
    HasGrade t (gradedRow t (z,h)) := by
  intro q u hu hq steps
  change q < h+1-t+u at hq
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
  have huq := steps.signCount
  by_cases cap : t ≤ h+1
  · obtain ⟨k,v,S,hk,hv,count,hS,hl⟩ := steps.liveCount
    have hlow : h ≤ k := by
      by_contra short
      exact floor k (by omega) (hl.sol.mono le_rfl hS)
    have ek : k = h := by omega
    have ev : v = t := by omega
    subst k v
    have hm : Min Z0 (mz z) (tz z) h t S :=
      ⟨hl, (NoShort.of_sol fun j hj => floor j hj).mono (by rintro x (hx | hx); exact hS hx; exact Or.inr hx)⟩
    have hbd : ∀ x ∈ S, x &&& mz z = x := by
      intro x hx
      rcases hS hx with ⟨w,_,rfl⟩ | c
      · rw [Nat.and_assoc,Nat.and_self]
      · simp at c; rcases c with rfl | rfl <;> simp
    obtain ⟨ha,hb⟩ := hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
    apply no S _ hl
    intro x hx
    rcases hS hx with h | c
    · exact h
    · simp at c; rcases c with rfl | rfl
      · exact absurd hx ha
      · exact absurd hx hb
  · omega

noncomputable def gradeTest (t : ℕ) (before : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  let Q := pr (before.map (gradedRow t)) e.1
  pOk e.1 Q && (e.2+1 ≤ 15) &&
    (e.2 < t || !BinarySearch.chk [] Q e.1 e.2 t FF 1)

lemma checkedGrade {t : ℕ} {before : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (floor : Imp [] e.1 e.2)
    (prior : ∀ x ∈ before, HasGrade t (gradedRow t x))
    (tested : gradeTest t before e = true) : HasGrade t (gradedRow t e) := by
  rcases e with ⟨z,h⟩
  let Q := pr (before.map (gradedRow t)) z
  change pOk z Q && decide (h+1 ≤ 15) && (decide (h < t) || !BinarySearch.chk [] Q z h t FF 1) = true at tested
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at tested
  obtain ⟨⟨hp,hlim⟩,branch⟩ := tested
  have pn := hp
  simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
  obtain ⟨⟨p0,p1⟩,_⟩ := pn
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e,Nat.beq_refl] at h; simp at h
  apply gradeFromFloor floor (nb p0) (nb p1)
  intro S sw hl
  have hm : Min Z0 (mz z) (tz z) h t S :=
    ⟨hl, (NoShort.of_sol fun j hj => floor j hj).mono (C_mono sw)⟩
  rcases branch with lt | chk
  · have := hm.size.2; omega
  · refine BinarySearch.rejectMinimum (Q := Q) (L := h+1) hp hlim (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
      exact prior y hy
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      simpa using chk

lemma addGrades {t : ℕ} {before group : List (ℕ × ℕ)}
    (lower : ∀ e ∈ group, Imp [] e.1 e.2)
    (prior : ∀ e ∈ before, HasGrade t (gradedRow t e))
    (checks : group.all (gradeTest t before) = true) :
    ∀ e ∈ group, HasGrade t (gradedRow t e) :=
  fun e he => checkedGrade (lower e he) prior (List.all_eq_true.1 checks e he)

lemma joinGrades {t : ℕ} {a b : List (ℕ × ℕ)}
    (h1 : ∀ e ∈ a, HasGrade t (gradedRow t e))
    (h2 : ∀ e ∈ b, HasGrade t (gradedRow t e)) :
    ∀ e ∈ a ++ b, HasGrade t (gradedRow t e) :=
  fun e he => (List.mem_append.1 he).elim (h1 e) (h2 e)

lemma gradeWeak {z h t : ℕ} (floor : Imp [] z h) : HasGrade t (z,h-t) := by
  intro q u hu hq st
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at st
  change q < h-t+u at hq
  have huq := st.signCount
  obtain ⟨k,v,S,hk,_,_,hS,hl⟩ := st.liveCount
  exact floor k (by omega) (hl.sol.mono le_rfl hS)
def table0 := pr (cut3.map fun e => (e.1, e.2 - 0)) 0
lemma theGrades0 : ∀ e ∈ table0, HasGrade 0 e := by
  intro e he
  simp only [table0, pr] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter he)
  exact gradeWeak (bounds3 x hx)
def table1 := pr (cut3.map fun e => (e.1, e.2 - 1)) 0
lemma theGrades1 : ∀ e ∈ table1, HasGrade 1 e := by
  intro e he
  simp only [table1, pr] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter he)
  exact gradeWeak (bounds3 x hx)
lemma sg2cut0 : ∀ e ∈ cut0, HasGrade 2 (gradedRow 2 e) := by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part0Test : face1part0.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part0 : ∀ e ∈ face1part0, HasGrade 2 (gradedRow 2 e) := addGrades face1part0Bound sg2cut0 sg2face1part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part1Test : face1part1.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part1 : ∀ e ∈ face1part1, HasGrade 2 (gradedRow 2 e) := addGrades face1part1Bound sg2cut0 sg2face1part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part2Test : face1part2.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part2 : ∀ e ∈ face1part2, HasGrade 2 (gradedRow 2 e) := addGrades face1part2Bound sg2cut0 sg2face1part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part3Test : face1part3.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part3 : ∀ e ∈ face1part3, HasGrade 2 (gradedRow 2 e) := addGrades face1part3Bound sg2cut0 sg2face1part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part4Test : face1part4.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part4 : ∀ e ∈ face1part4, HasGrade 2 (gradedRow 2 e) := addGrades face1part4Bound sg2cut0 sg2face1part4Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part5Test : face1part5.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part5 : ∀ e ∈ face1part5, HasGrade 2 (gradedRow 2 e) := addGrades face1part5Bound sg2cut0 sg2face1part5Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part6Test : face1part6.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part6 : ∀ e ∈ face1part6, HasGrade 2 (gradedRow 2 e) := addGrades face1part6Bound sg2cut0 sg2face1part6Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part7Test : face1part7.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part7 : ∀ e ∈ face1part7, HasGrade 2 (gradedRow 2 e) := addGrades face1part7Bound sg2cut0 sg2face1part7Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part8Test : face1part8.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part8 : ∀ e ∈ face1part8, HasGrade 2 (gradedRow 2 e) := addGrades face1part8Bound sg2cut0 sg2face1part8Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part9Test : face1part9.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part9 : ∀ e ∈ face1part9, HasGrade 2 (gradedRow 2 e) := addGrades face1part9Bound sg2cut0 sg2face1part9Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part10Test : face1part10.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part10 : ∀ e ∈ face1part10, HasGrade 2 (gradedRow 2 e) := addGrades face1part10Bound sg2cut0 sg2face1part10Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part11Test : face1part11.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part11 : ∀ e ∈ face1part11, HasGrade 2 (gradedRow 2 e) := addGrades face1part11Bound sg2cut0 sg2face1part11Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part12Test : face1part12.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part12 : ∀ e ∈ face1part12, HasGrade 2 (gradedRow 2 e) := addGrades face1part12Bound sg2cut0 sg2face1part12Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part13Test : face1part13.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part13 : ∀ e ∈ face1part13, HasGrade 2 (gradedRow 2 e) := addGrades face1part13Bound sg2cut0 sg2face1part13Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part14Test : face1part14.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part14 : ∀ e ∈ face1part14, HasGrade 2 (gradedRow 2 e) := addGrades face1part14Bound sg2cut0 sg2face1part14Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part15Test : face1part15.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part15 : ∀ e ∈ face1part15, HasGrade 2 (gradedRow 2 e) := addGrades face1part15Bound sg2cut0 sg2face1part15Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part16Test : face1part16.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part16 : ∀ e ∈ face1part16, HasGrade 2 (gradedRow 2 e) := addGrades face1part16Bound sg2cut0 sg2face1part16Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part17Test : face1part17.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part17 : ∀ e ∈ face1part17, HasGrade 2 (gradedRow 2 e) := addGrades face1part17Bound sg2cut0 sg2face1part17Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part18Test : face1part18.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part18 : ∀ e ∈ face1part18, HasGrade 2 (gradedRow 2 e) := addGrades face1part18Bound sg2cut0 sg2face1part18Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part19Test : face1part19.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part19 : ∀ e ∈ face1part19, HasGrade 2 (gradedRow 2 e) := addGrades face1part19Bound sg2cut0 sg2face1part19Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part20Test : face1part20.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part20 : ∀ e ∈ face1part20, HasGrade 2 (gradedRow 2 e) := addGrades face1part20Bound sg2cut0 sg2face1part20Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part21Test : face1part21.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part21 : ∀ e ∈ face1part21, HasGrade 2 (gradedRow 2 e) := addGrades face1part21Bound sg2cut0 sg2face1part21Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part22Test : face1part22.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part22 : ∀ e ∈ face1part22, HasGrade 2 (gradedRow 2 e) := addGrades face1part22Bound sg2cut0 sg2face1part22Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part23Test : face1part23.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part23 : ∀ e ∈ face1part23, HasGrade 2 (gradedRow 2 e) := addGrades face1part23Bound sg2cut0 sg2face1part23Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part24Test : face1part24.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part24 : ∀ e ∈ face1part24, HasGrade 2 (gradedRow 2 e) := addGrades face1part24Bound sg2cut0 sg2face1part24Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part25Test : face1part25.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part25 : ∀ e ∈ face1part25, HasGrade 2 (gradedRow 2 e) := addGrades face1part25Bound sg2cut0 sg2face1part25Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part26Test : face1part26.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part26 : ∀ e ∈ face1part26, HasGrade 2 (gradedRow 2 e) := addGrades face1part26Bound sg2cut0 sg2face1part26Test
lemma sg2cut1 : ∀ e ∈ cut1, HasGrade 2 (gradedRow 2 e) := joinGrades (joinGrades sg2face1part0 (joinGrades sg2face1part1 (joinGrades sg2face1part2 (joinGrades sg2face1part3 (joinGrades sg2face1part4 (joinGrades sg2face1part5 (joinGrades sg2face1part6 (joinGrades sg2face1part7 (joinGrades sg2face1part8 (joinGrades sg2face1part9 (joinGrades sg2face1part10 (joinGrades sg2face1part11 (joinGrades sg2face1part12 (joinGrades sg2face1part13 (joinGrades sg2face1part14 (joinGrades sg2face1part15 (joinGrades sg2face1part16 (joinGrades sg2face1part17 (joinGrades sg2face1part18 (joinGrades sg2face1part19 (joinGrades sg2face1part20 (joinGrades sg2face1part21 (joinGrades sg2face1part22 (joinGrades sg2face1part23 (joinGrades sg2face1part24 (joinGrades sg2face1part25 (sg2face1part26))))))))))))))))))))))))))) sg2cut0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part0Test : face2part0.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part0 : ∀ e ∈ face2part0, HasGrade 2 (gradedRow 2 e) := addGrades face2part0Bound sg2cut1 sg2face2part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part1Test : face2part1.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part1 : ∀ e ∈ face2part1, HasGrade 2 (gradedRow 2 e) := addGrades face2part1Bound sg2cut1 sg2face2part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part2Test : face2part2.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part2 : ∀ e ∈ face2part2, HasGrade 2 (gradedRow 2 e) := addGrades face2part2Bound sg2cut1 sg2face2part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part3Test : face2part3.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part3 : ∀ e ∈ face2part3, HasGrade 2 (gradedRow 2 e) := addGrades face2part3Bound sg2cut1 sg2face2part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part4Test : face2part4.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part4 : ∀ e ∈ face2part4, HasGrade 2 (gradedRow 2 e) := addGrades face2part4Bound sg2cut1 sg2face2part4Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part5Test : face2part5.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part5 : ∀ e ∈ face2part5, HasGrade 2 (gradedRow 2 e) := addGrades face2part5Bound sg2cut1 sg2face2part5Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part6Test : face2part6.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part6 : ∀ e ∈ face2part6, HasGrade 2 (gradedRow 2 e) := addGrades face2part6Bound sg2cut1 sg2face2part6Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part7Test : face2part7.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part7 : ∀ e ∈ face2part7, HasGrade 2 (gradedRow 2 e) := addGrades face2part7Bound sg2cut1 sg2face2part7Test
lemma sg2cut2 : ∀ e ∈ cut2, HasGrade 2 (gradedRow 2 e) := joinGrades (joinGrades sg2face2part0 (joinGrades sg2face2part1 (joinGrades sg2face2part2 (joinGrades sg2face2part3 (joinGrades sg2face2part4 (joinGrades sg2face2part5 (joinGrades sg2face2part6 (sg2face2part7)))))))) sg2cut1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face3part0Test : face3part0.all (gradeTest 2 cut2) = true := by decide +kernel
lemma sg2face3part0 : ∀ e ∈ face3part0, HasGrade 2 (gradedRow 2 e) := addGrades face3part0Bound sg2cut2 sg2face3part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face3part1Test : face3part1.all (gradeTest 2 cut2) = true := by decide +kernel
lemma sg2face3part1 : ∀ e ∈ face3part1, HasGrade 2 (gradedRow 2 e) := addGrades face3part1Bound sg2cut2 sg2face3part1Test
lemma sg2cut3 : ∀ e ∈ cut3, HasGrade 2 (gradedRow 2 e) := joinGrades (joinGrades sg2face3part0 (sg2face3part1)) sg2cut2
def baseTab2 := cut3.map (gradedRow 2)
lemma baseGrd2 : ∀ e ∈ baseTab2, HasGrade 2 e := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  exact sg2cut3 v hv
def table2 := pr baseTab2 0
lemma theGrades2 : ∀ e ∈ table2, HasGrade 2 e := by
  intro e he
  simp only [table2, pr] at he
  exact baseGrd2 e (List.mem_of_mem_filter he)
lemma sg3cut0 : ∀ e ∈ cut0, HasGrade 3 (gradedRow 3 e) := by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part0Test : face1part0.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part0 : ∀ e ∈ face1part0, HasGrade 3 (gradedRow 3 e) := addGrades face1part0Bound sg3cut0 sg3face1part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part1Test : face1part1.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part1 : ∀ e ∈ face1part1, HasGrade 3 (gradedRow 3 e) := addGrades face1part1Bound sg3cut0 sg3face1part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part2Test : face1part2.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part2 : ∀ e ∈ face1part2, HasGrade 3 (gradedRow 3 e) := addGrades face1part2Bound sg3cut0 sg3face1part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part3Test : face1part3.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part3 : ∀ e ∈ face1part3, HasGrade 3 (gradedRow 3 e) := addGrades face1part3Bound sg3cut0 sg3face1part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part4Test : face1part4.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part4 : ∀ e ∈ face1part4, HasGrade 3 (gradedRow 3 e) := addGrades face1part4Bound sg3cut0 sg3face1part4Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part5Test : face1part5.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part5 : ∀ e ∈ face1part5, HasGrade 3 (gradedRow 3 e) := addGrades face1part5Bound sg3cut0 sg3face1part5Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part6Test : face1part6.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part6 : ∀ e ∈ face1part6, HasGrade 3 (gradedRow 3 e) := addGrades face1part6Bound sg3cut0 sg3face1part6Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part7Test : face1part7.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part7 : ∀ e ∈ face1part7, HasGrade 3 (gradedRow 3 e) := addGrades face1part7Bound sg3cut0 sg3face1part7Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part8Test : face1part8.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part8 : ∀ e ∈ face1part8, HasGrade 3 (gradedRow 3 e) := addGrades face1part8Bound sg3cut0 sg3face1part8Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part9Test : face1part9.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part9 : ∀ e ∈ face1part9, HasGrade 3 (gradedRow 3 e) := addGrades face1part9Bound sg3cut0 sg3face1part9Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part10Test : face1part10.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part10 : ∀ e ∈ face1part10, HasGrade 3 (gradedRow 3 e) := addGrades face1part10Bound sg3cut0 sg3face1part10Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part11Test : face1part11.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part11 : ∀ e ∈ face1part11, HasGrade 3 (gradedRow 3 e) := addGrades face1part11Bound sg3cut0 sg3face1part11Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part12Test : face1part12.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part12 : ∀ e ∈ face1part12, HasGrade 3 (gradedRow 3 e) := addGrades face1part12Bound sg3cut0 sg3face1part12Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part13Test : face1part13.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part13 : ∀ e ∈ face1part13, HasGrade 3 (gradedRow 3 e) := addGrades face1part13Bound sg3cut0 sg3face1part13Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part14Test : face1part14.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part14 : ∀ e ∈ face1part14, HasGrade 3 (gradedRow 3 e) := addGrades face1part14Bound sg3cut0 sg3face1part14Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part15Test : face1part15.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part15 : ∀ e ∈ face1part15, HasGrade 3 (gradedRow 3 e) := addGrades face1part15Bound sg3cut0 sg3face1part15Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part16Test : face1part16.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part16 : ∀ e ∈ face1part16, HasGrade 3 (gradedRow 3 e) := addGrades face1part16Bound sg3cut0 sg3face1part16Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part17Test : face1part17.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part17 : ∀ e ∈ face1part17, HasGrade 3 (gradedRow 3 e) := addGrades face1part17Bound sg3cut0 sg3face1part17Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part18Test : face1part18.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part18 : ∀ e ∈ face1part18, HasGrade 3 (gradedRow 3 e) := addGrades face1part18Bound sg3cut0 sg3face1part18Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part19Test : face1part19.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part19 : ∀ e ∈ face1part19, HasGrade 3 (gradedRow 3 e) := addGrades face1part19Bound sg3cut0 sg3face1part19Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part20Test : face1part20.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part20 : ∀ e ∈ face1part20, HasGrade 3 (gradedRow 3 e) := addGrades face1part20Bound sg3cut0 sg3face1part20Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part21Test : face1part21.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part21 : ∀ e ∈ face1part21, HasGrade 3 (gradedRow 3 e) := addGrades face1part21Bound sg3cut0 sg3face1part21Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part22Test : face1part22.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part22 : ∀ e ∈ face1part22, HasGrade 3 (gradedRow 3 e) := addGrades face1part22Bound sg3cut0 sg3face1part22Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part23Test : face1part23.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part23 : ∀ e ∈ face1part23, HasGrade 3 (gradedRow 3 e) := addGrades face1part23Bound sg3cut0 sg3face1part23Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part24Test : face1part24.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part24 : ∀ e ∈ face1part24, HasGrade 3 (gradedRow 3 e) := addGrades face1part24Bound sg3cut0 sg3face1part24Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part25Test : face1part25.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part25 : ∀ e ∈ face1part25, HasGrade 3 (gradedRow 3 e) := addGrades face1part25Bound sg3cut0 sg3face1part25Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part26Test : face1part26.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part26 : ∀ e ∈ face1part26, HasGrade 3 (gradedRow 3 e) := addGrades face1part26Bound sg3cut0 sg3face1part26Test
lemma sg3cut1 : ∀ e ∈ cut1, HasGrade 3 (gradedRow 3 e) := joinGrades (joinGrades sg3face1part0 (joinGrades sg3face1part1 (joinGrades sg3face1part2 (joinGrades sg3face1part3 (joinGrades sg3face1part4 (joinGrades sg3face1part5 (joinGrades sg3face1part6 (joinGrades sg3face1part7 (joinGrades sg3face1part8 (joinGrades sg3face1part9 (joinGrades sg3face1part10 (joinGrades sg3face1part11 (joinGrades sg3face1part12 (joinGrades sg3face1part13 (joinGrades sg3face1part14 (joinGrades sg3face1part15 (joinGrades sg3face1part16 (joinGrades sg3face1part17 (joinGrades sg3face1part18 (joinGrades sg3face1part19 (joinGrades sg3face1part20 (joinGrades sg3face1part21 (joinGrades sg3face1part22 (joinGrades sg3face1part23 (joinGrades sg3face1part24 (joinGrades sg3face1part25 (sg3face1part26))))))))))))))))))))))))))) sg3cut0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part0Test : face2part0.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part0 : ∀ e ∈ face2part0, HasGrade 3 (gradedRow 3 e) := addGrades face2part0Bound sg3cut1 sg3face2part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part1Test : face2part1.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part1 : ∀ e ∈ face2part1, HasGrade 3 (gradedRow 3 e) := addGrades face2part1Bound sg3cut1 sg3face2part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part2Test : face2part2.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part2 : ∀ e ∈ face2part2, HasGrade 3 (gradedRow 3 e) := addGrades face2part2Bound sg3cut1 sg3face2part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part3Test : face2part3.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part3 : ∀ e ∈ face2part3, HasGrade 3 (gradedRow 3 e) := addGrades face2part3Bound sg3cut1 sg3face2part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part4Test : face2part4.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part4 : ∀ e ∈ face2part4, HasGrade 3 (gradedRow 3 e) := addGrades face2part4Bound sg3cut1 sg3face2part4Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part5Test : face2part5.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part5 : ∀ e ∈ face2part5, HasGrade 3 (gradedRow 3 e) := addGrades face2part5Bound sg3cut1 sg3face2part5Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part6Test : face2part6.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part6 : ∀ e ∈ face2part6, HasGrade 3 (gradedRow 3 e) := addGrades face2part6Bound sg3cut1 sg3face2part6Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part7Test : face2part7.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part7 : ∀ e ∈ face2part7, HasGrade 3 (gradedRow 3 e) := addGrades face2part7Bound sg3cut1 sg3face2part7Test
lemma sg3cut2 : ∀ e ∈ cut2, HasGrade 3 (gradedRow 3 e) := joinGrades (joinGrades sg3face2part0 (joinGrades sg3face2part1 (joinGrades sg3face2part2 (joinGrades sg3face2part3 (joinGrades sg3face2part4 (joinGrades sg3face2part5 (joinGrades sg3face2part6 (sg3face2part7)))))))) sg3cut1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face3part0Test : face3part0.all (gradeTest 3 cut2) = true := by decide +kernel
lemma sg3face3part0 : ∀ e ∈ face3part0, HasGrade 3 (gradedRow 3 e) := addGrades face3part0Bound sg3cut2 sg3face3part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face3part1Test : face3part1.all (gradeTest 3 cut2) = true := by decide +kernel
lemma sg3face3part1 : ∀ e ∈ face3part1, HasGrade 3 (gradedRow 3 e) := addGrades face3part1Bound sg3cut2 sg3face3part1Test
lemma sg3cut3 : ∀ e ∈ cut3, HasGrade 3 (gradedRow 3 e) := joinGrades (joinGrades sg3face3part0 (sg3face3part1)) sg3cut2
def baseTab3 := cut3.map (gradedRow 3)
lemma baseGrd3 : ∀ e ∈ baseTab3, HasGrade 3 e := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  exact sg3cut3 v hv
def table3 := pr baseTab3 0
lemma theGrades3 : ∀ e ∈ table3, HasGrade 3 e := by
  intro e he
  simp only [table3, pr] at he
  exact baseGrd3 e (List.mem_of_mem_filter he)
def table4 := pr (cut3.map fun e => (e.1, e.2 - 4)) 0
lemma theGrades4 : ∀ e ∈ table4, HasGrade 4 e := by
  intro e he
  simp only [table4, pr] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter he)
  exact gradeWeak (bounds3 x hx)
def table5 := pr (cut3.map fun e => (e.1, e.2 - 5)) 0
lemma theGrades5 : ∀ e ∈ table5, HasGrade 5 e := by
  intro e he
  simp only [table5, pr] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter he)
  exact gradeWeak (bounds3 x hx)
def table6 := pr (cut3.map fun e => (e.1, e.2 - 6)) 0
lemma theGrades6 : ∀ e ∈ table6, HasGrade 6 e := by
  intro e he
  simp only [table6, pr] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter he)
  exact gradeWeak (bounds3 x hx)
def table7 := pr (cut3.map fun e => (e.1, e.2 - 7)) 0
lemma theGrades7 : ∀ e ∈ table7, HasGrade 7 e := by
  intro e he
  simp only [table7, pr] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter he)
  exact gradeWeak (bounds3 x hx)
def table8 := pr (cut3.map fun e => (e.1, e.2 - 8)) 0
lemma theGrades8 : ∀ e ∈ table8, HasGrade 8 e := by
  intro e he
  simp only [table8, pr] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter he)
  exact gradeWeak (bounds3 x hx)
def table9 := pr (cut3.map fun e => (e.1, e.2 - 9)) 0
lemma theGrades9 : ∀ e ∈ table9, HasGrade 9 e := by
  intro e he
  simp only [table9, pr] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter he)
  exact gradeWeak (bounds3 x hx)
def table10 := pr (cut3.map fun e => (e.1, e.2 - 10)) 0
lemma theGrades10 : ∀ e ∈ table10, HasGrade 10 e := by
  intro e he
  simp only [table10, pr] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter he)
  exact gradeWeak (bounds3 x hx)
def table11 := pr (cut3.map fun e => (e.1, e.2 - 11)) 0
lemma theGrades11 : ∀ e ∈ table11, HasGrade 11 e := by
  intro e he
  simp only [table11, pr] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter he)
  exact gradeWeak (bounds3 x hx)
def table12 := pr (cut3.map fun e => (e.1, e.2 - 12)) 0
lemma theGrades12 : ∀ e ∈ table12, HasGrade 12 e := by
  intro e he
  simp only [table12, pr] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter he)
  exact gradeWeak (bounds3 x hx)
def table13 := pr (cut3.map fun e => (e.1, e.2 - 13)) 0
lemma theGrades13 : ∀ e ∈ table13, HasGrade 13 e := by
  intro e he
  simp only [table13, pr] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter he)
  exact gradeWeak (bounds3 x hx)
abbrev Runner := ℕ → ℕ → ℕ → List W → Bool
def keyW (w : W) : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) := (((w.s,w.a,w.b),(w.c,w.r,w.p)),(w.q,w.sp0,w.spN))
def fromW (p : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) : W := ⟨p.1.1.1,p.1.1.2.1,p.1.1.2.2,p.1.2.1,p.1.2.2.1,p.1.2.2.2,p.2.1,p.2.2.1,p.2.2.2⟩
lemma mapKey (v : List W) : (v.map keyW).map fromW = v := by
  induction v with
  | nil => rfl
  | cons w t ih =>
    cases w
    simp only [List.map_cons, ih] <;> rfl
def cutAt (F : Runner) (K T Z : ℕ) (V : List W) : Runner := fun k t z v =>
  if k = K ∧ t = T ∧ z = Z ∧ v.map keyW = V.map keyW then false else F k t z v
lemma cutAt_eq {F : Runner} {K T Z : ℕ} {V : List W} (h : F K T Z V = false) : cutAt F K T Z V = F := by
  funext k t z v
  unfold cutAt
  split
  · next eqn =>
      obtain ⟨rfl,rfl,rfl,hv⟩ := eqn
      have eqv := congrArg (List.map fromW) hv
      rw [mapKey,mapKey] at eqv
      subst v
      exact h.symm
  · rfl
namespace BinarySearch
noncomputable def topCached (p q : Runner) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv p l m g k t z v y) (Nat.beq ph 1)) true
      (node (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
noncomputable def startCached (p0 q0 : Runner) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topCached p0 q0 l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def rootCached (p0 q0 : Runner) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl l P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startCached p0 q0 l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rootCached_self (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    rootCached (look (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K)
      (look1 (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K K) E Q Z K t H ph =
      chk E Q Z K t H ph := by
  unfold rootCached chk
  simp only [frc_eq, st_eq] <;> rfl
end BinarySearch

def csig0 : ℕ := (rawP.getD 4 0 &&& mz 0) &&& (rawP.getD 5 0 &&& mz 0)
def csig1 : ℕ := (rawP.getD 0 0 &&& mz 0) &&& (rawP.getD 1 0 &&& mz 0)
def csig2 : ℕ := (rawP.getD 2 0 &&& mz 0) ||| (rawP.getD 4 0 &&& mz 0)
def csig3 : ℕ := (rawP.getD 2 0 &&& mz 0) &&& (rawP.getD 5 0 &&& mz 0)
def csig4 : ℕ := (rawP.getD 1 0 &&& mz 0) &&& (rawP.getD 5 0 &&& mz 0)
def csig5 : ℕ := (rawP.getD 0 0 &&& mz 0) &&& (rawP.getD 5 0 &&& mz 0)
def csig6 : ℕ := (rawP.getD 2 0 &&& mz 0) &&& (rawP.getD 4 0 &&& mz 0)
def csig7 : ℕ := (rawP.getD 1 0 &&& mz 0) &&& (rawP.getD 4 0 &&& mz 0)
def csig8 : ℕ := (rawP.getD 0 0 &&& mz 0) &&& (rawP.getD 4 0 &&& mz 0)
def csig9 : ℕ := (rawP.getD 1 0 &&& mz 0) &&& (rawP.getD 2 0 &&& mz 0)
def csig10 : ℕ := (rawP.getD 0 0 &&& mz 0) &&& (rawP.getD 2 0 &&& mz 0)
def csig11 : ℕ := (rawP.getD 0 0 &&& mz 0) ||| (rawP.getD 1 0 &&& mz 0)
def csig12 : ℕ := (rawP.getD 1 0 &&& mz 0) &&& (rawP.getD 3 0 &&& mz 0)
def csig13 : ℕ := 0x7fdc1bffebc17bbbffe81dc000775eedfff6efffb77ffddffedbd77a9f7b177afbd2b5f78cb18cabefa2f7d6dad6d5b6b9faa6d55d0000000000000000000000000000000017cc086fe9c03a98afe855c597555eec5ff6e2ffb717fdc5fe0000001ffb0000ffc035ff8c318c23ffa2ffd6dad6d5b6bffaaed55dccccccccccccccccffffffffffffffff
def csig14 : ℕ := 0x7fdc1bffebc17bbbffebdddfff7740ec0006efffb77ffddffeddd7ba9fbb17bafdd2b5fbadb5adabfbaafdc658c65596be7aaad55d0000000000000000000000000000000017cc086fe9c03a98afebddc5ff7742ac5e34a2fbb717fdc5fe0000001ffb0000ffc035ffadb5adabffaaffc618c61186bffaaed55dccccccccffffffffccccccccffffffff
def csig15 : ℕ := 0x7fc1d800081d03b8000bdddfff775eedfff6efffb77ffddffea7dcf85af85af897d6311fa595a5aabf8a8fd2cad2d4b6a7faaed55d000000000000000000000000000000003b48d957288d11b9c72bddcefb770e64ecf26767b73b7dcede001ff81ff85ff8001631ffadb5adabffaa0000c0d0c436bffaaed55daaaaaaaaffffffffaaaaaaaaffffffff
def csig16 : ℕ := 0x1c03ffe3c00000000000000000000000000000000000000050020284030400400000c0082000010000600410000000100000000000000000000000000000000000000000429d02a6c3d00002048a1110c40050890b0008502442a010a0ffc002c0030000000001ffac3400000000ffd61a000000800220000055550000555500005555000055550000
def csig17 : ℕ := csig16 ^^^ mz 0
def csig18 : ℕ := 0x7fc1dbffe81d03b8000bdddfff775eedfff6efffb77ffddffeb7defa5efa5ef8d7d6315fad95a5abbf8aafd6cad2d4b6b7faaed55d000000000000000000000000000000003d40d9fb690d23b9ea21dccf3b370ee4f4f2e7a7973d5ccf5e001ffa1ffb5ff8ffd634000d81a1abff8a0006c0d0d4363ffa8ec55dafafafafafafafafafafafafafafafaf
def csig19 : ℕ := 0x1c000001c00000003c01fff001e01fff0000000000000002608c040c048c00604000c2104210014080a108210802007800c0000000000000000000000000000000000002840d110200d01214021c80a2b220e40a0f245051228508a14001ff800005ff8001600000180218800080000c010c4303ff88e044022222222222222222222222222222222
def csig20 : ℕ := csig19 ^^^ mz 0
def csig21 : ℕ := 0x1c03ffe3c07803ffe000000000000000000000000000000058030285030502680084e0082008014020700410040100180000000000000000000000000000000000000000068c002ec1c03a002dc81101844440881a0480d82406a101a800000000030000ffc005ff8c300c200020ffc618061180800220110044444444444444444444444444444444
def kw0 (s a b r : Nat) : W := mkWC (lz 0) s a b (Nat.lor a b) r
def cwire22 : W := kw0 (rawP.getD 6 0 &&& mz 0) 0x800000000080000040000001000000800000421080000000000020000000040000001000000800000421080000000000400000000040008400000000040000400000210840000000004000042108000000000042108400000000042108420000000000000000000010000000001000000000100000000010000100000000210800000020004000000000000 0x8421084210842108421084210842108421084210842108421084210842108421000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210842108421000000000000000000000000000000000000000000000000000000000400000000000100000 0x3
def cwire23 : W := kw0 (rawP.getD 5 0 &&& mz 0) 0x20000000040000000080000040000020000210840000000000000000000000000000000000000000000000000000000000000000001000000002000000080000040000400004210000000020000000002000021080000002000020000200002108000000200040000421000000040000021084000042100001080000000100000000000000000000080000000008000000000800000000080200040000000000200000000000 0x8421084210840000000000000000000000000000000000000000000000000000084210842108421084210842108421084210842108421084210842000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000084210842100000000000000000000000000000000000000000000000000000000000000020 0x3
def cwire24 : W := kw0 (rawP.getD 4 0 &&& mz 0) 0x4000000000000000000002000000004000002000001000200002108000000000000000000004000002000000080000040000400004210000000000000000000000000000000000000000000000000000001000200000000020004200000100001000010002000420000010002000400084200002000020000210040008401004000000008000000000800000000000000000000400000000040008000000010002000000000010000000000 0x8000000000002108421084200000000000000000000000000000000000000000084210842108000000000000000000000000000000000000000000108421084210842108421084210842108421084210842000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000080000000008421084210000000000000000000000000000000000000000000000000000400 0x3
def cwire25 : W := kw0 csig0 0x4000000000020000000042000000084000042000021000210842108000000000000000000004000002000000080000040000400004210000000001000000002000000080000040000400004210000000021000200002000021084200002100021000210002108420000210042000421084200042000021084210042108401084000000108000000000800000000080000000008400000000840008000080210042000000000210000000000 0x8000000000000000000000000000000000000000000000000000000000000000084210842108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000 0x0
def cwire26 : W := kw0 (rawP.getD 3 0 &&& mz 0) 0x200000000001000000000000000000200000100000080010002000420000000040000000000000000100000004000002000020004000840000000000000000100000004000002000020004000840000000000000000000000000000000008000080000800100401080000800100020080010000100001000200802008020084000000000400000000040000000004000000000000000000002000400004000842100000000000800000000 0x400000000002000000000010842108400000000000000000000000000000000080000000000421084210800000000000000000000000000000000108421084200000000000000000000000000000000000108421084210842108421084210000000000000000000000000000000000000000000000000000000000000000000000000000800000000004000000008000000000842108421080000000000000000000000000000000000000000001 0x3
def cwire27 : W := kw0 (rawP.getD 2 0 &&& mz 0) 0x10000000000080000000100000000000000008000000000800100001000000002000000000200000000000000200000100001000200002000000080000000000000000200000100001000200002000000000010000008001004010000000000000000000000000000000000008001004000800008000080010000100401000000000000020000000002000000000200000000020000000000000020000000000008000000000040000000 0x20000000000100000000010000000021084210000000000000000000000000004000000000400000000042108400000000000000000000000000100000000010842108400000000000000000000000000108421084000000000000000000842108421084210842108421080000000000000000000000000000000000000000000000000040000000000000000000000000000800000000004210842000000000000000000000000000000008000 0x3
def cwire28 : W := kw0 (rawP.getD 1 0 &&& mz 0) 0x800000000004000000008000000010000000000004000040000400000000000100000000010000008000000000000008000080000800000000004000000008000000000000008000080010800000000080000000100400080000000000000004000040008001000000000000000000000000000400004000800000020080000000000000000000000000000000000000000001000000000000000000000000100000000000000000000 0x1000000000008000000000800000020000000842108400000000000000000000200000000020000000000000021084210000000000000000000008000000010000000021084210000000000000000000100000000210800000000000000842108000000000000000000004210842108421084210800000000000000000000000000000000000000000200000000400000000040000000004000000108421000000000000401000000000000000 0x3
def cwire29 : W := kw0 (rawP.getD 0 0 &&& mz 0) 0x40000000000200000000400000000000000400000000000008021000000000008000000000800000400000010000000000000010042000000000200000000400000010000000000000000042000000004000800000000000210000000000000000000000020080000000000000000210800000000000000000000000004000000000001000000000100000000010000000000080000000000001000000000008000000000002000000 0x80000000000400000000000000001000000800000021084000000000000000010000000001000000000000020000000842108000000000000000400000000800000020000000842108000000000000008000000000042100000000000800000421084000000000000004210800000000000000042108421084210800000000000000002000000000000000000020000000002000000000200000000000084000000000020080000000000000 0x3
def cwire30 : W := kw0 csig1 0x840000000004200000008400000010000000400004000040008421000000000108000000010800008400000010000008000080010842000000004200000008400000010000008000080010842000000084000800100400080210000000000004000040008021080000000000000000210800000400004000800000020084000000000001000000000100000000010000000001080000000000001000000000108000000000002000000 0x800000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000800000000000000000000000004210800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x0
def cwire31 : W := kw0 csig2 0x100000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000004000000000000000010000000401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x8020000000002108421084210000000021084210000000000000000000000000084210842108400000000042108400000000000000000000000000108421084210842108421084210842108421084210842108421084000000000000000000842108421084210842108421080000000000000000000000000000000000000000000000010040000000080000000008421084210800000000004210842000000000000000000000000000000008400 0x0
def cwire32 : W := kw0 csig3 0x10000000020080000040100000080000040008020000210840100001000000002000000000200000000000000200000100001000200002000001080000002000000080200040100401004210002000020000010002008021084010002000020000200002108000000200040008421004000840008021084010042100401080000000100020000000002000000080200000008020000000800000020080200040008000000200040000000 0x20000000000000000000000000000000000000000000000000000000000000004000000000400000000042108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x0
def cwire33 : W := kw0 csig4 0x800000020004000040008000080010040000020004210840000400000000000100000000010000008000000000000008000080000800000001004000002008000080000040008400084210800000020080000002100421080000002000020004200042108001000200040000421000000040000421084000842100021080000000100000000000000000000080000000008001000000800000000080200040100000000200000000000 0x1000000000000000000000000000000000000000000000000000000000000000200000000020000000000000021084210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000 0x0
def cwire34 : W := kw0 csig5 0x40000020000200040000400080000040000420000210840008021000000000008000000000800000400000010000000000000010042000001000200002000400080010040000400004210042000020004000802000021080210002000020000200002108020080200040000421000210840000021084000042100001084000000100001000000000100000080010000008000080000800000001080200040008000000200002000000 0x80000000000000000000000000000000000000000000000000000000000000010000000001000000000000020000000842108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x0
def cwire35 : W := kw0 csig6 0x4010000000000080000002100000004000002008001000200802108001000000002000000004200002000000080200040100401004210002000000080000000000000000200000100001000200002000001000210000008021004210000100001000010002000420000010002008401084200802008020080210040108401004000000008020000000802000000000200000000420000000040008020000010002008000000010040000000 0x100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000100000000010842108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x0
def cwire36 : W := kw0 csig7 0x4000800000000004000002008000004010002000001004200042108400000000000100000004010002008000080000040008400084210800000000004000000008000000000000008000080010800000001080200000100420084200000100001004010042008421000010002000400084200002000420004210840008421084000000008000000000800000000000000000000401000000040008000000010002100000000010000000000 0x8000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000008000000010000000021084210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000 0x0
def cwire37 : W := kw0 csig8 0x4000040000000000200002000400004000002000401000200002108021000000000008000004000802000400080010040000400004210042000000000200000000400000010000000000000000042000001004200800000020004210000100001000010002000420080010002000400084210802000020000210040008401004000000008001000000800100000000010000000400080000040008001000010002008000000010002000000 0x400000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000400000000800000020000000842108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000 0x0
def cwire38 : W := kw0 csig9 0x10800000000084000000108000000010000008000004000840100401000000002100000000210000008000000200000108001080200802000000084000000008000000200000108001080210802000000080010000108401084010000000000004000040008001000000000008001004000800008400084010800100421080000000000020000000002000000000200000000021000000000000020000000000108000000000040000000 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000100000000000000000000000000842108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000 0x0
def cwire39 : W := kw0 csig10 0x10040000000080200000100400000000000008400000000800108021000000002008000000200800000400000210000100001000210042000000080200000000400000210000100001000200042000000004010800008001004210000000000000000000000020080000000008001004210800008000080010000100401004000000000021000000002100000000210000000020080000000000021000000000008000000000042000000 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000008000000000000000000000000800000421084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000 0x0
def cwire40 : W := kw0 csig11 0x0 0x1080000000008400000000800000021000000842108421084000000000000000210000000021000000000000021084210842108000000000000008400000010800000021084210842108000000000000108000000210842100000000000842108421084000000000000004210842108421084210842108421084210800000000000000002000000000200000000420000000042000000004200000108421084000000000421080000000000000 0x0
def cwire41 : W := kw0 csig12 0x200800000001004000000008000000210000100000084010042000420000000040100000000010000108000004000002008020084000840000000004000000108000004000002008020084010840000000080000000100400080000000008000084000840108401080000800100020080010000100401004200802008020084000000000400000000040000000004000000000001000000002000400004000842100000000000800000000 0x800000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000008000000000000000000000000000000000000000000100000000210800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000 0x0
def cwire42 : W := kw0 csig13 0x800000000004000000008000000010000000000004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1000000000008000000000800000020000000842108400000000000000000000200800000020080000040000021084210800000421080000000008020000010040000021084210800000421080000000100400000210840008400000000842108400000210840000000004210842108421084210842108400000000042108420000000000000000000210000000401000000040100000004010000108421000210800000421004000000000000 0x2
def cwire43 : W := kw0 csig14 0x800000000000000000000000000000000000000000000000000000000000000100000000010000008000000000000008000080000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1000000000008020000000840000020080000842108420000210840000000000200000000020000000000000021084210000000000000000000008001000010002000021084210040000400004210000100020000210802000021080000842108020000200002108000004210842108421084210840000021084000042100001080000000100000000200000000400080000040008000004000800108421080200040000401000200000000000 0x2
def cwire44 : W := kw0 csig15 0x40000000000000000000000000000000000000000000000000000000000000008000000000800000400000010000000000000010042000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000 0x80000000000420000000040000001080000840000021084210840000000000010000000001000000000000020000000842108000000000000000401000000802000020080000842108400004210000008020000000042100021080000802000421084200002108000004210840000421000000042108421084210842100001080000002100000000000000000020080000002008000000200800000000084200040000020080200000000000 0x2
def cwire45 : W := kw0 csig16 0x84000000000400000000002000001004000802000021084200002108000000010000000001004000002000020080000842108400004210000000400000000800000020000000842108000000000000008001000200042100020004200800100421084010002000420004210802000400084200042108421084210840008401004000002008000000000800000020000000002000400000200040008000084010002000020080010000000000 0x200000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000200000000400000010000000000000000042000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000 0x2
def cwire46 : W := kw0 csig17 0x200000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000200000000400000010000000000000000042000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000 0x84000000000400000000002000001004000802000021084200002108000000010000000001004000002000020080000842108400004210000000400000000800000020000000842108000000000000008001000200042100020004200800100421084010002000420004210802000400084200042108421084210840008401004000002008000000000800000020000000002000400000200040008000084010002000020080010000000000 0x2
def cwire47 : W := kw0 csig18 0x400000000000000000000000000000000000000000000400000000000000000000000000000000004000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x80010000000400080000000100001000000800008021084000800100001000010002000001000200000000020000200842108001000200002000400080000800000020000200842108001000200002008000000010042108001004010800000421084000000000000004210800008001004000842108421084210800100401000000002000020000000002000020000200002000020000200000000020084000000008020080000040000000 0x2
def cwire48 : W := kw0 csig19 0x1000000040008000000200800000420000000842108400000000000008021000200000008020000000800000421084210000000000000010042008000000210000000421084210000000000000000042100000004210800000000000210842108000000000000000020084210842108421084210800000000000000000000000004000000000001000200000100400000010040000000084000000108421000000000008401000000002000000 0x4000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000008000000000000000000000000000100000000000000000000004000000000000000000000000000000000000000400004000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x2
def cwire49 : W := kw0 csig20 0x4000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000008000000000000000000000000000100000000000000000000004000000000000000000000000000000000000000400004000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1000000040008000000200800000420000000842108400000000000008021000200000008020000000800000421084210000000000000010042008000000210000000421084210000000000000000042100000004210800000000000210842108000000000000000020084210842108421084210800000000000000000000000004000000000001000200000100400000010040000000084000000108421000000000008401000000002000000 0x2
def cwire50 : W := kw0 csig21 0x80000800000400004000000008001000010800000021084000040000400000010000100001000010000008020000000842108000080000800000400004000800008020000000842108000080010800008000080000042100400080000800000421084000040008001004210800000000000000042108421084210800000020080000002000000000000000000020000000002000001000200000000000084000000100020080000000000000 0x400000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000010000000000000000000000000000000800000000000000000000000000000000000000000000000000000000210800000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000 0x2
namespace BinarySearch
def rootGuard_b1 : ℕ := pL (table1.map fun _ => 16)
noncomputable def nextFirst_b1 (p q : Runner) (k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv p (lz 0) (mz 0) rootGuard_b1 k t z v y) true
        (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rootGuard_b1 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
    true (Nat.ble v.length 1)
noncomputable def b1first13f12 : Runner := look1 (lz 0) (mz 0) rootGuard_b1 13 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf0 : b1first13f12 11 1 (0x9cad49d2b5a4e96a5695ad675ad296ad2b5a52d6a4e75ad273adab5aceb59d6b49d674a529495295ad2b49dab4ad6b5956939d2b6ad2b6a52b3a5272ad2b4ace95adab2a52b5a52939ca96a52b6a52b39ce76ada94a5675a5674c52d695a54ad692a4e549d694a56b49d274ad273ace75bd6959d675a4e73bd6b3ace95a5695a569594a549d694a5ad49ca749d2b3952749cab39d6b6a52d4a52749ce75952b494e94a5294a4a5294e739da9294631) [cwire22, cwire23, cwire24, cwire25, cwire26, cwire27, cwire28, cwire29, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf1 : b1first13f12 11 1 (0x9ceb5a56d5ad2759d294a5253adab5ad273a5294a5695a52b4adad7b56d5a56b39d674a529494eb6b56b5a56b3a52d69da94a56d6b56d6ad6b4ad671a4e94a4a74a56b19ce94a4e7294a759d2959d2b394a549d29494e94a56b4bd2f7a5a739ce92946548ce9494eb49d2729d2b4ad695b5ad6a56959d693b56d5b56b5a5ad6ad695a4e739ce96adab49ce95a56b48ce539c6928d6b6b56b4a4a329ce359d294a4ed5a5ab49ca5294eb49d69284251) [cwire22, cwire23, cwire31, cwire24, cwire26, cwire27, cwire28, cwire29, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf2 : b1first13f12 11 1 (0xa4ab49d6b4a4eb6ada96a5a94ad2d4ad294a56b5a4eb59d275adab5acef5ad6b2a5695ad6959ce95ad6949d6b3a52b59d6739d6b5ad6b5a56b4a5252b56d4a52b5adab2a52d6a5674a4ab5ad2d5ad2b3a5255a56959d2b3a5674b52d695a92a52939ca55952959d2b49d693a5275aceb5ad695ad6b594eb3ad6b3aced5a5695b5695952559d294b5a94a4a74a52939d6959ce94956b6a5a94a4e539d255a527494e96a52d494a5294e759d2928ca31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire32, cwire28, cwire29, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf3 : b1first13f12 11 1 (0xa4ad39d6b59ceb7a5a96b5295a52d69d295a5ad49ce94a4e75ad2b5acef7aceb4a5a75ad6b49d275ad6b39dad4a5694952729d6b6a56b69d6d49d273ad6d4b4ab5b5eb39d6b5a5293a4ab79d2d79d2b395295ada96956949d672c4ad696294a52939ce569ce96a4eb49dab2ace74a4e94b5695a5a949ceb3bceb3aced795695b5e55952559d694b5ad4a4a54a52b39d2959ced49d2b6a5ad2a4e749d6749ce9394e96a52d2a465194e759da9294a31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire33, cwire29, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf4 : b1first13f12 11 1 (0xa4ad4956b5a4ab7ad696b5a55ad2d6acab4a5ad69ceb5aca74a56b5acef79d672a5a94ad6b595294ad6b495ad4ad2959d69295295a56b6a56d3a4e53b52d4b5276adeb3aceb6a56b29ca96a52d7ad2b3a4a56a5a96a4eb595273c52d696252a5694a4a5595296a56b49da749ce74a4eb5bd695ade7394e92b52b3aceb69d695b5e9594a559d674b5ad2a4a74a52b29d6759ced29d696a5ad4952549d675a52b294a96a52d494a328ce759da5294a31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire34, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf5 : b1first13f12 11 1 (0xa4ad49d6b5a4eb7ada96b5695ad2d6a52b5a5ad5a52b5ad275ad6b5ad2f7ad2b4a5a95ad6b59d295ad6b49dad4ad6b59d6939d6b6ad6b6a56d4a5273b56d4b4eb6b5eb3a56d6ad6b4a4ab7a52d7a52b49d296ada969d6b5a5673c4ed69e294ad6b4a4e569d296a52b4a5ab3ad295ad2b5bdab6adeb5a4eb3bd2b3ad2d79d695b5e759d2559d694b5ad4a4a74a52b39d6959ced49d6b6a5ad3a52749d675a52b494e96a52d3a4a5294e759da9294a31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire33, cwire29, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf6 : b1first13f12 11 1 (0xa4ed5a52d4ad295a56b5a5674ada94ad294ad2b5a56759d2b3adab7ad6b59d6b2a5695ad6959d2b6b5295a5ab4ad6d695a74a52d5b52d5ad2b3ad651ad2b5a4e94a56b19ceb5ad2739ce95a56b5a56b49ce55a56b49d273a56b4b52d6a5a52a52b29ca74952b49d2b5a5273a52b3ad675ad6d59d67595673ad6b5ad695a56d5a5695a4a749d296a5a94a4e959d69495274a4a93956b6b5294a4e53a4e5595274a4ed4a5a9494a5294eb39d2928c651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire35, cwire28, cwire29, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf7 : b1first13f12 11 1 (0xa4ef4a52d69d2969d6b5ad275a5a969d295b52d49d274a4eb3ad2b7bceb59ceb4a5a75ad6b49d696b52d3a5eb5a5ab595693a52d7a52d79d2b39d692a52b5aca94adad29d294a4e729ce969d6b69d6d394e75adad4956749d6b2c4ad895a54a52b29ce949ced4a4eb69d272ace93a5274b56b69d6749d673bceb5bce95956d7a565594a749d696a5ad4a4e759d6d494e74a4ab39d2b6b52d2a4e74ace7494e93a4ed4a5a92a465194eb39da9294651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire36, cwire29, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf8 : b1first13f12 11 1 (0xa4ef59d2d6aca96a52b5ad655ada96acab4b52d69d675aca93a56b7bd6b59d672a5a94ad6b5956b5b52d595eb5b52b695ab29d2b6ad2d7ad2b3ace52aceb5ace75a5ad2a4e95ad29294a759d6b6a56d49ca56a5ad4a4e7595293c52d8a5a52a56d2a4a74952d4a56b6ad2749ce93a5675bd6d79d67395272b52b4b52959d6d7a5695a4a749d676a5ad2a4e959d6d295254a4ab29d696b52d495254ace75952b29cad4a5a9494a328ceb39da5294651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire37, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf9 : b1first13f12 11 1 (0xa4ef5a52d6ace96a56b5ad675ada96aceb5b52d6a5675aceb4adab7bd6b5a5693a5a95ad6b59d6b6b52d59deb5b56d695ab3a56d7b52d7ad2b4ad272ad2b5ace95adad2a52b5ad2939ce96a56b6a56d49ce76adad4a52759d6b4c52d8a5a73ad6d2a4e959d6d4a56b6ad294a52b4ad675bd6d79d6949d693bd6d5bd6b6a56d7a5695a4e749d696a5ad3a4e959d6d395274a4ab39d6b6b52d49d274ace75952b3a4ed4a5a949ca5294eb39da7294651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire37, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf10 : b1first13f12 11 1 (0xaced4a5ad49d2b6a5ad6a5294a5ad49d274ad6b49d2949ceb5ad2f7acef5aceb2ada96b5a94a5296b5a93a5ad4a56b59d673a5ad5a5ad59dab59d652ad6d6a4ab4adad29d2b5ad273a52b59dad59dab395254a56b5952939d6b2b4b1695a929ce9294a7594eb59ced59d692a4e94a5294adab5a5694956b3acef5aced595ed5b5655952759d296b5a94ace75ad6949d295ace94952b6b5a92a4a53a52549ce73a4ed6a5ad29465194eb59d2928ca51) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire38, cwire29, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf11 : b1first13f12 11 1 (0xaced59dad4acab6ad6d6a5a54adad4aca93ad6b59d6b59ca94a56f7ad6f59d672adab5b5a96952b5b5a9595ad4ad2b6a5a729d6b5adad5adab3ace52b52d6a5275a5ad2a4eb6b56729ce95a5ad5adab5a4a559d6b59ceb395293b5316a5a529d2b39c6548ceb59d2d5a56739ce94a56b5aded5ad67395292ad2d4ad2b59ded5b5695a4a759d276b5a92ace95ad6929d675ace9295696b5a9494e33a5255a52729cad6a5ad494a328ceb59d2528ca51) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire39, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf12 : b1first13f12 11 1 (0xaced5a5ad4aceb6adad6a5a74adad4ace94ad6b5a56b59ceb5adaf7ad6f5a5693adab6b5a969d2b6b5a959dad4ad6d6a5a73a5ad6b5ad5adab4ad272b56d6a5295adad2a52d6b5673a52b6adad5adab5a4e75a56b59d2b39d6b4b5316a5a73a52b39ca75952b59d2d5a5693a52b5ad6b5aded5ad6949d6b3b56f5b56d6a5ed5b5695a4e759d296b5a93ace95ad6939d695ace93956b6b5a949ce53a5255a5273a4ed6a5ad49ca5294eb59d2728ca51) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire39, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf13 : b1first13f12 11 1 (0xacef49dad6ad2b7a56d6b5a95a5ad6ad294b5ad6a5294a5294a5af7bd6f7ad6b4ade95b5ad6a5695b5ad5a5ef5b5ad59d6949d6b6b5ad7adaf5ad693ad2d6b52b5adef3ad6d5ad2949ce96adad7adaf5a5295a5ad6a5694a5294c5318a6294ad2b39ca75956d6a56f6adab4ad2b5ad294b5ab6a5ab5a5292b56d4b56b6a5ed7b5e97a52759d676b5ad4ace75ad6d49d275aced49d296b5ad4a4e54ad6749ce949cad6a5ad4a46318ceb59da9294a51) [cwire40, cwire22, cwire23, cwire24, cwire26, cwire27, cwire30] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf14 : b1first13f12 11 1 (0xacef4a5ab69d2b7a5ad5b5295a5ad6a5295b5ab49d294a4eb5a52f6bced7ad294ade96b56d4a5696b5ad4a5ef4a5ab59d693a5ab7a5ab79d6f5a5293ad6d6b4eb5b5ef29d6b5ad293a52979dab79d6f39ce95adad69d6949d6b3c4f189e294a52b39ce9694ed69cef59d6b3a4e94a5294b5ab6a5a949d6b2bcef4bceb79deb7ade779ce759d696b56d4ace75ad2d49d295acad49d2b6b5ad3a4e74ad6549ce93a4ad69d6b3a465194eb595a9294a51) [cwire22, cwire23, cwire24, cwire27, cwire28, cwire41, cwire29, cwire30] = false := by
  decide +kernel
noncomputable def b1first13f13 : Runner := look1 (lz 0) (mz 0) rootGuard_b1 13 13
noncomputable def b1plain13f13 : Runner := look (lz 0) (mz 0) rootGuard_b1 13
noncomputable def b1cuts0 : Runner := (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt b1first13f12 11 1 (0x9cad49d2b5a4e96a5695ad675ad296ad2b5a52d6a4e75ad273adab5aceb59d6b49d674a529495295ad2b49dab4ad6b5956939d2b6ad2b6a52b3a5272ad2b4ace95adab2a52b5a52939ca96a52b6a52b39ce76ada94a5675a5674c52d695a54ad692a4e549d694a56b49d274ad273ace75bd6959d675a4e73bd6b3ace95a5695a569594a549d694a5ad49ca749d2b3952749cab39d6b6a52d4a52749ce75952b494e94a5294a4a5294e739da9294631) [cwire22, cwire23, cwire24, cwire25, cwire26, cwire27, cwire28, cwire29, cwire30]) 11 1 (0x9ceb5a56d5ad2759d294a5253adab5ad273a5294a5695a52b4adad7b56d5a56b39d674a529494eb6b56b5a56b3a52d69da94a56d6b56d6ad6b4ad671a4e94a4a74a56b19ce94a4e7294a759d2959d2b394a549d29494e94a56b4bd2f7a5a739ce92946548ce9494eb49d2729d2b4ad695b5ad6a56959d693b56d5b56b5a5ad6ad695a4e739ce96adab49ce95a56b48ce539c6928d6b6b56b4a4a329ce359d294a4ed5a5ab49ca5294eb49d69284251) [cwire22, cwire23, cwire31, cwire24, cwire26, cwire27, cwire28, cwire29, cwire30]) 11 1 (0xaced4a5ad49d2b6a5ad6a5294a5ad49d274ad6b49d2949ceb5ad2f7acef5aceb2ada96b5a94a5296b5a93a5ad4a56b59d673a5ad5a5ad59dab59d652ad6d6a4ab4adad29d2b5ad273a52b59dad59dab395254a56b5952939d6b2b4b1695a929ce9294a7594eb59ced59d692a4e94a5294adab5a5694956b3acef5aced595ed5b5655952759d296b5a94ace75ad6949d295ace94952b6b5a92a4a53a52549ce73a4ed6a5ad29465194eb59d2928ca51) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire38, cwire29, cwire30]) 11 1 (0xaced59dad4acab6ad6d6a5a54adad4aca93ad6b59d6b59ca94a56f7ad6f59d672adab5b5a96952b5b5a9595ad4ad2b6a5a729d6b5adad5adab3ace52b52d6a5275a5ad2a4eb6b56729ce95a5ad5adab5a4a559d6b59ceb395293b5316a5a529d2b39c6548ceb59d2d5a56739ce94a56b5aded5ad67395292ad2d4ad2b59ded5b5695a4a759d276b5a92ace95ad6929d675ace9295696b5a9494e33a5255a52729cad6a5ad494a328ceb59d2528ca51) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire39, cwire30]) 11 1 (0xaced5a5ad4aceb6adad6a5a74adad4ace94ad6b5a56b59ceb5adaf7ad6f5a5693adab6b5a969d2b6b5a959dad4ad6d6a5a73a5ad6b5ad5adab4ad272b56d6a5295adad2a52d6b5673a52b6adad5adab5a4e75a56b59d2b39d6b4b5316a5a73a52b39ca75952b59d2d5a5693a52b5ad6b5aded5ad6949d6b3b56f5b56d6a5ed5b5695a4e759d296b5a93ace95ad6939d695ace93956b6b5a949ce53a5255a5273a4ed6a5ad49ca5294eb59d2728ca51) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire39, cwire30]) 11 1 (0xacef49dad6ad2b7a56d6b5a95a5ad6ad294b5ad6a5294a5294a5af7bd6f7ad6b4ade95b5ad6a5695b5ad5a5ef5b5ad59d6949d6b6b5ad7adaf5ad693ad2d6b52b5adef3ad6d5ad2949ce96adad7adaf5a5295a5ad6a5694a5294c5318a6294ad2b39ca75956d6a56f6adab4ad2b5ad294b5ab6a5ab5a5292b56d4b56b6a5ed7b5e97a52759d676b5ad4ace75ad6d49d275aced49d296b5ad4a4e54ad6749ce949cad6a5ad4a46318ceb59da9294a51) [cwire40, cwire22, cwire23, cwire24, cwire26, cwire27, cwire30]) 11 1 (0xacef4a5ab69d2b7a5ad5b5295a5ad6a5295b5ab49d294a4eb5a52f6bced7ad294ade96b56d4a5696b5ad4a5ef4a5ab59d693a5ab7a5ab79d6f5a5293ad6d6b4eb5b5ef29d6b5ad293a52979dab79d6f39ce95adad69d6949d6b3c4f189e294a52b39ce9694ed69cef59d6b3a4e94a5294b5ab6a5a949d6b2bcef4bceb79deb7ade779ce759d696b56d4ace75ad2d49d295acad49d2b6b5ad3a4e74ad6549ce93a4ad69d6b3a465194eb595a9294a51) [cwire22, cwire23, cwire24, cwire27, cwire28, cwire41, cwire29, cwire30]) 11 1 (0xa4ab49d6b4a4eb6ada96a5a94ad2d4ad294a56b5a4eb59d275adab5acef5ad6b2a5695ad6959ce95ad6949d6b3a52b59d6739d6b5ad6b5a56b4a5252b56d4a52b5adab2a52d6a5674a4ab5ad2d5ad2b3a5255a56959d2b3a5674b52d695a92a52939ca55952959d2b49d693a5275aceb5ad695ad6b594eb3ad6b3aced5a5695b5695952559d294b5a94a4a74a52939d6959ce94956b6a5a94a4e539d255a527494e96a52d494a5294e759d2928ca31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire32, cwire28, cwire29, cwire30]) 11 1 (0xa4ad39d6b59ceb7a5a96b5295a52d69d295a5ad49ce94a4e75ad2b5acef7aceb4a5a75ad6b49d275ad6b39dad4a5694952729d6b6a56b69d6d49d273ad6d4b4ab5b5eb39d6b5a5293a4ab79d2d79d2b395295ada96956949d672c4ad696294a52939ce569ce96a4eb49dab2ace74a4e94b5695a5a949ceb3bceb3aced795695b5e55952559d694b5ad4a4a54a52b39d2959ced49d2b6a5ad2a4e749d6749ce9394e96a52d2a465194e759da9294a31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire33, cwire29, cwire30]) 11 1 (0xa4ad4956b5a4ab7ad696b5a55ad2d6acab4a5ad69ceb5aca74a56b5acef79d672a5a94ad6b595294ad6b495ad4ad2959d69295295a56b6a56d3a4e53b52d4b5276adeb3aceb6a56b29ca96a52d7ad2b3a4a56a5a96a4eb595273c52d696252a5694a4a5595296a56b49da749ce74a4eb5bd695ade7394e92b52b3aceb69d695b5e9594a559d674b5ad2a4a74a52b29d6759ced29d696a5ad4952549d675a52b294a96a52d494a328ce759da5294a31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire34, cwire30]) 11 1 (0xa4ad49d6b5a4eb7ada96b5695ad2d6a52b5a5ad5a52b5ad275ad6b5ad2f7ad2b4a5a95ad6b59d295ad6b49dad4ad6b59d6939d6b6ad6b6a56d4a5273b56d4b4eb6b5eb3a56d6ad6b4a4ab7a52d7a52b49d296ada969d6b5a5673c4ed69e294ad6b4a4e569d296a52b4a5ab3ad295ad2b5bdab6adeb5a4eb3bd2b3ad2d79d695b5e759d2559d694b5ad4a4a74a52b39d6959ced49d6b6a5ad3a52749d675a52b494e96a52d3a4a5294e759da9294a31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire33, cwire29, cwire30]) 11 1 (0xa4ed5a52d4ad295a56b5a5674ada94ad294ad2b5a56759d2b3adab7ad6b59d6b2a5695ad6959d2b6b5295a5ab4ad6d695a74a52d5b52d5ad2b3ad651ad2b5a4e94a56b19ceb5ad2739ce95a56b5a56b49ce55a56b49d273a56b4b52d6a5a52a52b29ca74952b49d2b5a5273a52b3ad675ad6d59d67595673ad6b5ad695a56d5a5695a4a749d296a5a94a4e959d69495274a4a93956b6b5294a4e53a4e5595274a4ed4a5a9494a5294eb39d2928c651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire35, cwire28, cwire29, cwire30]) 11 1 (0xa4ef4a52d69d2969d6b5ad275a5a969d295b52d49d274a4eb3ad2b7bceb59ceb4a5a75ad6b49d696b52d3a5eb5a5ab595693a52d7a52d79d2b39d692a52b5aca94adad29d294a4e729ce969d6b69d6d394e75adad4956749d6b2c4ad895a54a52b29ce949ced4a4eb69d272ace93a5274b56b69d6749d673bceb5bce95956d7a565594a749d696a5ad4a4e759d6d494e74a4ab39d2b6b52d2a4e74ace7494e93a4ed4a5a92a465194eb39da9294651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire36, cwire29, cwire30]) 11 1 (0xa4ef59d2d6aca96a52b5ad655ada96acab4b52d69d675aca93a56b7bd6b59d672a5a94ad6b5956b5b52d595eb5b52b695ab29d2b6ad2d7ad2b3ace52aceb5ace75a5ad2a4e95ad29294a759d6b6a56d49ca56a5ad4a4e7595293c52d8a5a52a56d2a4a74952d4a56b6ad2749ce93a5675bd6d79d67395272b52b4b52959d6d7a5695a4a749d676a5ad2a4e959d6d295254a4ab29d696b52d495254ace75952b29cad4a5a9494a328ceb39da5294651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire37, cwire30]) 11 1 (0xa4ef5a52d6ace96a56b5ad675ada96aceb5b52d6a5675aceb4adab7bd6b5a5693a5a95ad6b59d6b6b52d59deb5b56d695ab3a56d7b52d7ad2b4ad272ad2b5ace95adad2a52b5ad2939ce96a56b6a56d49ce76adad4a52759d6b4c52d8a5a73ad6d2a4e959d6d4a56b6ad294a52b4ad675bd6d79d6949d693bd6d5bd6b6a56d7a5695a4e749d696a5ad3a4e959d6d395274a4ab39d6b6b52d49d274ace75952b3a4ed4a5a949ca5294eb39da7294651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire37, cwire30])
lemma b1cuts0_eq : b1cuts0 = b1first13f12 := by
  simp only [b1cuts0, cutAt_eq b1leaf0, cutAt_eq b1leaf1, cutAt_eq b1leaf10, cutAt_eq b1leaf11, cutAt_eq b1leaf12, cutAt_eq b1leaf13, cutAt_eq b1leaf14, cutAt_eq b1leaf2, cutAt_eq b1leaf3, cutAt_eq b1leaf4, cutAt_eq b1leaf5, cutAt_eq b1leaf6, cutAt_eq b1leaf7, cutAt_eq b1leaf8, cutAt_eq b1leaf9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf15 : b1first13f13 12 1 (0xacef5a5ad6ad2b7adad6b5a95adad6ad2b5b5ad6a56b5ad2b5adaf7bd6f7ad6b4adeb6b5ad6a56b6b5ad5a5ef5b5ad6a5ab4a5ad7b5ad7adaf5ad693b56d6b52b6b5ef3ad6d6b56b4a52b7adad7adaf5a5296adad6a56b5a56b4c5318a6294ad6d4a4e969d6d6a56f6adab4ad2b5ad6b5bded7adeb5a56b3bd6f5bd6d7a5ed7b5e97a52759d696b5ad4ace95ad6d49d695aced49d6b6b5ad4a5274ad675a52b4a4ed6a5ad4a4a5294eb59da9294a51) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire30] = false := by
  change nextFirst_b1 b1plain13f13 b1first13f12 12 1 (0xacef5a5ad6ad2b7adad6b5a95adad6ad2b5b5ad6a56b5ad2b5adaf7bd6f7ad6b4adeb6b5ad6a56b6b5ad5a5ef5b5ad6a5ab4a5ad7b5ad7adaf5ad693b56d6b52b6b5ef3ad6d6b56b4a52b7adad7adaf5a5296adad6a56b5a56b4c5318a6294ad6d4a4e969d6d6a56f6adab4ad2b5ad6b5bded7adeb5a56b3bd6f5bd6d7a5ed7b5e97a52759d696b5ad4ace95ad6d49d695aced49d6b6b5ad4a5274ad675a52b4a4ed6a5ad4a4a5294eb59da9294a51) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire30] = false
  rewrite [← b1cuts0_eq]
  decide +kernel
noncomputable def b1cuts1 : Runner := (cutAt b1first13f13 12 1 (0xacef5a5ad6ad2b7adad6b5a95adad6ad2b5b5ad6a56b5ad2b5adaf7bd6f7ad6b4adeb6b5ad6a56b6b5ad5a5ef5b5ad6a5ab4a5ad7b5ad7adaf5ad693b56d6b52b6b5ef3ad6d6b56b4a52b7adad7adaf5a5296adad6a56b5a56b4c5318a6294ad6d4a4e969d6d6a56f6adab4ad2b5ad6b5bded7adeb5a56b3bd6f5bd6d7a5ed7b5e97a52759d696b5ad4ace95ad6d49d695aced49d6b6b5ad4a5274ad675a52b4a4ed6a5ad4a4a5294eb59da9294a51) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire30])
lemma b1cuts1_eq : b1cuts1 = b1first13f13 := by
  simp only [b1cuts1, cutAt_eq b1leaf15]
noncomputable def b1c0run (H ph : ℕ) : Bool := rootCached b1plain13f13 b1cuts1 [] table1 0 13 1 H ph
lemma b1c0run_eq (H ph : ℕ) : b1c0run H ph = chk [] table1 0 13 1 H ph := by
  unfold b1c0run
  rewrite [b1cuts1_eq]
  exact rootCached_self [] table1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf16 : b1first13f12 11 1 (0x9cab59ceb4b4e95ad6759de94b5294bd2b4a4eb7ad296a5274ade75ad6b3adeb29d294a52769ceb5ace969d673b52d695a939d2b5b4eb5b4e74b5251b52b39d6b5a5691ad2d6a56749c694aceb4b4e94ad256a5693ad294a5675b5a96a5292ad6b2a4a54956939da74ace95a5695b5296b52b6a52b594e93ada93ad2b4ace95a4ed3a52549d294a5a949ca94952939567494a7495ab6a5296a52539ca569d69494e94a529694e5394e739d2928c631) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire32, cwire28, cwire29, cwire37] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf17 : b1first13f12 11 1 (0x9cad49ceb5ace96a5675ad695ad296ad2b5a52d6a5275ace74ad675ad6b5ad6b49d674a52959d295aceb59da94b56b58d6929d2b6aceb6ace94ad272ad2b3aceb5ada92a56b5a52939c6969ceb6a4e949d296ada94a56759d673c5296a5a94ad6b2a4e559d294a5674ad2b4ad294ad275bd2b69d6949ce93bd293ad2b69ce95a5693a52549d694a5ad49ca74952b39527494ab49d6b6a52d4a52749ce75952b394e94a5294a4a5294e739da9294631) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire33, cwire29, cwire37] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf18 : b1first13f12 11 1 (0x9cad594eb5b4a96ad275ade55b5296bcad4a52d8a5296b4a73a5a75ad6b59de729d693a5296952b4aceb695a94bd2b695ab294e95aceb6b4e93b4e52b4eb3ad676a5a92b4eb6a56b294675a4eb6b4e94aca57a5a94b4e9695274c5a96a5a52adab3aca5495694a5e74ad2769d294ad296c52b6a5a7394e72b5693ad295a4e95a56d3a4a549d674a5ad29ca94952b29565494ab29da96a52d6956549ce769d6d294a94a529694e338ce739da5294631) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire34, cwire37] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf19 : b1first13f12 11 1 (0x9cad59ceb5b4e96ad695ade95b5276bd2d5a4ed8ad276b5273ade95ad694a5eb49d694a52969d2b5aceb69da94bd6d695ab39d2b6b4eb6b4e94b5272b52b4ad6b6adab2b56d6ad6b49ca96ad2b6b52b5ad297ada93b5676a5675c5ab6a5674b5ab2ace549da93a5e94ace96ad694b5276c56b69d695a4e73bdab3ad295ad2959d2d4a4e549d6949dad49ca94952b3956749cab49dab6a4ed6a56749ca76956d494e93a5276a4e5394e729da9294631) [cwire22, cwire23, cwire25, cwire26, cwire27, cwire28, cwire29, cwire37] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf20 : b1first13f12 11 1 (0xa4ef5a4ed6ad296a56b5ada95ada76ad2b5b4ed6a5675aceb3ad697bd694a56b4a5a95ad6b6a56b6b4ed5a5e95b5ad695ab3a52d7aced7ace94ad692ad2b5ad2b5adad2ad6b5ad2939ce96a56b6ad6d5a5296adad3a56759d6b3c52b8a5674ad6d2a4e949d2d3a5696ace94ad2b4ad675bd6d79d6949d673bd2b5bd2959d2d79d294a4e749d6969dad4a4e95956d495274a4ab49d6b6b4ed4a5274aca75952b3a4ed3a5a74a4a5294eb29da9294651) [cwire22, cwire23, cwire26, cwire27, cwire28, cwire36, cwire29, cwire37] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf21 : b1first13f12 11 1 (0xa4ef5a52b6ad296a56b4ad695ada96b52b5b52b6a5675aceb4a56b6bd695ada94a5a95ad2b5a56b6b52d6a5eb4b5ad695ab3a56b7ad2b7aceb5b5292ad2b5ad2b5adad1a56b5ad2939ce769d696a52d4a4e96adad4ad6759d6b4c56d8ada94ad6d2a4e95952d49d6b5aceb5a52b4ad675bd6d79d6949d692bd2d4bd296a56b79d6b5ace749d696a56d4a4e959d2d495274a46b49d6b6b52d5a5274ace55952b3a4ad49d675a4a5294eb395a9294651) [cwire22, cwire23, cwire24, cwire27, cwire28, cwire41, cwire29, cwire37] = false := by
  decide +kernel
noncomputable def b1cuts2 : Runner := (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt b1first13f12 11 1 (0x9cab59ceb4b4e95ad6759de94b5294bd2b4a4eb7ad296a5274ade75ad6b3adeb29d294a52769ceb5ace969d673b52d695a939d2b5b4eb5b4e74b5251b52b39d6b5a5691ad2d6a56749c694aceb4b4e94ad256a5693ad294a5675b5a96a5292ad6b2a4a54956939da74ace95a5695b5296b52b6a52b594e93ada93ad2b4ace95a4ed3a52549d294a5a949ca94952939567494a7495ab6a5296a52539ca569d69494e94a529694e5394e739d2928c631) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire32, cwire28, cwire29, cwire37]) 11 1 (0x9cad49ceb5ace96a5675ad695ad296ad2b5a52d6a5275ace74ad675ad6b5ad6b49d674a52959d295aceb59da94b56b58d6929d2b6aceb6ace94ad272ad2b3aceb5ada92a56b5a52939c6969ceb6a4e949d296ada94a56759d673c5296a5a94ad6b2a4e559d294a5674ad2b4ad294ad275bd2b69d6949ce93bd293ad2b69ce95a5693a52549d694a5ad49ca74952b39527494ab49d6b6a52d4a52749ce75952b394e94a5294a4a5294e739da9294631) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire33, cwire29, cwire37]) 11 1 (0x9cad594eb5b4a96ad275ade55b5296bcad4a52d8a5296b4a73a5a75ad6b59de729d693a5296952b4aceb695a94bd2b695ab294e95aceb6b4e93b4e52b4eb3ad676a5a92b4eb6a56b294675a4eb6b4e94aca57a5a94b4e9695274c5a96a5a52adab3aca5495694a5e74ad2769d294ad296c52b6a5a7394e72b5693ad295a4e95a56d3a4a549d674a5ad29ca94952b29565494ab29da96a52d6956549ce769d6d294a94a529694e338ce739da5294631) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire34, cwire37]) 11 1 (0x9cad59ceb5b4e96ad695ade95b5276bd2d5a4ed8ad276b5273ade95ad694a5eb49d694a52969d2b5aceb69da94bd6d695ab39d2b6b4eb6b4e94b5272b52b4ad6b6adab2b56d6ad6b49ca96ad2b6b52b5ad297ada93b5676a5675c5ab6a5674b5ab2ace549da93a5e94ace96ad694b5276c56b69d695a4e73bdab3ad295ad2959d2d4a4e549d6949dad49ca94952b3956749cab49dab6a4ed6a56749ca76956d494e93a5276a4e5394e729da9294631) [cwire22, cwire23, cwire25, cwire26, cwire27, cwire28, cwire29, cwire37]) 11 1 (0xa4ef5a4ed6ad296a56b5ada95ada76ad2b5b4ed6a5675aceb3ad697bd694a56b4a5a95ad6b6a56b6b4ed5a5e95b5ad695ab3a52d7aced7ace94ad692ad2b5ad2b5adad2ad6b5ad2939ce96a56b6ad6d5a5296adad3a56759d6b3c52b8a5674ad6d2a4e949d2d3a5696ace94ad2b4ad675bd6d79d6949d673bd2b5bd2959d2d79d294a4e749d6969dad4a4e95956d495274a4ab49d6b6b4ed4a5274aca75952b3a4ed3a5a74a4a5294eb29da9294651) [cwire22, cwire23, cwire26, cwire27, cwire28, cwire36, cwire29, cwire37]) 11 1 (0xa4ef5a52b6ad296a56b4ad695ada96b52b5b52b6a5675aceb4a56b6bd695ada94a5a95ad2b5a56b6b52d6a5eb4b5ad695ab3a56b7ad2b7aceb5b5292ad2b5ad2b5adad1a56b5ad2939ce769d696a52d4a4e96adad4ad6759d6b4c56d8ada94ad6d2a4e95952d49d6b5aceb5a52b4ad675bd6d79d6949d692bd2d4bd296a56b79d6b5ace749d696a56d4a4e959d2d495274a46b49d6b6b52d5a5274ace55952b3a4ad49d675a4a5294eb395a9294651) [cwire22, cwire23, cwire24, cwire27, cwire28, cwire41, cwire29, cwire37])
lemma b1cuts2_eq : b1cuts2 = b1first13f12 := by
  simp only [b1cuts2, cutAt_eq b1leaf16, cutAt_eq b1leaf17, cutAt_eq b1leaf18, cutAt_eq b1leaf19, cutAt_eq b1leaf20, cutAt_eq b1leaf21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf22 : b1first13f13 12 1 (0xa4ef6a52d6bd296ad6b5ade95b5a96bd2d5b52d8ada96b52b4adeb7bdeb5adeb4a5ab5ad6b7a56d6b52d7a5eb5c5af79ded4a56d7bd2d7bd2b5bd692b52b5ad6b6adad2b56d6b56b49ce96ad6b6b56d6ad297adad4b5696a56b5c5ad8b5a94b5af3ace959dad4a5eb6bd2b6ad6d5b5a96c5af8a5ab5a5693bdad5bdab6ad6d7a56d5b52749d696a5ad4a4eb59d6d495674a4ab49dab6b52d6a5674ace769d6d4a4ed4a5a96a4e5394eb39da9294651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire37] = false := by
  change nextFirst_b1 b1plain13f13 b1first13f12 12 1 (0xa4ef6a52d6bd296ad6b5ade95b5a96bd2d5b52d8ada96b52b4adeb7bdeb5adeb4a5ab5ad6b7a56d6b52d7a5eb5c5af79ded4a56d7bd2d7bd2b5bd692b52b5ad6b6adad2b56d6b56b49ce96ad6b6b56d6ad297adad4b5696a56b5c5ad8b5a94b5af3ace959dad4a5eb6bd2b6ad6d5b5a96c5af8a5ab5a5693bdad5bdab6ad6d7a56d5b52749d696a5ad4a4eb59d6d495674a4ab49dab6b52d6a5674ace769d6d4a4ed4a5a96a4e5394eb39da9294651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire37] = false
  rewrite [← b1cuts2_eq]
  decide +kernel
noncomputable def b1cuts3 : Runner := (cutAt b1first13f13 12 1 (0xa4ef6a52d6bd296ad6b5ade95b5a96bd2d5b52d8ada96b52b4adeb7bdeb5adeb4a5ab5ad6b7a56d6b52d7a5eb5c5af79ded4a56d7bd2d7bd2b5bd692b52b5ad6b6adad2b56d6b56b49ce96ad6b6b56d6ad297adad4b5696a56b5c5ad8b5a94b5af3ace959dad4a5eb6bd2b6ad6d5b5a96c5af8a5ab5a5693bdad5bdab6ad6d7a56d5b52749d696a5ad4a4eb59d6d495674a4ab49dab6b52d6a5674ace769d6d4a4ed4a5a96a4e5394eb39da9294651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire37])
lemma b1cuts3_eq : b1cuts3 = b1first13f13 := by
  simp only [b1cuts3, cutAt_eq b1leaf22]
noncomputable def b1c1run (H ph : ℕ) : Bool := rootCached b1plain13f13 b1cuts3 [] table1 0 13 1 H ph
lemma b1c1run_eq (H ph : ℕ) : b1c1run H ph = chk [] table1 0 13 1 H ph := by
  unfold b1c1run
  rewrite [b1cuts3_eq]
  exact rootCached_self [] table1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf23 : b1first13f12 11 1 (0x9cad49ceb5a5296a5675ada75ad296ad2b5a52d6a4e95ace93ad675aceb59d6b49d674a52959d295aceb4a5a94adab5956939ceb6a4eb6a4e93a5692ad2b3ad295ada92ad2b59d2929ca96a4eb6ace93a4e76ada94a56959d693c529695a54ad693a4e749d294a56749d274ad294ace95bd295a5a749d273bd294b4e959ce95a569394a549d694a5ad49ca74952b49527494ab39d6b6a52d4a52749ce759d2b39ce94a5294a4a5294e739da9294631) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire36, cwire29, cwire34] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf24 : b1first13f12 11 1 (0xa4ab49d6b3a52b6ada96a5a94ad2d4ad2949d6b6a4eb5a4e95ad6b59cef5ad6b2a5695ad675a4e95ad674a56b3ad6b59d6739d6b4a56b4a5695a5652b56d4a52b5ada92ad2d6a5693a4eb5a52d5ad273a5255a5675a52b49d693b52d495a92a52739ca55952759d6939d694a5295aceb5b5694ada94952b3ad2d4a4ed59d693b5693952559d294b5a94a4a74a52749d6959ce94956b6a5a94a4e5395255a52939ce96a52d494a5294e759d2928ca31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire38, cwire29, cwire34] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf25 : b1first13f12 11 1 (0xa4ad49d695a52b7ada95b5a95ad2d6b52b5a5ab6a4eb5ace95a56b4aced7ada94a5a95ad2b5a5295ad6b5a5ad3adab59d6939d696a5696a52d5ad293b56d4b56b6b5eb2ad6d6a56b3a4e97a52b7aceb3ace96ada96ad6b59d694c56d69e294ad694a4e76952969d6b39d6b5a5295aceb5bd695ade949d2b2bd2d3b4eb7a5675adeb59ce559d694b56d4a4a74a4eb49d6959cad49d6b6a5ad5a52749d655a52b39ca969ceb5a4a5294e7595a9294a31) [cwire22, cwire23, cwire24, cwire27, cwire28, cwire41, cwire29, cwire34] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf26 : b1first13f12 11 1 (0xa4ad49d6b5ad2b7ada76b5a95aced6ad2b59dad6a4eb5ace75ad694a52f7ad6b4a5a95ad6b6a5295ad6b5a5ad4b5ab59d6939d6b6ad6b6ad6d5ad693b56d3b52b6b5e93ad6d6a56b3a4ab7a4ed7ace94a5296ada76a56b59d673c52b59e294ad694a4e569d276a5693a5ab4ad295aceb5bd695ade949ceb3bd2b3ad2d79d274b5e949d2559d693b5ad4a4a74a52b49d69594ed49d6b69dad4a527495675a52b394e76a4ed4a4a5294e559da9294a31) [cwire22, cwire24, cwire26, cwire27, cwire28, cwire33, cwire29, cwire34] = false := by
  decide +kernel
noncomputable def b1cuts4 : Runner := (cutAt (cutAt (cutAt (cutAt b1first13f12 11 1 (0x9cad49ceb5a5296a5675ada75ad296ad2b5a52d6a4e95ace93ad675aceb59d6b49d674a52959d295aceb4a5a94adab5956939ceb6a4eb6a4e93a5692ad2b3ad295ada92ad2b59d2929ca96a4eb6ace93a4e76ada94a56959d693c529695a54ad693a4e749d294a56749d274ad294ace95bd295a5a749d273bd294b4e959ce95a569394a549d694a5ad49ca74952b49527494ab39d6b6a52d4a52749ce759d2b39ce94a5294a4a5294e739da9294631) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire36, cwire29, cwire34]) 11 1 (0xa4ab49d6b3a52b6ada96a5a94ad2d4ad2949d6b6a4eb5a4e95ad6b59cef5ad6b2a5695ad675a4e95ad674a56b3ad6b59d6739d6b4a56b4a5695a5652b56d4a52b5ada92ad2d6a5693a4eb5a52d5ad273a5255a5675a52b49d693b52d495a92a52739ca55952759d6939d694a5295aceb5b5694ada94952b3ad2d4a4ed59d693b5693952559d294b5a94a4a74a52749d6959ce94956b6a5a94a4e5395255a52939ce96a52d494a5294e759d2928ca31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire38, cwire29, cwire34]) 11 1 (0xa4ad49d695a52b7ada95b5a95ad2d6b52b5a5ab6a4eb5ace95a56b4aced7ada94a5a95ad2b5a5295ad6b5a5ad3adab59d6939d696a5696a52d5ad293b56d4b56b6b5eb2ad6d6a56b3a4e97a52b7aceb3ace96ada96ad6b59d694c56d69e294ad694a4e76952969d6b39d6b5a5295aceb5bd695ade949d2b2bd2d3b4eb7a5675adeb59ce559d694b56d4a4a74a4eb49d6959cad49d6b6a5ad5a52749d655a52b39ca969ceb5a4a5294e7595a9294a31) [cwire22, cwire23, cwire24, cwire27, cwire28, cwire41, cwire29, cwire34]) 11 1 (0xa4ad49d6b5ad2b7ada76b5a95aced6ad2b59dad6a4eb5ace75ad694a52f7ad6b4a5a95ad6b6a5295ad6b5a5ad4b5ab59d6939d6b6ad6b6ad6d5ad693b56d3b52b6b5e93ad6d6a56b3a4ab7a4ed7ace94a5296ada76a56b59d673c52b59e294ad694a4e569d276a5693a5ab4ad295aceb5bd695ade949ceb3bd2b3ad2d79d274b5e949d2559d693b5ad4a4a74a52b49d69594ed49d6b69dad4a527495675a52b394e76a4ed4a4a5294e559da9294a31) [cwire22, cwire24, cwire26, cwire27, cwire28, cwire33, cwire29, cwire34])
lemma b1cuts4_eq : b1cuts4 = b1first13f12 := by
  simp only [b1cuts4, cutAt_eq b1leaf23, cutAt_eq b1leaf24, cutAt_eq b1leaf25, cutAt_eq b1leaf26]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf27 : b1first13f13 12 1 (0xa4ad59d6b5b52b7b5a96b6295b52d6bd2d5a5ad8ad2d6b5295adeb5ad6f7adeb4a5ab5ad6b7a52b5ad6b6a5ad4bdad6a5ab49d6b6b56b6b56d5b5693bd6d4b5ab7b5eb3bd6f7adad4a4eb7b52d7bd2b5b5297ada96b56d6a5695c5ad6a6294b5ab5ace769da96a5eb4adab6ad6b6b52d6c5ab6b62b5a52b3bdad4b56d7ad695b5ed5a52559d694b5ad4a4a94a52b49da959ced49dab6a5ad6a56749d676ad6d49ce96a52d6a4e5394e759da9294a31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire34] = false := by
  change nextFirst_b1 b1plain13f13 b1first13f12 12 1 (0xa4ad59d6b5b52b7b5a96b6295b52d6bd2d5a5ad8ad2d6b5295adeb5ad6f7adeb4a5ab5ad6b7a52b5ad6b6a5ad4bdad6a5ab49d6b6b56b6b56d5b5693bd6d4b5ab7b5eb3bd6f7adad4a4eb7b52d7bd2b5b5297ada96b56d6a5695c5ad6a6294b5ab5ace769da96a5eb4adab6ad6b6b52d6c5ab6b62b5a52b3bdad4b56d7ad695b5ed5a52559d694b5ad4a4a94a52b49da959ced49dab6a5ad6a56749d676ad6d49ce96a52d6a4e5394e759da9294a31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire34] = false
  rewrite [← b1cuts4_eq]
  decide +kernel
noncomputable def b1cuts5 : Runner := (cutAt b1first13f13 12 1 (0xa4ad59d6b5b52b7b5a96b6295b52d6bd2d5a5ad8ad2d6b5295adeb5ad6f7adeb4a5ab5ad6b7a52b5ad6b6a5ad4bdad6a5ab49d6b6b56b6b56d5b5693bd6d4b5ab7b5eb3bd6f7adad4a4eb7b52d7bd2b5b5297ada96b56d6a5695c5ad6a6294b5ab5ace769da96a5eb4adab6ad6b6b52d6c5ab6b62b5a52b3bdad4b56d7ad695b5ed5a52559d694b5ad4a4a94a52b49da959ced49dab6a5ad6a56749d676ad6d49ce96a52d6a4e5394e759da9294a31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire34])
lemma b1cuts5_eq : b1cuts5 = b1first13f13 := by
  simp only [b1cuts5, cutAt_eq b1leaf27]
noncomputable def b1c2run (H ph : ℕ) : Bool := rootCached b1plain13f13 b1cuts5 [] table1 0 13 1 H ph
lemma b1c2run_eq (H ph : ℕ) : b1c2run H ph = chk [] table1 0 13 1 H ph := by
  unfold b1c2run
  rewrite [b1cuts5_eq]
  exact rootCached_self [] table1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf28 : b1first13f12 11 1 (0x9ceb6ad2d4bda75a5694a5a93b5a94bda94a5296b5a96a5ad4b62b7adeb5adef49d695a5296a4ed7b5297b56b3b5b179de96ad6f6c52d5bd2b5bde91ad294a52b5ad6b1ad6d5ad2949ce96ad295ad2b5a5295a5294a5694b5ad6b5ad6b5a94ad2b39ca7595694956b4ad2b4adaf5bda96b5af6a5ab7a5a94b5ed6b5eb6b56d5a56d5b52739ceb6a5a969ceb59d6968d2739c6948dad6b5296b4e529ce369d696ad2d4a5a96a4e739ceb39d2d284251) [cwire22, cwire23, cwire31, cwire26, cwire35, cwire28, cwire29] = false := by
  decide +kernel
noncomputable def b1cuts6 : Runner := (cutAt b1first13f12 11 1 (0x9ceb6ad2d4bda75a5694a5a93b5a94bda94a5296b5a96a5ad4b62b7adeb5adef49d695a5296a4ed7b5297b56b3b5b179de96ad6f6c52d5bd2b5bde91ad294a52b5ad6b1ad6d5ad2949ce96ad295ad2b5a5295a5294a5694b5ad6b5ad6b5a94ad2b39ca7595694956b4ad2b4adaf5bda96b5af6a5ab7a5a94b5ed6b5eb6b56d5a56d5b52739ceb6a5a969ceb59d6968d2739c6948dad6b5296b4e529ce369d696ad2d4a5a96a4e739ceb39d2d284251) [cwire22, cwire23, cwire31, cwire26, cwire35, cwire28, cwire29])
lemma b1cuts6_eq : b1cuts6 = b1first13f12 := by
  simp only [b1cuts6, cutAt_eq b1leaf28]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf29 : b1first13f13 12 1 (0xa4ed6ad2d4bda95adab5a5eb4b5a94bdab5ad2b7b5a96a5ad4b62b7adeb5adef4a56b6ad697ad2d7b5297b5ab4bdf179de96ad6f6c52d5bd2b5bde91b56b5a56d5ad6b1ad6f6b5695a52b6b56b5b56b6ad696ad6b4ada94b5ad6b5ad6b5a94b56d3a4e959dab49dab5b52b5b5af5bda96b5af6a5ab7a5a94b5ed6b5eb6b56d5a56d5b52749d2b6a5a96a4eb59d69695694a4a9595ad6b5296b5273a4e569d696ad2d4a5a96a4e739ceb39d2d28c651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire35, cwire28, cwire29] = false := by
  change nextFirst_b1 b1plain13f13 b1first13f12 12 1 (0xa4ed6ad2d4bda95adab5a5eb4b5a94bdab5ad2b7b5a96a5ad4b62b7adeb5adef4a56b6ad697ad2d7b5297b5ab4bdf179de96ad6f6c52d5bd2b5bde91b56b5a56d5ad6b1ad6f6b5695a52b6b56b5b56b6ad696ad6b4ada94b5ad6b5ad6b5a94b56d3a4e959dab49dab5b52b5b5af5bda96b5af6a5ab7a5a94b5ed6b5eb6b56d5a56d5b52749d2b6a5a96a4eb59d69695694a4a9595ad6b5296b5273a4e569d696ad2d4a5a96a4e739ceb39d2d28c651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire35, cwire28, cwire29] = false
  rewrite [← b1cuts6_eq]
  decide +kernel
noncomputable def b1cuts7 : Runner := (cutAt b1first13f13 12 1 (0xa4ed6ad2d4bda95adab5a5eb4b5a94bdab5ad2b7b5a96a5ad4b62b7adeb5adef4a56b6ad697ad2d7b5297b5ab4bdf179de96ad6f6c52d5bd2b5bde91b56b5a56d5ad6b1ad6f6b5695a52b6b56b5b56b6ad696ad6b4ada94b5ad6b5ad6b5a94b56d3a4e959dab49dab5b52b5b5af5bda96b5af6a5ab7a5a94b5ed6b5eb6b56d5a56d5b52749d2b6a5a96a4eb59d69695694a4a9595ad6b5296b5273a4e569d696ad2d4a5a96a4e739ceb39d2d28c651) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire35, cwire28, cwire29])
lemma b1cuts7_eq : b1cuts7 = b1first13f13 := by
  simp only [b1cuts7, cutAt_eq b1leaf29]
noncomputable def b1c3run (H ph : ℕ) : Bool := rootCached b1plain13f13 b1cuts7 [] table1 0 13 1 H ph
lemma b1c3run_eq (H ph : ℕ) : b1c3run H ph = chk [] table1 0 13 1 H ph := by
  unfold b1c3run
  rewrite [b1cuts7_eq]
  exact rootCached_self [] table1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf30 : b1first13f12 11 1 (0xa4ab59d6b3b4eb6b5a969e294b52d3bd2b4a56b7ad2d69d275adeb5a56f4adeb3a56b5ad6779ceb5ad6769d6b3b56d6a5a739d6b5b56b4b5694b5272bd6d49dab6adab2b56f7ada74a4ab5b52d4bd295b5276a5695ad6d3a5675adad5a5693ad6b4a4a55956959dab4ad6b5ad696b52d6adab5b56b59ceb3adab3ad2d5ad694b52d4a52559d294b5a74a4a94a52739da959ce7495ab6a5a76a52539d256ad67494e96a52d69ce5394e759ce928ca31) [cwire22, cwire23, cwire24, cwire26, cwire32, cwire28, cwire29, cwire39] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf31 : b1first13f12 11 1 (0xaced5a5ad3ad2b6adad69da94adad3ad294ad6b6a56b59ceb5ad6f7a56f4ad6b3adab6b5a76a52b6b5a75a5ad4b5ad6a5a73a5ad5adad4ada95ad672b56d69d2b5adad2ad6d6b5673a52b5a5ad4ada95a5275a56b5a56b39d6b3ad315a5693a52b39ca75952b59d6d5ad6b4ad2b5ad6b5aded5ad6949d6b3ad2f5ad2d59ded4b5294a52759d296b5a74ace95ad6749d695ace74956b6b5a74a4e53a5255a5273a4ed6a5ad49ca5294eb59ce928ca51) [cwire22, cwire23, cwire24, cwire26, cwire28, cwire38, cwire29, cwire39] = false := by
  decide +kernel
noncomputable def b1cuts8 : Runner := (cutAt (cutAt b1first13f12 11 1 (0xa4ab59d6b3b4eb6b5a969e294b52d3bd2b4a56b7ad2d69d275adeb5a56f4adeb3a56b5ad6779ceb5ad6769d6b3b56d6a5a739d6b5b56b4b5694b5272bd6d49dab6adab2b56f7ada74a4ab5b52d4bd295b5276a5695ad6d3a5675adad5a5693ad6b4a4a55956959dab4ad6b5ad696b52d6adab5b56b59ceb3adab3ad2d5ad694b52d4a52559d294b5a74a4a94a52739da959ce7495ab6a5a76a52539d256ad67494e96a52d69ce5394e759ce928ca31) [cwire22, cwire23, cwire24, cwire26, cwire32, cwire28, cwire29, cwire39]) 11 1 (0xaced5a5ad3ad2b6adad69da94adad3ad294ad6b6a56b59ceb5ad6f7a56f4ad6b3adab6b5a76a52b6b5a75a5ad4b5ad6a5a73a5ad5adad4ada95ad672b56d69d2b5adad2ad6d6b5673a52b5a5ad4ada95a5275a56b5a56b39d6b3ad315a5693a52b39ca75952b59d6d5ad6b4ad2b5ad6b5aded5ad6949d6b3ad2f5ad2d59ded4b5294a52759d296b5a74ace95ad6749d695ace74956b6b5a74a4e53a5255a5273a4ed6a5ad49ca5294eb59ce928ca51) [cwire22, cwire23, cwire24, cwire26, cwire28, cwire38, cwire29, cwire39])
lemma b1cuts8_eq : b1cuts8 = b1first13f12 := by
  simp only [b1cuts8, cutAt_eq b1leaf30, cutAt_eq b1leaf31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf32 : b1first13f13 12 1 (0xaced6a5ad4bd2b6b5ad6a6294b5ad4bd2b4ad6b7adad6a52b5adef7adef5adeb4adad6b5a98a52d6b5a97a5ad4bdaf7ade94a5ad6bdad5bdab5bd692bd6d6a5ab6adad2b56f7bda94a52b6b5ad5bdab7b5296a56b5ad6d4a56b5b5b16b5a94ad6d4a4a75956b59dad5b56b5ad6d6b5ad6b62f6b5ab5a56b3b5af5b5ad6aded5b56d5b52759d296b5a94aceb5ad6949da95ace9495ab6b5a96a5253a5256ad694a4ed6a5ad6a4e5394eb59d2928ca51) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire39] = false := by
  change nextFirst_b1 b1plain13f13 b1first13f12 12 1 (0xaced6a5ad4bd2b6b5ad6a6294b5ad4bd2b4ad6b7adad6a52b5adef7adef5adeb4adad6b5a98a52d6b5a97a5ad4bdaf7ade94a5ad6bdad5bdab5bd692bd6d6a5ab6adad2b56f7bda94a52b6b5ad5bdab7b5296a56b5ad6d4a56b5b5b16b5a94ad6d4a4a75956b59dad5b56b5ad6d6b5ad6b62f6b5ab5a56b3b5af5b5ad6aded5b56d5b52759d296b5a94aceb5ad6949da95ace9495ab6b5a96a5253a5256ad694a4ed6a5ad6a4e5394eb59d2928ca51) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire39] = false
  rewrite [← b1cuts8_eq]
  decide +kernel
noncomputable def b1cuts9 : Runner := (cutAt b1first13f13 12 1 (0xaced6a5ad4bd2b6b5ad6a6294b5ad4bd2b4ad6b7adad6a52b5adef7adef5adeb4adad6b5a98a52d6b5a97a5ad4bdaf7ade94a5ad6bdad5bdab5bd692bd6d6a5ab6adad2b56f7bda94a52b6b5ad5bdab7b5296a56b5ad6d4a56b5b5b16b5a94ad6d4a4a75956b59dad5b56b5ad6d6b5ad6b62f6b5ab5a56b3b5af5b5ad6aded5b56d5b52759d296b5a94aceb5ad6949da95ace9495ab6b5a96a5253a5256ad694a4ed6a5ad6a4e5394eb59d2928ca51) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire39])
lemma b1cuts9_eq : b1cuts9 = b1first13f13 := by
  simp only [b1cuts9, cutAt_eq b1leaf32]
noncomputable def b1c4run (H ph : ℕ) : Bool := rootCached b1plain13f13 b1cuts9 [] table1 0 13 1 H ph
lemma b1c4run_eq (H ph : ℕ) : b1c4run H ph = chk [] table1 0 13 1 H ph := by
  unfold b1c4run
  rewrite [b1cuts9_eq]
  exact rootCached_self [] table1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf33 : b1first13f12 11 1 (0x9cab4a4eb3ad695a5a75a56b4ad294ada959d2b5ad2759d694b5a759d6b5ad6f49d275a5275a4e96ace75ad693adad58d654a52d5b4eb4ace94ada71ad6b3a4ed4ad6719d6d5a5274a4ab6a4eb5a4e749d695ad6749da73ada94b5294a5a94ad2929ce559d2749d273a52b3b56b4b5275ad2b49d6969d294b5694a56b6a4e93a5693a52549d2b4a5a969ca74952759529494a95956d6a5294b4e7394e55952759d294a5294a4a729ce739d2d28c631) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire35, cwire28, cwire33, cwire29] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf34 : b1first13f12 11 1 (0xa4ab4a56b4ad6b6ade76a5ad4aced4ada959d6b5aceb59d676b5a94a52f5bd6f4a5696ad696ace96ad695ad6b3adad59d674a5ad6b56b5ad6b6ada92b5ad3a52f5b5a92a5af6a5675acad6aced5ace94a5a95ad6759dab3ada74b52b59dad4ad2939ce569d2759d293a56d3b5696b4eb5ad695ad6d69ced4b56b3ad2f6a5274b56949da559d2b3b5a96a4a74a52959d6b594e96956d69da94b4e7395255a527595276a4ed4a4a729ce559d2d28ca31) [cwire22, cwire24, cwire26, cwire27, cwire32, cwire28, cwire33, cwire29] = false := by
  decide +kernel
noncomputable def b1cuts10 : Runner := (cutAt (cutAt b1first13f12 11 1 (0x9cab4a4eb3ad695a5a75a56b4ad294ada959d2b5ad2759d694b5a759d6b5ad6f49d275a5275a4e96ace75ad693adad58d654a52d5b4eb4ace94ada71ad6b3a4ed4ad6719d6d5a5274a4ab6a4eb5a4e749d695ad6749da73ada94b5294a5a94ad2929ce559d2749d273a52b3b56b4b5275ad2b49d6969d294b5694a56b6a4e93a5693a52549d2b4a5a969ca74952759529494a95956d6a5294b4e7394e55952759d294a5294a4a729ce739d2d28c631) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire35, cwire28, cwire33, cwire29]) 11 1 (0xa4ab4a56b4ad6b6ade76a5ad4aced4ada959d6b5aceb59d676b5a94a52f5bd6f4a5696ad696ace96ad695ad6b3adad59d674a5ad6b56b5ad6b6ada92b5ad3a52f5b5a92a5af6a5675acad6aced5ace94a5a95ad6759dab3ada74b52b59dad4ad2939ce569d2759d293a56d3b5696b4eb5ad695ad6d69ced4b56b3ad2f6a5274b56949da559d2b3b5a96a4a74a52959d6b594e96956d69da94b4e7395255a527595276a4ed4a4a729ce559d2d28ca31) [cwire22, cwire24, cwire26, cwire27, cwire32, cwire28, cwire33, cwire29])
lemma b1cuts10_eq : b1cuts10 = b1first13f12 := by
  simp only [b1cuts10, cutAt_eq b1leaf33, cutAt_eq b1leaf34]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf35 : b1first13f13 12 1 (0xa4ad4a56b5ad6b7ade96b5ad5ad2d6adab6a5ad6ad2b5ad696b5ab5ad6f7bd6f6a5a96ad6b6ad296ad6b5adad4b5ed59d694a5ad7b56b6ad6d6adab3b5ad4b52f6bdeb3adef6ad6b5aced8ad2d7ad2b5a5ad6b5a96a5eb5ada94c52d6a62d6b56b4a5277a5696a56b4adaf4bd6b6b52b5bdab6aded6ad2d4c56d4b56f8a5695b5e95a5a559d6b4b5ad6a4a74a52b59d6b59ced69d6d6a5ad4b52949d675a52b59d296a52d4b4a729ce759dad294a31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire33, cwire29] = false := by
  change nextFirst_b1 b1plain13f13 b1first13f12 12 1 (0xa4ad4a56b5ad6b7ade96b5ad5ad2d6adab6a5ad6ad2b5ad696b5ab5ad6f7bd6f6a5a96ad6b6ad296ad6b5adad4b5ed59d694a5ad7b56b6ad6d6adab3b5ad4b52f6bdeb3adef6ad6b5aced8ad2d7ad2b5a5ad6b5a96a5eb5ada94c52d6a62d6b56b4a5277a5696a56b4adaf4bd6b6b52b5bdab6aded6ad2d4c56d4b56f8a5695b5e95a5a559d6b4b5ad6a4a74a52b59d6b59ced69d6d6a5ad4b52949d675a52b59d296a52d4b4a729ce759dad294a31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire33, cwire29] = false
  rewrite [← b1cuts10_eq]
  decide +kernel
noncomputable def b1cuts11 : Runner := (cutAt b1first13f13 12 1 (0xa4ad4a56b5ad6b7ade96b5ad5ad2d6adab6a5ad6ad2b5ad696b5ab5ad6f7bd6f6a5a96ad6b6ad296ad6b5adad4b5ed59d694a5ad7b56b6ad6d6adab3b5ad4b52f6bdeb3adef6ad6b5aced8ad2d7ad2b5a5ad6b5a96a5eb5ada94c52d6a62d6b56b4a5277a5696a56b4adaf4bd6b6b52b5bdab6aded6ad2d4c56d4b56f8a5695b5e95a5a559d6b4b5ad6a4a74a52b59d6b59ced69d6d6a5ad4b52949d675a52b59d296a52d4b4a729ce759dad294a31) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire33, cwire29])
lemma b1cuts11_eq : b1cuts11 = b1first13f13 := by
  simp only [b1cuts11, cutAt_eq b1leaf35]
noncomputable def b1c5run (H ph : ℕ) : Bool := rootCached b1plain13f13 b1cuts11 [] table1 0 13 1 H ph
lemma b1c5run_eq (H ph : ℕ) : b1c5run H ph = chk [] table1 0 13 1 H ph := by
  unfold b1c5run
  rewrite [b1cuts11_eq]
  exact rootCached_self [] table1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1leaf36 : b1first13f13 12 1 (0xacef5adab6adab7aded5b5ad5adad6b5ab6b5ab6ad6b5ad6d6adaf6bd6d7bdad6adeb7b56d6b56b7b5ad6b5ef4b62f6a5ab5aded8b5ab7ad6f7b5ad3b5ad6b56f6bdef2adef6b56b5ad6b8adab7ad6f5ad6d6b5ad6adeb5adad5c5718ae2d6b56d4a52b79d6d69d6f5ad6f5b56d6b56b5bded7aded6adad3c5715c56d8adeb7adeb7ad6759d6b6b56d6ace95ad2d69d6b5acad69d6d6b5ad5b5294ad655a52b5aced69d6b5b4a729ceb595ad294a51) [cwire22, cwire23, cwire24, cwire27, cwire28, cwire41, cwire29] = false := by
  decide +kernel
noncomputable def b1cuts12 : Runner := (cutAt b1first13f13 12 1 (0xacef5adab6adab7aded5b5ad5adad6b5ab6b5ab6ad6b5ad6d6adaf6bd6d7bdad6adeb7b56d6b56b7b5ad6b5ef4b62f6a5ab5aded8b5ab7ad6f7b5ad3b5ad6b56f6bdef2adef6b56b5ad6b8adab7ad6f5ad6d6b5ad6adeb5adad5c5718ae2d6b56d4a52b79d6d69d6f5ad6f5b56d6b56b5bded7aded6adad3c5715c56d8adeb7adeb7ad6759d6b6b56d6ace95ad2d69d6b5acad69d6d6b5ad5b5294ad655a52b5aced69d6b5b4a729ceb595ad294a51) [cwire22, cwire23, cwire24, cwire27, cwire28, cwire41, cwire29])
lemma b1cuts12_eq : b1cuts12 = b1first13f13 := by
  simp only [b1cuts12, cutAt_eq b1leaf36]
noncomputable def b1c6run (H ph : ℕ) : Bool := rootCached b1plain13f13 b1cuts12 [] table1 0 13 1 H ph
lemma b1c6run_eq (H ph : ℕ) : b1c6run H ph = chk [] table1 0 13 1 H ph := by
  unfold b1c6run
  rewrite [b1cuts12_eq]
  exact rootCached_self [] table1 0 13 1 H ph
end BinarySearch
namespace BinarySearch
def rootGuard_b2 : ℕ := pL (table2.map fun _ => 16)
noncomputable def nextFirst_b2 (p q : Runner) (k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv p (lz 0) (mz 0) rootGuard_b2 k t z v y) true
        (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rootGuard_b2 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
    true (Nat.ble v.length 1)
noncomputable def b2first13f12 : Runner := look1 (lz 0) (mz 0) rootGuard_b2 13 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2leaf0 : b2first13f12 11 2 (0x9cad49ceb5a4a759d294a5254a5675a4a94aceb59d254a4a93a5696b52949d2729d674a529495295aceb495a94ad2b58d6929d2b6aceb6a4e93a4e51a4e94a4a74a56b19ce94a4e7294a759d2959d2b394a55a56b39ce5495293bceb79d652a52b19ca74952b39d295a4e739ce93a5254b52b69527395272b52b4b52959d2b69d2749ca53952759d6b29ca74952b28ce539c69295295aceb394e53a4a548ce929cab39d673946318ca92956518c230) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire37, cwire30] = false := by
  decide +kernel
noncomputable def b2first13f13 : Runner := look1 (lz 0) (mz 0) rootGuard_b2 13 13
noncomputable def b2plain13f13 : Runner := look (lz 0) (mz 0) rootGuard_b2 13
noncomputable def b2cuts0 : Runner := (cutAt b2first13f12 11 2 (0x9cad49ceb5a4a759d294a5254a5675a4a94aceb59d254a4a93a5696b52949d2729d674a529495295aceb495a94ad2b58d6929d2b6aceb6a4e93a4e51a4e94a4a74a56b19ce94a4e7294a759d2959d2b394a55a56b39ce5495293bceb79d652a52b19ca74952b39d295a4e739ce93a5254b52b69527395272b52b4b52959d2b69d2749ca53952759d6b29ca74952b28ce539c69295295aceb394e53a4a548ce929cab39d673946318ca92956518c230) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire37, cwire30])
lemma b2cuts0_eq : b2cuts0 = b2first13f12 := by
  simp only [b2cuts0, cutAt_eq b2leaf0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2leaf1 : b2first13f13 12 2 (0xa4ad49d6b5a4e96a56b5ad674a56b5a4e94ad6b59d294a4e94a56d6b52d6a5293a5a95ad6b59d295ad6b49dad4ad6b59d6939d6b6ad6b6a56d4a5272ad2b5ace95adad2a52b5ad2939ce96a56b6a56d49ce75a56b59d2949d293bcef79de73a52b39ca75952b59d2d5a5693a4e94a5294b5ab6a5a949d292b52d4b52b69dab6ada769ce5495275ad6b3a4a74a52b395274a4ab395295ad6b39ce53a52549ce939cab59d6b39c6318ca94956718c630) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire30] = false := by
  change nextFirst_b2 b2plain13f13 b2first13f12 12 2 (0xa4ad49d6b5a4e96a56b5ad674a56b5a4e94ad6b59d294a4e94a56d6b52d6a5293a5a95ad6b59d295ad6b49dad4ad6b59d6939d6b6ad6b6a56d4a5272ad2b5ace95adad2a52b5ad2939ce96a56b6a56d49ce75a56b59d2949d293bcef79de73a52b39ca75952b59d2d5a5693a4e94a5294b5ab6a5a949d292b52d4b52b69dab6ada769ce5495275ad6b3a4a74a52b395274a4ab395295ad6b39ce53a52549ce939cab59d6b39c6318ca94956718c630) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire30] = false
  rewrite [← b2cuts0_eq]
  decide +kernel
noncomputable def b2cuts1 : Runner := (cutAt b2first13f13 12 2 (0xa4ad49d6b5a4e96a56b5ad674a56b5a4e94ad6b59d294a4e94a56d6b52d6a5293a5a95ad6b59d295ad6b49dad4ad6b59d6939d6b6ad6b6a56d4a5272ad2b5ace95adad2a52b5ad2939ce96a56b6a56d49ce75a56b59d2949d293bcef79de73a52b39ca75952b59d2d5a5693a4e94a5294b5ab6a5a949d292b52d4b52b69dab6ada769ce5495275ad6b3a4a74a52b395274a4ab395295ad6b39ce53a52549ce939cab59d6b39c6318ca94956718c630) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire30])
lemma b2cuts1_eq : b2cuts1 = b2first13f13 := by
  simp only [b2cuts1, cutAt_eq b2leaf1]
noncomputable def b2c0run (H ph : ℕ) : Bool := rootCached b2plain13f13 b2cuts1 [] table2 0 13 2 H ph
lemma b2c0run_eq (H ph : ℕ) : b2c0run H ph = chk [] table2 0 13 2 H ph := by
  unfold b2c0run
  rewrite [b2cuts1_eq]
  exact rootCached_self [] table2 0 13 2 H ph
end BinarySearch
namespace BinarySearch
def rootGuard_b3 : ℕ := pL (table3.map fun _ => 16)
noncomputable def b3plain13f13 : Runner := look (lz 0) (mz 0) rootGuard_b3 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3leaf0 : b3plain13f13 11 2 (0x9c6b39d294a52759d694a56939d294a5274a52959ce739ce94a56b5ad2b5ad2b4a5a769d6b6ad2769d6b5ad2d4b5eb49527395ad7b4e74a56d6adab2a5675ad2d4b52d2adab4a4e73952b7ace74a56d5a56b4aceb5a5a739ceb4acef7a5eb5a4e92946969d6738d2d5ad6d4b4e94a4e73ad6959d6949ce71ad2f5bd6d7a52749d276a56338ce74a5294a4a52a52b594e92a4ab594eb3ad6b4aca71a525394a73a4e738d6b4ac21094294956b08c630) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire42, cwire28, cwire29] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3leaf1 : b3plain13f13 11 2 (0x9c6b39d294a52969da75adab49ceb5ad6759d6b69ce739ce75ada94a52d6b56d59d675a5295a4e75a5294a56b3adab4952739d6b6ad295a52b5a5692a56b3ad2d4b5a92adab4a4e73a4ab7aceb6ace94a56b4ad675a5a739d674bd2b59deb5a4e9294e569d6759d693a56d4b4e94a4e73ad6959d6949ceb3bd6b3ad2d7a5274ada949d63495293ad6b59c6539ce9494e9494ab594eb59d6b4aca739525394a7394e759ceb4ac25094a54956b18c610) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire43, cwire28, cwire29] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3leaf2 : b3plain13f13 11 2 (0x9c6b495294ace96ad275ade94aceb5b52b39d6b79ceb5ad2739d694a52d6adab49d694a52969ce94a52959d6b3b56b59d69395295ad295ad2b4ad272b4eb3ad6b6a5a92b56b6a56b494a75a4eb6b4e94ad2969d675ad6b5a4e73bd6b59de94a5694a46548d2759da93a56b5ace94a4eb5bd695adeb5a4e71ad2b3ad2959d274adab49d23495253ad6b49c6739ce939565494ab4956759d6b5a523395255a52b4946759ceb5a4a1284a54956918c610) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire44, cwire29] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3leaf3 : b3plain13f13 11 2 (0x9cad594eb5b5275a5294a5a74ad675b52b3aceb79d675ad2739d696b5a94a5ab49d694a52969d2b4aceb6a5a94bdab695ab495295aceb6b4e94b5691ace94a5295a56b1ad2b5ad29394a75a5295ad2b5a4e769d6b3ad675a4e73bd6b7ad674a56d2a46548d2b39da95b4e95ace94a5675bd6d79d695a4e71ad2b3ad2959d2b69d2b4ace53952559d6b49ca94952b48d2539c69395675aceb5a5233a4a55952b4946b39d675a4a1284a92956918c230) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire45] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3leaf4 : b3plain13f13 11 2 (0x9cad594eb5b5275a5294a5a74ad675b52b3aceb79d675ad2739d696b5a94a5ab49d694a52969d2b4aceb6a5a94bdab695ab495295aceb6b4e94b5691ace94a5295a56b1ad2b5ad29394a75a5295ad2b5a4e769d6b3ad675a4e73bd6b7ad674a56d2a46548d2b39da95b4e95ace94a5675bd6d79d695a4e71ad2b3ad2959d2b69d2b4ace53952559d6b49ca94952b48d2539c69395675aceb5a5233a4a55952b4946b39d675a4a1284a92956918c230) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire46, cwire29] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3leaf5 : b3plain13f13 11 2 (0xa4ab5956b3b5295ad2b59de93ad6b3b5293a52969d6b59d2739d6d6a5ad4adab3a56b4ad677a4eb4ad676a56b3b56b6a5a7495295ad6b4b5695b5671b4eb59d6b5a56b1ad2b6b567494a75a56b4b5696ad2759d294a52b3a4e73ad6f5ad693a52b39c6548d294956b4ad294a4e94a56b5aded5ad6b59ce71ad2b3ad2959dab4ad2b4ad25494e55ad674a4a94a527495654a4a748d675ad675a4e329ce35a5274946b59d6b59ca1284a9494e9184630) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire47, cwire29] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3leaf6 : b3plain13f13 11 2 (0xa4ad39d6b5ace969d6b5ada749d6b5ace74ad6b69ce739ce94a56d6b56d6a5693a5a75ad6b69d275ad6b59dad4b56b4952739d6b6ad6b6ad6d4ad272a52b5ad294adad2ad2b4a4e739ce96a56b6ad6d5a4e74a56b5a52739d293bd2f7a5e73a4e9294a75952b59d6d5ad694a4e94a4e73ad6959d6949d292b52d4b52b69dab6ada96a4e5495275ad6b3a4a54a52b394e74a4ab394e95ad6b49ca53a525394a739cab59d6b49c2308ca94956718c630) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire48] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3leaf7 : b3plain13f13 11 2 (0xa4ad39d6b5ace969d6b5ada749d6b5ace74ad6b69ce739ce94a56d6b56d6a5693a5a75ad6b69d275ad6b59dad4b56b4952739d6b6ad6b6ad6d4ad272a52b5ad294adad2ad2b4a4e739ce96a56b6ad6d5a4e74a56b5a52739d293bd2f7a5e73a4e9294a75952b59d6d5ad694a4e94a4e73ad6959d6949d292b52d4b52b69dab6ada96a4e5495275ad6b3a4a54a52b394e74a4ab394e95ad6b49ca53a525394a739cab59d6b49c2308ca94956718c630) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire49, cwire28, cwire29] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3leaf8 : b3plain13f13 11 2 (0xa4ad4956b5a5296a52b5ad694a56b5a5293ad6b59d294a4e739d6d6b52d6ad2b4a5a94ad6b5a5294ad6b4a5ad4adab59d69395295ad6b6a56d5a5692aceb5aceb5a5ad2a56b5ad29394a75a56b6a56d49d2959d6b59d6949ce73bcef79de94a52b39c6548d2b59d2d5a56b3ace94a5294b5ab6a5a949ce71ad2b3ad2959dab6ada769d25495255ad6b4a4a74a52b495254a4ab495275ad6b3a4e33a52549ce93946b59d6b3a461184a94956918c630) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire50] = false := by
  decide +kernel
noncomputable def b3cuts0 : Runner := (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt b3plain13f13 11 2 (0x9c6b39d294a52759d694a56939d294a5274a52959ce739ce94a56b5ad2b5ad2b4a5a769d6b6ad2769d6b5ad2d4b5eb49527395ad7b4e74a56d6adab2a5675ad2d4b52d2adab4a4e73952b7ace74a56d5a56b4aceb5a5a739ceb4acef7a5eb5a4e92946969d6738d2d5ad6d4b4e94a4e73ad6959d6949ce71ad2f5bd6d7a52749d276a56338ce74a5294a4a52a52b594e92a4ab594eb3ad6b4aca71a525394a73a4e738d6b4ac21094294956b08c630) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire42, cwire28, cwire29]) 11 2 (0x9c6b39d294a52969da75adab49ceb5ad6759d6b69ce739ce75ada94a52d6b56d59d675a5295a4e75a5294a56b3adab4952739d6b6ad295a52b5a5692a56b3ad2d4b5a92adab4a4e73a4ab7aceb6ace94a56b4ad675a5a739d674bd2b59deb5a4e9294e569d6759d693a56d4b4e94a4e73ad6959d6949ceb3bd6b3ad2d7a5274ada949d63495293ad6b59c6539ce9494e9494ab594eb59d6b4aca739525394a7394e759ceb4ac25094a54956b18c610) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire43, cwire28, cwire29]) 11 2 (0x9c6b495294ace96ad275ade94aceb5b52b39d6b79ceb5ad2739d694a52d6adab49d694a52969ce94a52959d6b3b56b59d69395295ad295ad2b4ad272b4eb3ad6b6a5a92b56b6a56b494a75a4eb6b4e94ad2969d675ad6b5a4e73bd6b59de94a5694a46548d2759da93a56b5ace94a4eb5bd695adeb5a4e71ad2b3ad2959d274adab49d23495253ad6b49c6739ce939565494ab4956759d6b5a523395255a52b4946759ceb5a4a1284a54956918c610) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire44, cwire29]) 11 2 (0x9cad594eb5b5275a5294a5a74ad675b52b3aceb79d675ad2739d696b5a94a5ab49d694a52969d2b4aceb6a5a94bdab695ab495295aceb6b4e94b5691ace94a5295a56b1ad2b5ad29394a75a5295ad2b5a4e769d6b3ad675a4e73bd6b7ad674a56d2a46548d2b39da95b4e95ace94a5675bd6d79d695a4e71ad2b3ad2959d2b69d2b4ace53952559d6b49ca94952b48d2539c69395675aceb5a5233a4a55952b4946b39d675a4a1284a92956918c230) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire45]) 11 2 (0x9cad594eb5b5275a5294a5a74ad675b52b3aceb79d675ad2739d696b5a94a5ab49d694a52969d2b4aceb6a5a94bdab695ab495295aceb6b4e94b5691ace94a5295a56b1ad2b5ad29394a75a5295ad2b5a4e769d6b3ad675a4e73bd6b7ad674a56d2a46548d2b39da95b4e95ace94a5675bd6d79d695a4e71ad2b3ad2959d2b69d2b4ace53952559d6b49ca94952b48d2539c69395675aceb5a5233a4a55952b4946b39d675a4a1284a92956918c230) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire46, cwire29]) 11 2 (0xa4ab5956b3b5295ad2b59de93ad6b3b5293a52969d6b59d2739d6d6a5ad4adab3a56b4ad677a4eb4ad676a56b3b56b6a5a7495295ad6b4b5695b5671b4eb59d6b5a56b1ad2b6b567494a75a56b4b5696ad2759d294a52b3a4e73ad6f5ad693a52b39c6548d294956b4ad294a4e94a56b5aded5ad6b59ce71ad2b3ad2959dab4ad2b4ad25494e55ad674a4a94a527495654a4a748d675ad675a4e329ce35a5274946b59d6b59ca1284a9494e9184630) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire47, cwire29]) 11 2 (0xa4ad39d6b5ace969d6b5ada749d6b5ace74ad6b69ce739ce94a56d6b56d6a5693a5a75ad6b69d275ad6b59dad4b56b4952739d6b6ad6b6ad6d4ad272a52b5ad294adad2ad2b4a4e739ce96a56b6ad6d5a4e74a56b5a52739d293bd2f7a5e73a4e9294a75952b59d6d5ad694a4e94a4e73ad6959d6949d292b52d4b52b69dab6ada96a4e5495275ad6b3a4a54a52b394e74a4ab394e95ad6b49ca53a525394a739cab59d6b49c2308ca94956718c630) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire48]) 11 2 (0xa4ad39d6b5ace969d6b5ada749d6b5ace74ad6b69ce739ce94a56d6b56d6a5693a5a75ad6b69d275ad6b59dad4b56b4952739d6b6ad6b6ad6d4ad272a52b5ad294adad2ad2b4a4e739ce96a56b6ad6d5a4e74a56b5a52739d293bd2f7a5e73a4e9294a75952b59d6d5ad694a4e94a4e73ad6959d6949d292b52d4b52b69dab6ada96a4e5495275ad6b3a4a54a52b394e74a4ab394e95ad6b49ca53a525394a739cab59d6b49c2308ca94956718c630) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire49, cwire28, cwire29]) 11 2 (0xa4ad4956b5a5296a52b5ad694a56b5a5293ad6b59d294a4e739d6d6b52d6ad2b4a5a94ad6b5a5294ad6b4a5ad4adab59d69395295ad6b6a56d5a5692aceb5aceb5a5ad2a56b5ad29394a75a56b6a56d49d2959d6b59d6949ce73bcef79de94a52b39c6548d2b59d2d5a56b3ace94a5294b5ab6a5a949ce71ad2b3ad2959dab6ada769d25495255ad6b4a4a74a52b495254a4ab495275ad6b3a4e33a52549ce93946b59d6b3a461184a94956918c630) [cwire22, cwire23, cwire24, cwire26, cwire27, cwire28, cwire29, cwire50])
lemma b3cuts0_eq : b3cuts0 = b3plain13f13 := by
  simp only [b3cuts0, cutAt_eq b3leaf0, cutAt_eq b3leaf1, cutAt_eq b3leaf2, cutAt_eq b3leaf3, cutAt_eq b3leaf4, cutAt_eq b3leaf5, cutAt_eq b3leaf6, cutAt_eq b3leaf7, cutAt_eq b3leaf8]
noncomputable def b3first13f13 : Runner := look1 (lz 0) (mz 0) rootGuard_b3 13 13
noncomputable def b3c5run (H ph : ℕ) : Bool := rootCached b3cuts0 b3first13f13 [] table3 0 13 3 H ph
lemma b3c5run_eq (H ph : ℕ) : b3c5run H ph = chk [] table3 0 13 3 H ph := by
  unfold b3c5run
  rewrite [b3cuts0_eq]
  exact rootCached_self [] table3 0 13 3 H ph
end BinarySearch
def fF0 : List (ℕ × ℕ × ℕ) := [(1,0x1ffffffffffffffffff,1), (2,0x1ffffffffffffffffff,1), (3,0x1ffffffffffffffffff,1), (0,0x1ffffffffffffffffff,1), (4,0x1ffffffffffffffffff,1), (5,0x1ffffffffffffffffff,1), (6,0x1ffffffffffffffffff,1), (7,0x1ffffffffffffffffff,1), (8,0x1ffffffffffffffffff,1), (9,0x1ffffffffffffffffff,1), (10,0x1ffffffffffffffffff,1), (11,0x1ffffffffffffffffff,1), (12,0x1ffffffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fF0Ok : fF0.all (okS cut3 0 12) = true := by decide +kernel
def fFAll := fF0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma irootF : Imp [] 0 13 := imp_run fFAll bounds3 (by decide +kernel) (fF0Ok)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck0p0 : BinarySearch.chk [] table0 0 13 0 0x1ffffffffffffffffff 1 = false := by decide +kernel
def gm0 : List (ℕ × ℕ) := [(0x1ffffffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm0covers : mFull gm0 = true := by decide +kernel
lemma checked0 : ∀ p ∈ gm0, BinarySearch.chk [] table0 0 13 0 p.1 p.2 = false := by
  intro p hp
  simp only [gm0, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst hp; exact gcheck0p0
lemma invalid0 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 0 S) : False :=
  BinarySearch.rejectMinimum (Q := table0) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades0 sw hl irootF gm0 gm0covers checked0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p0 : BinarySearch.chk [] table1 0 13 1 0xd6b7e7def7edbfe799 0 = false := (BinarySearch.b1c0run_eq 0xd6b7e7def7edbfe799 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p1 : BinarySearch.chk [] table1 0 13 1 0x1000 0 = false := (BinarySearch.b1c1run_eq 0x1000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p2 : BinarySearch.chk [] table1 0 13 1 0x20 0 = false := (BinarySearch.b1c2run_eq 0x20 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p3 : BinarySearch.chk [] table1 0 13 1 0x40 0 = false := (BinarySearch.b1c3run_eq 0x40 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p4 : BinarySearch.chk [] table1 0 13 1 0x400000 0 = false := (BinarySearch.b1c4run_eq 0x400000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p5 : BinarySearch.chk [] table1 0 13 1 0x80000000000000000 0 = false := (BinarySearch.b1c5run_eq 0x80000000000000000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p6 : BinarySearch.chk [] table1 0 13 1 0x10000000000 0 = false := (BinarySearch.b1c6run_eq 0x10000000000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p7 : BinarySearch.chk [] table1 0 13 1 0x800 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p8 : BinarySearch.chk [] table1 0 13 1 0x2 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p9 : BinarySearch.chk [] table1 0 13 1 0x1000000000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p10 : BinarySearch.chk [] table1 0 13 1 0x8000000000004 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p11 : BinarySearch.chk [] table1 0 13 1 0x204800000010000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p12 : BinarySearch.chk [] table1 0 13 1 0x10010200802000000 1 = false := by decide +kernel
def gm1 : List (ℕ × ℕ) := [(0xd6b7e7def7edbfe799,0), (0x1000,0), (0x20,0), (0x40,0), (0x400000,0), (0x80000000000000000,0), (0x10000000000,0), (0x800,0), (0x2,0), (0x1000000000000000000,0), (0x8000000000004,0), (0x204800000010000000,0), (0x10010200802000000,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm1covers : mFull gm1 = true := by decide +kernel
lemma checked1 : ∀ p ∈ gm1, BinarySearch.chk [] table1 0 13 1 p.1 p.2 = false := by
  intro p hp
  simp only [gm1, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact gcheck1p0
  · subst h; exact gcheck1p1
  · subst h; exact gcheck1p2
  · subst h; exact gcheck1p3
  · subst h; exact gcheck1p4
  · subst h; exact gcheck1p5
  · subst h; exact gcheck1p6
  · subst h; exact gcheck1p7
  · subst h; exact gcheck1p8
  · subst h; exact gcheck1p9
  · subst h; exact gcheck1p10
  · subst h; exact gcheck1p11
  · subst h; exact gcheck1p12
lemma invalid1 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 1 S) : False :=
  BinarySearch.rejectMinimum (Q := table1) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades1 sw hl irootF gm1 gm1covers checked1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p0 : BinarySearch.chk [] table2 0 13 2 0xd6b7e7def7edbfe799 0 = false := (BinarySearch.b2c0run_eq 0xd6b7e7def7edbfe799 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p1 : BinarySearch.chk [] table2 0 13 2 0x818200812001004 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p2 : BinarySearch.chk [] table2 0 13 2 0x22 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p3 : BinarySearch.chk [] table2 0 13 2 0x400800 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p4 : BinarySearch.chk [] table2 0 13 2 0x1080000000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p5 : BinarySearch.chk [] table2 0 13 2 0x214000010000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p6 : BinarySearch.chk [] table2 0 13 2 0x40 1 = false := by decide +kernel
def gm2 : List (ℕ × ℕ) := [(0xd6b7e7def7edbfe799,0), (0x818200812001004,0), (0x22,0), (0x400800,0), (0x1080000000000000000,0), (0x214000010000000000,0), (0x40,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm2covers : mFull gm2 = true := by decide +kernel
lemma checked2 : ∀ p ∈ gm2, BinarySearch.chk [] table2 0 13 2 p.1 p.2 = false := by
  intro p hp
  simp only [gm2, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h
  · subst h; exact gcheck2p0
  · subst h; exact gcheck2p1
  · subst h; exact gcheck2p2
  · subst h; exact gcheck2p3
  · subst h; exact gcheck2p4
  · subst h; exact gcheck2p5
  · subst h; exact gcheck2p6
lemma invalid2 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 2 S) : False :=
  BinarySearch.rejectMinimum (Q := table2) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades2 sw hl irootF gm2 gm2covers checked2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p0 : BinarySearch.chk [] table3 0 13 3 0xf6f7fffeffffbfe7d9 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p1 : BinarySearch.chk [] table3 0 13 3 0x90000000000000002 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p2 : BinarySearch.chk [] table3 0 13 3 0x1020 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p3 : BinarySearch.chk [] table3 0 13 3 0x1000000010000400800 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p4 : BinarySearch.chk [] table3 0 13 3 0x800000000000004 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p5 : BinarySearch.chk [] table3 0 13 3 0x0 1 = false := (BinarySearch.b3c5run_eq 0x0 1).symm.trans (by decide +kernel)
def gm3 : List (ℕ × ℕ) := [(0xf6f7fffeffffbfe7d9,0), (0x90000000000000002,0), (0x1020,0), (0x1000000010000400800,0), (0x800000000000004,0), (0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm3covers : mFull gm3 = true := by decide +kernel
lemma checked3 : ∀ p ∈ gm3, BinarySearch.chk [] table3 0 13 3 p.1 p.2 = false := by
  intro p hp
  simp only [gm3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h
  · subst h; exact gcheck3p0
  · subst h; exact gcheck3p1
  · subst h; exact gcheck3p2
  · subst h; exact gcheck3p3
  · subst h; exact gcheck3p4
  · subst h; exact gcheck3p5
lemma invalid3 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 3 S) : False :=
  BinarySearch.rejectMinimum (Q := table3) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades3 sw hl irootF gm3 gm3covers checked3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p0 : BinarySearch.chk [] table4 0 13 4 0x1ffffffffffffffffff 1 = false := by decide +kernel
def gm4 : List (ℕ × ℕ) := [(0x1ffffffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm4covers : mFull gm4 = true := by decide +kernel
lemma checked4 : ∀ p ∈ gm4, BinarySearch.chk [] table4 0 13 4 p.1 p.2 = false := by
  intro p hp
  simp only [gm4, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst hp; exact gcheck4p0
lemma invalid4 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 4 S) : False :=
  BinarySearch.rejectMinimum (Q := table4) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades4 sw hl irootF gm4 gm4covers checked4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck5p0 : BinarySearch.chk [] table5 0 13 5 0x1ffffffffffffffffff 1 = false := by decide +kernel
def gm5 : List (ℕ × ℕ) := [(0x1ffffffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm5covers : mFull gm5 = true := by decide +kernel
lemma checked5 : ∀ p ∈ gm5, BinarySearch.chk [] table5 0 13 5 p.1 p.2 = false := by
  intro p hp
  simp only [gm5, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst hp; exact gcheck5p0
lemma invalid5 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 5 S) : False :=
  BinarySearch.rejectMinimum (Q := table5) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades5 sw hl irootF gm5 gm5covers checked5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck6p0 : BinarySearch.chk [] table6 0 13 6 0x1ffffffffffffffffff 1 = false := by decide +kernel
def gm6 : List (ℕ × ℕ) := [(0x1ffffffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm6covers : mFull gm6 = true := by decide +kernel
lemma checked6 : ∀ p ∈ gm6, BinarySearch.chk [] table6 0 13 6 p.1 p.2 = false := by
  intro p hp
  simp only [gm6, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst hp; exact gcheck6p0
lemma invalid6 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 6 S) : False :=
  BinarySearch.rejectMinimum (Q := table6) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades6 sw hl irootF gm6 gm6covers checked6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck7p0 : BinarySearch.chk [] table7 0 13 7 0x1ffffffffffffffffff 1 = false := by decide +kernel
def gm7 : List (ℕ × ℕ) := [(0x1ffffffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm7covers : mFull gm7 = true := by decide +kernel
lemma checked7 : ∀ p ∈ gm7, BinarySearch.chk [] table7 0 13 7 p.1 p.2 = false := by
  intro p hp
  simp only [gm7, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst hp; exact gcheck7p0
lemma invalid7 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 7 S) : False :=
  BinarySearch.rejectMinimum (Q := table7) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades7 sw hl irootF gm7 gm7covers checked7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck8p0 : BinarySearch.chk [] table8 0 13 8 0x1ffffffffffffffffff 1 = false := by decide +kernel
def gm8 : List (ℕ × ℕ) := [(0x1ffffffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm8covers : mFull gm8 = true := by decide +kernel
lemma checked8 : ∀ p ∈ gm8, BinarySearch.chk [] table8 0 13 8 p.1 p.2 = false := by
  intro p hp
  simp only [gm8, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst hp; exact gcheck8p0
lemma invalid8 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 8 S) : False :=
  BinarySearch.rejectMinimum (Q := table8) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades8 sw hl irootF gm8 gm8covers checked8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck9p0 : BinarySearch.chk [] table9 0 13 9 0x1ffffffffffffffffff 1 = false := by decide +kernel
def gm9 : List (ℕ × ℕ) := [(0x1ffffffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm9covers : mFull gm9 = true := by decide +kernel
lemma checked9 : ∀ p ∈ gm9, BinarySearch.chk [] table9 0 13 9 p.1 p.2 = false := by
  intro p hp
  simp only [gm9, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst hp; exact gcheck9p0
lemma invalid9 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 9 S) : False :=
  BinarySearch.rejectMinimum (Q := table9) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades9 sw hl irootF gm9 gm9covers checked9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck10p0 : BinarySearch.chk [] table10 0 13 10 0x1ffffffffffffffffff 1 = false := by decide +kernel
def gm10 : List (ℕ × ℕ) := [(0x1ffffffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm10covers : mFull gm10 = true := by decide +kernel
lemma checked10 : ∀ p ∈ gm10, BinarySearch.chk [] table10 0 13 10 p.1 p.2 = false := by
  intro p hp
  simp only [gm10, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst hp; exact gcheck10p0
lemma invalid10 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 10 S) : False :=
  BinarySearch.rejectMinimum (Q := table10) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades10 sw hl irootF gm10 gm10covers checked10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck11p0 : BinarySearch.chk [] table11 0 13 11 0x1ffffffffffffffffff 1 = false := by decide +kernel
def gm11 : List (ℕ × ℕ) := [(0x1ffffffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm11covers : mFull gm11 = true := by decide +kernel
lemma checked11 : ∀ p ∈ gm11, BinarySearch.chk [] table11 0 13 11 p.1 p.2 = false := by
  intro p hp
  simp only [gm11, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst hp; exact gcheck11p0
lemma invalid11 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 11 S) : False :=
  BinarySearch.rejectMinimum (Q := table11) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades11 sw hl irootF gm11 gm11covers checked11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck12p0 : BinarySearch.chk [] table12 0 13 12 0x1ffffffffffffffffff 1 = false := by decide +kernel
def gm12 : List (ℕ × ℕ) := [(0x1ffffffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm12covers : mFull gm12 = true := by decide +kernel
lemma checked12 : ∀ p ∈ gm12, BinarySearch.chk [] table12 0 13 12 p.1 p.2 = false := by
  intro p hp
  simp only [gm12, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst hp; exact gcheck12p0
lemma invalid12 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 12 S) : False :=
  BinarySearch.rejectMinimum (Q := table12) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades12 sw hl irootF gm12 gm12covers checked12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck13p0 : BinarySearch.chk [] table13 0 13 13 0x1ffffffffffffffffff 1 = false := by decide +kernel
def gm13 : List (ℕ × ℕ) := [(0x1ffffffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm13covers : mFull gm13 = true := by decide +kernel
lemma checked13 : ∀ p ∈ gm13, BinarySearch.chk [] table13 0 13 13 p.1 p.2 = false := by
  intro p hp
  simp only [gm13, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst hp; exact gcheck13p0
lemma invalid13 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 13 S) : False :=
  BinarySearch.rejectMinimum (Q := table13) (Z := 0) (L := 14) (by decide +kernel) (by decide) (by decide)
    theGrades13 sw hl irootF gm13 gm13covers checked13
lemma iroot_all {t : ℕ} {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0))
    (hl : Live Z0 (mz 0) (tz 0) 13 t S) : False := by
  have hm : Min Z0 (mz 0) (tz 0) 13 t S := ⟨hl, (NoShort.of_sol fun q hq => irootF q hq).mono (by rintro x (hx | hx); exact hS hx; exact Or.inr hx)⟩
  have top : t ≤ 13 := hm.size.2
  have hbd : ∀ x ∈ S, x &&& mz 0 = x := by
    intro x hx
    rcases hS hx with ⟨w,_,rfl⟩ | hc
    · rw [Nat.and_assoc,Nat.and_self]
    · rcases hc with eq | eq
      · change x = 0 at eq
        rw [eq, Nat.zero_and]
      · change x = mz 0 at eq
        rw [eq, Nat.and_self]
  have hT : tz 0 &&& mz 0 = tz 0 := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  obtain ⟨ha,hb⟩ := hm.proper hT (by decide +kernel) (by decide +kernel) hbd
  have sw : (S : Set ℕ) ⊆ WZ [] 0 := by
    intro x hx
    rcases hS hx with h | hc
    · exact h
    · rcases hc with eq | eq
      · change x = 0 at eq
        exact (ha (eq ▸ hx)).elim
      · change x = mz 0 at eq
        exact (hb (eq ▸ hx)).elim
  interval_cases t
  · exact invalid0 sw hl
  · exact invalid1 sw hl
  · exact invalid2 sw hl
  · exact invalid3 sw hl
  · exact invalid4 sw hl
  · exact invalid5 sw hl
  · exact invalid6 sw hl
  · exact invalid7 sw hl
  · exact invalid8 sw hl
  · exact invalid9 sw hl
  · exact invalid10 sw hl
  · exact invalid11 sw hl
  · exact invalid12 sw hl
  · exact invalid13 sw hl
lemma iroot : Imp [] 0 14 := by
  intro q hq hsol
  by_cases hq1 : q < 13
  · exact irootF q hq1 hsol
  · have hqeq : q = 13 := by omega
    subst hqeq
    obtain ⟨k, hk, t, S, hS, hl⟩ := hsol.live
    by_cases hk1 : k < 13
    · exact irootF k hk1 (hl.sol.mono le_rfl hS)
    · have hkeq : k = 13 := by omega
      subst hkeq
      exact iroot_all hS hl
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
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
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
end circuit
def f (x : Fin 7 → Bool) : Bool := !(((((((((x 0 && x 1) && x 3) || (((x 0 && x 1) && x 2) && x 4)) || (((x 0 && x 1) && x 2) && x 5)) || (((x 0 && x 2) && x 4) && x 5)) || (((x 0 && x 2) && x 4) && x 6)) || (((x 1 && x 2) && x 5) && x 6)) || ((((x 1 && x 3) && x 4) && x 5) && x 6)))
def EF : ℕ := ((((((((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 3 0) ||| (((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 2 0) &&& rawP.getD 4 0)) ||| (((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 2 0) &&& rawP.getD 5 0)) ||| (((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0)) ||| (((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 4 0) &&& rawP.getD 6 0)) ||| (((rawP.getD 1 0 &&& rawP.getD 2 0) &&& rawP.getD 5 0) &&& rawP.getD 6 0)) ||| ((((rawP.getD 1 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0) &&& rawP.getD 6 0)) ^^^ mz 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 7 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 7 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) (hk : (mz 0).testBit k = true) : EF.testBit k = f (fun v : Fin 7 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, hk, Bool.xor_true] <;> rfl
theorem bridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ y : Fin 7 → Bool, D.eval (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 7 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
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
      exact (f_bit k hk).symm
  exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩

section sevenin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x => (25417413673471030961330858251427739647 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem f_target : ∀ x : Fin 7 → Bool, f x = target x := by
  decide +kernel
def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.not, [19]⟩], 20⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel
theorem upper : HasCircuitSize 7 target 14 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, witness_eval⟩
theorem lower (s : ℕ) (h : HasCircuitSize 7 target s) : 14 ≤ s := by
  by_contra hlt
  obtain ⟨C, fits, size, computes⟩ := h
  have hf : ∀ y : Fin 7 → Bool, C.eval (List.ofFn y) = f y := fun y => (computes y).trans (f_target y).symm
  exact iroot C.size (by omega) (bridge C fits hf)
end sevenin
end PEqualNP.Outside.V_meta_96977__k14
theorem PEqualNP.Outside.V_meta_96977__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25417413673471030961330858251427739647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25417413673471030961330858251427739647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_96977__k14.upper, PEqualNP.Outside.V_meta_96977__k14.lower⟩
