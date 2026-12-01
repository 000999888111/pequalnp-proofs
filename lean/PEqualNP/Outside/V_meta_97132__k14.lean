import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97132__k14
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
def NN : Nat := 0x244
def AA : Nat := 0x7fbb5d6ebb5dddb7ff775dddffddd7ff6fff76ddffd7ff7ffbbbffbffbffaffeb6ffeb6ab6d6bffd5adabadad6dbffdabab7fedffebb6eaeb00000000000000000000000000000000
def HX : Nat := 0x40040050014900149549294002a5254525292400254548012001449151400000000000000000000000000000000
def HY : Nat := 0x8044a29144a222480088a2220022280090008922002800800444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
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
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => List X → Bool) (fun _ => false)
    (fun a r ih zs => Bool.rec (motive := fun _ => Bool) (ih (a :: zs))
      (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih zs) true (scan (h a) zs)) true (scan (h a) r))
      (Nat.beq a.w.r 0)) xs []
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (l m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0, Nat.xor a.p l, Nat.xor a.q l, a.spN, a.sp0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm1 a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def covTwGoW (l : Nat) (v : List W) : Nat → Nat → (Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → (Nat → Nat → Bool) → Bool)
    (fun a b k => k a (Nat.xor l b))
    (fun w _ ih a b k => ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def nots0Go (f : Nat → Nat → List W → Bool) (l m g e n z q miss o0 : Nat) (v r : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => Bool.rec (motive := fun _ => Bool) ih true
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        ((fun okRm => (fun okKp =>
          Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor a.s m) (fun s => st (Nat.sub z a.c) (fun z1 =>
              ins ⟨s, a.b, a.a, a.c, 0, Nat.xor a.p l, Nat.xor a.q l, a.spN, a.sp0⟩ v (fun v' =>
                Bool.rec (motive := fun _ => Bool)
                  (Bool.rec (motive := fun _ => Bool) false (child (f s) g (fun h => h v') (Nat.sub z1 a.c)) okKp)
                  true
                  (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm1 a.s v') z1) okRm)))))
            (Bool.rec (motive := fun _ => Bool) okKp true okRm))
          (Nat.ble (Nat.succ n) e))
          (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
        (Nat.beq (Nat.land a.spN miss) miss))
      false (Nat.beq (Nat.succ a.s) q))) r
def nots0 (f : Nat → Nat → List W → Bool) (l m g e n z q : Nat) (v : List W) : Bool :=
  covTwGoW l v 0 0 (fun c0 o0 => nots0Go f l m g e n z q (Nat.xor l c0) o0 v v)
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
def notsC (d : Bool) (l : Nat) (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (nots0 f l m g e n z q v) (nots (fun q z v => cv true l v (f q z v)) l m g e n z q v v) d
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => (fun v' => notsC (pos s) l (fun q z v => tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => notsC (pos s) l (fun q' z v => tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q')))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO (max0 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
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
def segsX : List (ℕ × ℕ) := [(127,130), (130,132), (132,136), (136,138), (138,140), (140,144), (144,147), (147,150), (150,154), (154,156), (156,169), (169,172), (172,183), (183,186), (186,188), (188,190), (190,194), (194,196), (196,198), (198,201), (201,214), (214,217), (217,220), (220,223), (223,225), (225,228), (228,230), (230,233), (233,236), (236,238), (238,242), (242,244), (244,246), (246,249), (249,252), (252,254), (254,257), (257,259), (259,261), (261,274), (274,276), (276,279), (279,281), (281,284), (284,287), (287,290), (290,292), (292,294), (294,296), (296,299), (299,302), (302,304), (304,316), (316,319), (319,322), (322,324), (324,336), (336,338), (338,350), (350,362)]
def segsY : List (ℕ × ℕ) := [(362,374), (374,378), (378,382), (382,395), (395,407), (407,409), (409,421), (421,425), (425,428), (428,431), (431,435), (435,448), (448,451), (451,463), (463,465), (465,469), (469,473), (473,485), (485,489), (489,493), (493,497), (497,499), (499,503), (503,507), (507,519), (519,522), (522,525), (525,529), (529,533), (533,537), (537,539), (539,542), (542,546), (546,548), (548,552), (552,555), (555,557), (557,561), (561,563), (563,566), (566,570), (570,579)]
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
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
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
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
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
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := opWR_ok 0 d ha hc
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
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    (∀ da dc : Bool, (da = false → ka = true) → (dc = false → kc = true) →
      Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g = true) := by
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
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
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
  have hspok : ∀ w ∈ r, SpOk l w := fun w hw => by
    rcases hsh.mem hw with rfl | hw; exact opW_spok d' (hs.spok a ha) (hs.spok c hc); exact hs.spok w hw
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
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v r0 : List W} {a c : W} {da dc : Bool} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b = false)
    (ho0 : (opW d' a c).s ≠ 0) (ho1 : (opW d' a c).s ≠ m)
    (hgb : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g = true)
    (hins : ∀ h', ins (opW d' a c) v h' = h' r0) :
    kids f g e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s da dc r0 = false :=
  midR_false h ho0 ho1 hgb hins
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
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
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
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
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
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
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
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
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
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false (hs.spok a ha) (hs.spok c hc) hp d'
  generalize hoa : Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) a c) 0 = da at hp
  generalize hoc : Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) c a) 0 = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = true := fun h => by
    rw [← hoa, filt fun i hi => drop_ok X hs.rep hb hl ha h hi]; rfl
  have fc : c.s ∉ S' → dc = true := fun h => by
    rw [← hoc, filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi]; rfl
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4; have hlen := s4.len; simp at hlen
    have hg_ := (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    have hza : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - a.c) g) g = true := by simpa using hg_ false true (fun _ => rfl) (fun h => by simp at h)
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) ho0 ho1 (hg_ da dc (fun _ => rfl) (fun _ => rfl)) hins
    exact fin (fun _ => rfl) c3 c4 ((kids_false hmid).2.2.2 (by omega) hza)
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2; have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hg_ := (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    have hza : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - a.c) g) g = true := by simpa using hg_ false true (fun _ => rfl) (fun h => by simp at h)
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) ho0 ho1 (hg_ da dc (fun _ => rfl) (fun h => by rw [fc q2] at h; simp at h)) hins
    have hk1 := (kids_false hmid).2.1 (fc q2) (by omega) hza
    rw [rm1_eq] at hk1
    exact ⟨_, _, hk1, by simpa using c3, c4⟩
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3; have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hg_ := (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) ho0 ho1 (hg_ da dc (fun h => by rw [fa q1] at h; simp at h) (fun _ => rfl)) hins
    exact fin (fun h => rm1_eq _ _ h) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (fa q1) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1; have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hg_ := (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) ho0 ho1 (hg_ da dc (fun h => by rw [fa q1] at h; simp at h) (fun h => by rw [fc q2] at h; simp at h)) hins
    have hk1 := (kids_false hmid).1 (fa q1) (fc q2)
    rw [rm_eq] at hk1
    exact ⟨_, _, hk1, by simpa using c3, c4⟩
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
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW l m a :: v) else (a :: r).Perm (notW l m a :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S' := by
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
  let b' : ℕ → ℕ := fun j => b j - fl a j
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
      have : fl a j = 1 := by simp [fl, hkill]
      omega
    · refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill]
      omega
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
    conv_lhs => rw [fl_pk wa]
    rw [pk_sub, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
    · intro j hj; have := hle j hj; have := fl_le a j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {l m g e n z q : ℕ} {v r : List W} (h : nots f l m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW l m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm1 a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f l m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0, Nat.xor w.p l, Nat.xor w.q l, w.spN, w.sp0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm1 w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW l m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm1 a.s v) (z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW l m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm1 a.s v) (z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f l m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f l m g e n z q v r <;> simp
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
lemma nots0Go_false {f : ℕ → ℕ → List W → Bool} {l m g e n z q miss o0 : ℕ} {v r : List W}
    (h : nots0Go f l m g e n z q miss o0 v r = false) {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q)
    (hmiss : Nat.beq (Nat.land a.spN miss) miss = true) :
    (Nat.ble n e = true → Nat.beq (Nat.land a.sp0 o0) 0 = true →
      ins (notW l m a) v (fun v' => child (f (a.s ^^^ m)) g (rm1 a.s v') (z - a.c)) = false) ∧
    (Nat.ble (n + 1) e = true →
      ins (notW l m a) v (fun v' => child (f (a.s ^^^ m)) g (fun h => h v') (z - a.c - a.c)) = false) := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots0Go f l m g e n z q miss o0 v r) true
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          ((fun okRm => (fun okKp =>
            Bool.rec (motive := fun _ => Bool) false
              (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z1 =>
                ins ⟨s, w.b, w.a, w.c, 0, Nat.xor w.p l, Nat.xor w.q l, w.spN, w.sp0⟩ v (fun v' =>
                  Bool.rec (motive := fun _ => Bool)
                    (Bool.rec (motive := fun _ => Bool) false (child (f s) g (fun h => h v') (Nat.sub z1 w.c)) okKp)
                    true
                    (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm1 w.s v') z1) okRm)))))
              (Bool.rec (motive := fun _ => Bool) okKp true okRm))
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
              (st (Nat.xor a.s m) (fun s => st (Nat.sub z a.c) (fun z1 =>
                ins ⟨s, a.b, a.a, a.c, 0, Nat.xor a.p l, Nat.xor a.q l, a.spN, a.sp0⟩ v (fun v' =>
                  Bool.rec (motive := fun _ => Bool)
                    (Bool.rec (motive := fun _ => Bool) false (child (f s) g (fun h => h v') (Nat.sub z1 a.c)) okKp)
                    true
                    (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm1 a.s v') z1) okRm)))))
              (Bool.rec (motive := fun _ => Bool) okKp true okRm))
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
          (Bool.rec (motive := fun _ => Bool) false (child (f (a.s ^^^ m)) g (fun h => h v') (z - a.c - a.c)) (Nat.ble (Nat.succ n) e))
          true (child (f (a.s ^^^ m)) g (rm1 a.s v') (z - a.c)))
          (fun v' hv' => by rw [bR, hv', Bool.cond_true]) (Bool.eq_true_of_not_eq_false hc)
        exact Bool.noConfusion (hbad.symm.trans h1)
      · intro hkp
        have hkp' : Nat.ble (Nat.succ n) e = true := hkp
        rw [hkp'] at h1; dsimp only at h1
        have hor : Bool.rec (motive := fun _ => Bool) true true (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)) = true := by
          cases Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e) <;> rfl
        rw [hor] at h1; dsimp only [st_eq] at h1
        by_contra hc
        have hbad := ins_mono (P2 := fun v' => Bool.rec (motive := fun _ => Bool)
          (child (f (a.s ^^^ m)) g (fun h => h v') (z - a.c - a.c)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f (a.s ^^^ m)) g (rm1 a.s v') (z - a.c))
            (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))))
          (fun v' hv' => by
            rw [hv']
            cases Bool.rec (motive := fun _ => Bool) false (child (f (a.s ^^^ m)) g (rm1 a.s v') (z - a.c))
              (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)) <;> rfl) (Bool.eq_true_of_not_eq_false hc)
        exact Bool.noConfusion (hbad.symm.trans h1)
    · refine ih ?_ ha
      revert h; cases nots0Go f l m g e n z q miss o0 v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f l m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW l m a ∨ w ∈ v := by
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
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) <;> simp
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
    have h : child (f (a.s ^^^ m)) g (rm1 a.s r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm1 a.s r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm1_eq _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
lemma notsC_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q)
    (hp : notsC (pos' t) l f m g e n z q v = false) :
    ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW l m a ∨ w ∈ v := by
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
      have h := hKp (Nat.ble_eq_true_of_le (by omega))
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
  have : Std.Symm (fun a c : V_meta_97132__k14.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_aux {h : X → X → Bool} : ∀ (xs zs : List X),
    List.rec (motive := fun _ => List X → Bool) (fun _ => false)
      (fun a r ih zs => Bool.rec (motive := fun _ => Bool) (ih (a :: zs))
        (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih zs) true (scan (h a) zs)) true (scan (h a) r))
        (Nat.beq a.w.r 0)) xs zs = false →
    (∀ a ∈ xs, a.w.r = 0 → ∀ c ∈ zs, h a c = false) ∧
    (∀ a ∈ xs, ∀ c ∈ xs, a ≠ c → (a.w.r = 0 ∨ c.w.r = 0) → h a c = false ∨ h c a = false) := by
  intro xs; induction xs with
  | nil => intro zs _; exact ⟨by simp, by simp⟩
  | cons u r ih =>
    intro zs hp
    change Bool.rec (motive := fun _ => Bool) _ _ (Nat.beq u.w.r 0) = false at hp
    cases hu : Nat.beq u.w.r 0 with
    | false =>
      rw [hu] at hp; dsimp only at hp
      obtain ⟨h1, h2⟩ := ih (u :: zs) hp
      have hu0 : u.w.r ≠ 0 := fun e => by rw [e, Nat.beq_refl] at hu; simp at hu
      refine ⟨fun a ha ha0 c hc => ?_, fun a ha c hc hne hr => ?_⟩
      · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact absurd ha0 hu0; exact h1 a ha ha0 c (by simp [hc])
      · simp only [List.mem_cons] at ha hc
        rcases ha with rfl | ha <;> rcases hc with rfl | hc
        · exact absurd rfl hne
        · exact Or.inr (h1 c hc (hr.resolve_left hu0) a (by simp))
        · exact Or.inl (h1 a ha (hr.resolve_right hu0) c (by simp))
        · exact h2 a ha c hc hne hr
    | true =>
      rw [hu] at hp; dsimp only at hp
      cases hsr : scan (h u) r with
      | true => rw [hsr] at hp; simp at hp
      | false =>
        rw [hsr] at hp; dsimp only at hp
        cases hsz : scan (h u) zs with
        | true => rw [hsz] at hp; simp at hp
        | false =>
          rw [hsz] at hp; dsimp only at hp
          obtain ⟨h1, h2⟩ := ih zs hp
          refine ⟨fun a ha ha0 c hc => ?_, fun a ha c hc hne hr => ?_⟩
          · simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exact scan_false hsz c hc; exact h1 a ha ha0 c hc
          · simp only [List.mem_cons] at ha hc
            rcases ha with rfl | ha <;> rcases hc with rfl | hc
            · exact absurd rfl hne
            · exact Or.inl (scan_false hsr c hc)
            · exact Or.inr (scan_false hsr a ha)
            · exact h2 a ha c hc hne hr
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false :=
  (pairsN_aux xs [] hp).2 a ha c hc hne hr
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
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
lemma pair_midO {thr n e : ℕ} {f : ℕ → List W → Bool} {m g n' z : ℕ} {v : List W} {d d' : Bool} {l o : ℕ} {a c : W}
    (ha : SpOk l a) (hc : SpOk l c)
    (hlt : thr < (opW d' a c).s) (hp : pair (modeF n e (midO thr f m g e n' z v)) (mkx d l o a) (mkx d l o c) = false) :
    modeF n e (mid f m g e n' z v) a c (Nat.beq (dfc d d' l o a c) 0) (Nat.beq (dfc d d' l o c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b = false :=
  modeF_midO hlt (pair_false ha hc hp d')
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
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → notsC (pos' s) l (fun q z v => tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => notsC (pos' s) l (fun q' z v => tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q')))
        m g (k - 1 - s - y) v.length z (q + 1) v))) m g (k - s - y) v.length z 0 (frz v) = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => (fun v' => notsC (pos s) l (fun q z v => tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => notsC (pos s) l (fun q' z v => tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q')))
        m g (k - 1 - s - y) v.length z (q + 1) v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool))) m g (k - s - y) v.length z 0 v')
      (frz v))) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    dsimp only [prd] at h
    cases hp : pos' s <;> simp only [hp, cond_true, cond_false] at h ⊢ <;> exact h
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
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (V_meta_97132__k14.X → V_meta_97132__k14.X → Bool) → List V_meta_97132__k14.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq _ _ _ _ _ _ _ _ _ hs.spok] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma gate_soundO {thr : ℕ} {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hlt : thr < (opW d' a c).s)
    (hp : pair (modeF n e (midO thr f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_midO (hs.spok a ha) (hs.spok c hc) hlt hp
  generalize hoa : Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) a c) 0 = da at hp
  generalize hoc : Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) c a) 0 = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu; unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢; apply Nat.eq_of_testBit_eq; intro i; have := hu i; rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢; apply Nat.eq_of_testBit_eq; intro i; have := hu i; rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = true := fun h => by
    rw [← hoa, filt fun i hi => drop_ok X hs.rep hb hl ha h hi]; rfl
  have fc : c.s ∉ S' → dc = true := fun h => by
    rw [← hoc, filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi]; rfl
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this; rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3; have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4; have hlen := s4.len; simp at hlen
    have hg_ := (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    have hza : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - a.c) g) g = true := by simpa using hg_ false true (fun _ => rfl) (fun h => by simp at h)
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) ho0 ho1 (hg_ da dc (fun _ => rfl) (fun _ => rfl)) hins
    exact fin (fun _ => rfl) c3 c4 ((kids_false hmid).2.2.2 (by omega) hza)
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2; have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hg_ := (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    have hza : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - a.c) g) g = true := by simpa using hg_ false true (fun _ => rfl) (fun h => by simp at h)
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) ho0 ho1 (hg_ da dc (fun _ => rfl) (fun h => by rw [fc q2] at h; simp at h)) hins
    have hk1 := (kids_false hmid).2.1 (fc q2) (by omega) hza
    rw [rm1_eq] at hk1
    exact ⟨_, _, hk1, by simpa using c3, c4⟩
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3; have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hg_ := (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) ho0 ho1 (hg_ da dc (fun h => by rw [fa q1] at h; simp at h) (fun _ => rfl)) hins
    exact fin (fun h => rm1_eq _ _ h) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (fa q1) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1; have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hg_ := (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) ho0 ho1 (hg_ da dc (fun h => by rw [fa q1] at h; simp at h) (fun h => by rw [fc q2] at h; simp at h)) hins
    have hk1 := (kids_false hmid).1 (fa q1) (fc q2)
    rw [rm_eq] at hk1
    exact ⟨_, _, hk1, by simpa using c3, c4⟩
lemma nodeO_bi {thr : ℕ} {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (V_meta_97132__k14.X → V_meta_97132__k14.X → Bool) → List V_meta_97132__k14.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S') (hlt : thr < op d' x y)
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeO thr f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeO_eq _ _ _ _ _ _ _ _ _ _ hs.spok] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_soundO X hs hm hk hd hn hSe hb hl ha hc (by rw [opW_s]; exact hlt) h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_soundO X hs hm hk hd hn hSe hb.symm hl hc ha (by rw [opW_s, op_comm]; exact hlt) h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound {R : ℕ → ℕ} (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ {R' : ℕ → ℕ}, RR R' → ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R' v → ∀ k' ≤ k, ¬ Min R' m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {R' : ℕ → ℕ} {v r : List W} {o : ℕ}, Cod R' v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R' r := by
    intro R' v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {R' : ℕ → ℕ} {v r : List W} {a : W}, Cod R' v → (∀ w ∈ r, w = notW l m a ∨ w ∈ v) → Cod R' r := by
    intro R' v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  have hnoBi : ∀ {k0 : ℕ} {d : Bool} {a b : ℕ} {S1 : Finset ℕ}, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → False := by
    intro k0 d a b S1 hk' hb hl
    subst hk'
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg V_meta_97132__k14.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF hR _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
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
  have hcodF : Cod R1 (frz v) := by
    intro w hw; right; obtain ⟨w0, hw0, rfl⟩ := frz_mem hw
    have hws : w0.s ∈ S := hs.rep.mem.2 ⟨w0, hw0, rfl⟩
    simp [R1, hws]
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · exact hnoBi rfl hb hl
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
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
      have hsF := hs.frz
      obtain ⟨wa, hwa, rfl⟩ := hsF.rep.mem.1 hu.sub.1
      have h2 := hN t0 rfl
      obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := notsC_sound X (k := k + 1) hsF hm (by omega) (frz_len v).symm (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) h2
      have hm1 : Min R1 m T (k0 + 1) t0 S1 := ⟨hb1.live hl', (hu.min hl1 hm.2).2⟩
      obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
      have hf1 := (hF1 _).symm.trans hf1
      beta_reduce at hf1
      rw [Bool.cond_eq_ite] at hf1
      split_ifs at hf1 with hf2
      rw [Bool.not_eq_true] at hf2
      obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1 hl' hy1) hb1 hl' (fun h xs hp a c ha hc hax hcy hxs => by
        subst hxs
        exact Or.inl (pairsP_false (by rw [List.map_map]; simpa [Function.comp_def, mkx] using hst1.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb1.1 (by rw [← hcy, ← e]; rfl)))) hf2
      exact hF hR1 _ _ _ _ _ hf hst (codB (codU hcodF hmem1) hmem) k0 (by simpa using hk) (hb1.min hl' hm1.2)
    · have hxS : x ∈ S := by by_contra h'; simp [R1, h'] at hx
      have hyS : y ∈ S := by by_contra h'; simp [R1, h'] at hy'
      obtain ⟨S', hbC, hlC⟩ := comm_un_bi hu hfS (fun e => hfS (e ▸ hxS)) (fun e => hfS (e ▸ hyS)) hb1 hl1'
      exact hnoBi (by omega) hbC hlC
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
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
      exact hF hR1 _ _ _ _ _ hf hst (codB (codU (codU hcodF hmem1) hmem2) hmem) k0 (by simpa using hk) (hb1.min hl' hm2.2)
    · have hxS : x ∈ S := by by_contra h'; simp [R1, h'] at hx
      have hyS : y ∈ S := by by_contra h'; simp [R1, h'] at hy'
      obtain ⟨S1', hb1', hl1'⟩ := comm_un_bi hu' hfS1 (fun e => hfS' (e ▸ hxS)) (fun e => hfS' (e ▸ hyS)) hb2 hl2'
      obtain ⟨S', hbC, hlC⟩ := comm_un_bi hu hfS (fun e => hfS (e ▸ hxS)) (fun e => hfS (e ▸ hyS)) hb1' hl1'
      exact hnoBi (by omega) hbC hlC
theorem look_sound : ∀ (fuel : ℕ) {R : ℕ → ℕ}, RR R → ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro R _ k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro R hR k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR (fun hR' => ih hR') hs hcod hlen hy k' hk hm hyk
end sound
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveGt R (max0 v) m T k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveGt R (max0 v) m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ (k0 : ℕ) (d : Bool) (a b : ℕ) (S1 : Finset ℕ), k' = k0 + 1 → R a ≠ 0 → R b ≠ 0 → max0 v < op d a b →
      Bi Z0 d a b S S1 → Live Z0 m T k0 t S1 →
      ∃ z' r, f (k - 1) t z' r = false ∧ StOk P T l (k - 1) z' r S1 ∧ ∀ w ∈ r, (w.s = op d a b ∧ w.r = 0) ∨ w ∈ v) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, hmW.mono (C_mono Set.subset_union_right)⟩
  rcases frontGt hR hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlt, hb, hl1⟩
  · exact mv_sound X hR (fun hR' => look_sound X K hR') hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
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
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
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
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun k0 d a b S1 hk' ha hb' hlt hb hl1 => ?_
      subst hk'
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hcard := hs.rep.card
      exact nodeO_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hyk) hb hl1 hlt (fun h xs hp wa wc hwa hwc hax hcy hxs => by
        subst hxs
        have har : wa.r ≠ 0 := by rw [hcod wa hwa, hax]; exact ha
        have hcr : wc.r ≠ 0 := by rw [hcod wc hwc, hcy]; exact hb'
        exact pairs_any hp (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr) (fun e => hb.1 (by rw [← hax, ← hcy]; exact congrArg V_meta_97132__k14.X.s e))) hy1
end sound
def rawP : List ℕ := [0x7f83416ebb5dc1b000775dddffc1d0006fff76ddffd0007ffbbbffaadbad8ab696ab696ab2c2bb6c4a5aba5852cb6ecaba956ed6f63b2eaeb0000000000000000000000000000000026814026190cc0b225330ccc96c0d24924bb324c9ad264267999358003ff80000600006030c03ffc40183a1800c3ffc2388000dffe3b0e2ebaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x7fb85d0e8341dc37ff7041dc001c17ff600076ddffd7ff0003bbffb56ad6af5a32f5a32894563eb518ca388ac65a975a8aa6b65dba8362ae3000000000000000000000000000000001d980d0a82414c11bb70415c718c01d76386549475d1cf1ca2a8ee8000000ffe30ffe30880063ffd18c23800c61800188207fe1ffe83608e3cccccccccccccccccccccccccccccccc, 0x7fbb0160b85c1d8000775c1dffddc0006fff061c0017ff7ff838003ab32b0eac84eac84a2686a3585a128ad0d09b6d80b8355896dcb86e0e8000000000000000000000000000000005aba0140a8541d05855554156add45896b5b061d6895b75b383ad43ff8000ffe80ffe80a060680001a0280c0d01bffc0b830001ffeb86e0e8f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0x7fbb5c00bb001db7ff005dc0001dd7ff000006c00017ff7ffbbbffbd3bd3ad4e20f4eb6006d42c9d1ad810da841bb5da00369ed91e896ea21000000000000000000000000000000006b2b5400bb0015a6ce005d81a315d6ae0d1406c1a906b96bcb335b3ffbffa00000ffeb6006d000001ad800da001bffda0037fec000006ea00ff00ff00ff00ff00ff00ff00ff00ff00, 0x7fbb5d6e00001db7ff770000001dd7ff6fff70000017ff7ffb80003db3db2f6cb6d6c20006d6bed9508000dad6d2b9901036dcdddcbb440000000000000000000000000000000000075b3596e000019b773770001d19997736ee77001d1975e75f383ac3ffbffaffeb600000006d6bffd400000dad6c000000037fedffebb00000ffff0000ffff0000ffff0000ffff0000, 0x7fbb5d6ebb5dc00000000000001dd7ff6fff76ddffc0000000000039c39c2e70b6e70b6ab00030e0000020dad6db3e1aba84e011e01200042000000000000000000000000000000007a3b5d6cbb5d800784000001e21dd7bc4f7866d9ee07a07a0003d03ffbffaffeb6ffeb6ab0000000000000dad6dbffdaba800000000000000ffffffff00000000ffffffff00000000, 0x7fbb5d6ebb5dddb7ff775dddffc0000000000000000000000000003e03e02f80b6f80b6ab6d6bf015adaba000003c0002007001e002008088000000000000000000000000000000007c3b5d6eb359ddb7f86659d9fc0007c00f800001f007c07c0003e03ffbffaffeb6ffeb6ab6d6bffd5adaba000000000000000000000000000ffffffffffffffff0000000000000000]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 128 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := 0x7fbb5d6ebb5dddb7ff775dddffddd7ff6fff76ddffd7ff7ffbbbffbffbffaffeb6ffeb6ab6d6bffd5adabadad6dbffdabab7fedffebb6eaeb13575757135f575f1357777717ff77ff
def kmGroup0 : Array Nat := #[0x0, 0x7f83416ebb5dc1b225775dddffc1d2496fff76ddffd2647ffbbbffaadbff8ab696ab696ab2c2bffc4a5aba5852cbffcaba956edffe3b2eaebaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x7fb85d0e8341dc37ff7041dc719c17ff638676ddffd7ff1ca3bbffb56ad6affe32ffe32894563ffd18ca388ac65a975a8aa7fe5ffe8362ae3cccccccccccccccccccccccccccccccc, 0x0, 0x7fbb0160b85c1d8585775c1dffddc5896fff061d6897ff7ff83ad43ffb2b0ffe84ffe84a2686a3585a128ad0d09bffc0b835589ffeb86e0e8f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0x7fbb416ebb5dddb7a5775dddffddd7c96fff76ddffd7ff7ffbbbffbffbff8ffe96ffe96ab6c6bffc5a5abad8d2dbffcabab57edffebb6eaebfafafafafafafafafafafafafafafafa, 0x0, 0x0, 0x7fbb5c00bb001db7ff005dc1a31dd7ff0d1406c1a917ff7ffbbbffbffbffad4e20ffeb6006d42c9d1ad810da841bffda0037fed91e896ea21ff00ff00ff00ff00ff00ff00ff00ff00, 0x0, 0x7fbb5d0ebb41ddb7ff705dddf39dd7ff6f9676ddffd7ff7ffbbbffbffbffaffe32ffeb6896d63ffd1ada38dac65bffda8ab7fedffe8b6eae3ffccffccffccffccffccffccffccffcc, 0x0, 0x0, 0x0, 0x0]
def kmGroup1 : Array Nat := #[0x0, 0x7fbb5d6e00001db7ff770001d19dd7ff6fff7001d197ff7ffb83ac3ffbffaffeb6d6c20006d6bffd508000dad6d2b9901037fedffebb44000ffff0000ffff0000ffff0000ffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7fbb5d6ebb001db7ff775dc1f39dd7ff6fff76c1f997ff7ffbbbffbffbffaffeb6ffeb6006d6bffd5ad810dad6dbffda1037fedffebb6ea21ffffff00ffffff00ffffff00ffffff00, 0x0, 0x7fbb5d6ebb41ddb7ff775dddf39dd7ff6fff76ddffd7ff7ffbbbffbffbffaffeb6ffeb6896d6bffd5ada38dad6dbffda9ab7fedffebb6eae3ffffffccffffffccffffffccffffffcc, 0x0, 0x7fbb5d6ebb5c1db7ff775dddffddd7ff6fff76ddf997ff7ffbbbffbffbffaffeb6ffeb6a26d6bffd5ada9adad6dbffdab837fedffebb6eae9fffffff0fffffff0fffffff0fffffff0, 0x0]
def kmGroup2 : Array Nat := #[0x0, 0x0, 0x7fbb5d6ebb5dc00784000001e21dd7ff6fff76ddffc7a07a0003d03ffbffaffeb6ffeb6ab00030e0000020dad6dbffdaba84e011e01200042ffffffff00000000ffffffff00000000, 0x7fbb5d6ebb5dc1b7a5775dddffddd7ff6fff76ddffd7e47ffbbbffbffbffaffeb6ffeb6ab2c2bffc4a5abadad6dbffdaba95eedffe3b2eaebffffffffaaaaaaaaffffffffaaaaaaaa, 0x7fbb5d6ebb5ddc37ff7041ddf39dd7ff6fff76ddffd7ff7ea3bbffbffbffaffeb6ffeb6ab4563ffd18ca38dad6dbffdabaa7fe5ffe9362ae3ffffffffccccccccffffffffcccccccc, 0x0, 0x7fbb5d6ebb5ddd8785775c1dffddd7ff6fff76ddffd7ff7ff83bd43ffbffaffeb6ffeb6ab686b3f85a12aadad6dbffdabab5f89ffeba6e0eafffffffff0f0f0f0fffffffff0f0f0f0, 0x7fbb5d6ebb5dddb7a5775dddffddd7ff6fff76ddffd7ff7ffbbbffbffbffaffeb6ffeb6ab6c6bffc5a5abadad6dbffdabab5fedffebb6eaebfffffffffafafafafffffffffafafafa, 0x0, 0x0, 0x0, 0x0, 0x7fbb5d6ebb5dddb7ff705dddf39dd7ff6fff76ddffd7ff7ffbbbffbffbffaffeb6ffeb6ab6d63ffd1ada38dad6dbffdabab7fedffe9b6eae3ffffffffffccffccffffffffffccffcc, 0x0, 0x0]
def kmGroup3 : Array Nat := #[0xb5d5ffff57ffffffffffffffffeabffffffff9ffffffffffffffffc7ffffffffff1ff7ffffffffffffffff3fffe4dbfffffffffffffffffff0fff0fffffffffff0fff0fffffffffff, 0x0, 0x0, 0x7fbb5d6ebb5dddb7ff770001f39dd7ff6fff76ddffd7ff7ffb83fc3ffbffaffeb6ffeb6ab6d6bffd508020dad6dbffdabab7fedffebb44042ffffffffffff0000ffffffffffff0000, 0x0, 0x7fbb5d6ebb5dddb7ff7741ddf39dd7ff6fff76ddffd7ff7ffbbbffbffbffaffeb6ffeb6ab6d6bffd58ca38dad6dbffdabab7fedffebb66ae3ffffffffffffccccffffffffffffcccc, 0x0, 0x7fbb5d6ebb5dddb7ff775c1dffddd7ff6fff76ddffd7ff7ffbbbfc3ffbffaffeb6ffeb6ab6d6bffd5a92aadad6dbffdabab7fedffebb6e0eafffffffffffff0f0fffffffffffff0f0, 0x0, 0x0, 0x0, 0x7fbb5d6ebb5dddb7ff775dc1f39dd7ff6fff76ddffd7ff7ffbbbffbffbffaffeb6ffeb6ab6d6bffd5ad830dad6dbffdabab7fedffebb6ea63ffffffffffffff00ffffffffffffff00, 0x0, 0x0, 0x0]
def kmGroup4 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x7fbb5d6ebb5dddb7ff775dddffc007c00f800001f007c07c0003e03ffbffaffeb6ffeb6ab6d6bffd5adaba000003c0002007001e002008088ffffffffffffffff0000000000000000, 0x7fbb5d6ebb5dddb7ff775dddffc1d7c96fff76ddffd7e47ffbbbffbffbffaffeb6ffeb6ab6d6bffd5adaba5852cbffcaba976edffe3b2eaebffffffffffffffffaaaaaaaaaaaaaaaa, 0x7fbb5d6ebb5dddb7ff775dddffdc17ff6f8676ddffd7ff7ca3bbffbffbffaffeb6ffeb6ab6d6bffd5adaba8ac65bd75aaaa7fe5ffea36aaebffffffffffffffffcccccccccccccccc, 0x0, 0x7fbb5d6ebb5dddb7ff775dddffddc7c96fff061df897ff7ff83bf43ffbffaffeb6ffeb6ab6d6bffd5adabad0d09bffc0b837589ffeb86e0e8fffffffffffffffff0f0f0f0f0f0f0f0, 0x7fbb5d6ebb5dddb7ff775dddffddd7c96fff76ddffd7ff7ffbbbffbffbffaffeb6ffeb6ab6d6bffd5adabad8d2dbffcabab77edffebb6eaebfffffffffffffffffafafafafafafafa, 0x0, 0x0, 0x7fbb5d6ebb5dddb7ff775dddffddd7ff0f9406c1f917ff7ffbbbffbffbffaffeb6ffeb6ab6d6bffd5adabada841bffda2037fedf1ea96eaa9ffffffffffffffffff00ff00ff00ff00, 0x0, 0x7fbb5d6ebb5dddb7ff775dddffddd7ff6f9676ddffd7ff7ffbbbffbffbffaffeb6ffeb6ab6d6bffd5adabadac65bffdaaab7fedffeab6eaebffffffffffffffffffccffccffccffcc]
def kmGroup5 : Array Nat := #[0x0, 0x7fbb5d6ebb5dddb7ff775dddffddd7ff6fff06ddf997ff7ffbbbffbffbffaffeb6ffeb6ab6d6bffd5adabadad49bffdab837fedffeb96eae9fffffffffffffffffff0fff0fff0fff0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7fbb5d6ebb5dddb7ff775dddffddd7ff6fff761df997ff7ffbbbfc3ffbffaffeb6ffeb6ab6d6bffd5adabadad6dbffd0b837fedffebb6e0e8fffffffffffffffffffff0f0fffff0f0, 0x0, 0x0, 0x0, 0x7fbb5d6ebb5dddb7ff775dddffddd7ff6fff76c1f997ff7ffbbbffbffbffaffeb6ffeb6ab6d6bffd5adabadad6dbffda3037fedffebb6eaa9ffffffffffffffffffffff00ffffff00, 0x0]
def kmGroup6 : Array Nat := #[0x9fdcafffffffee59bfffffffffffffffffffffffffffffffffffffc3fc3fdffffffffffff92ffffffffffffffffffffffffffffffffffffff00ffffff00ffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7fbb5d6ebb5dddb7ff775dddffddd7ff6fff76ddffc7e07e0003f03ffbffaffeb6ffeb6ab6d6bffd5adabadad6dbffdaba87e01fe032080caffffffffffffffffffffffff00000000, 0x7fbb5d6ebb5dddb7ff775dddffddd7ff6fff76ddffd7e47ffbbbffbffbffaffeb6ffeb6ab6d6bffd5adabadad6dbffdaba97eedffe3b2eaebffffffffffffffffffffffffaaaaaaaa, 0x7fbb5d6ebb5dddb7ff775dddffddd7ff6fff76ddffd7ff7ea3bbffbffbffaffeb6ffeb6ab6d6bffd5adabadad6dbffdabaa7fe5ffeb36aaebffffffffffffffffffffffffcccccccc, 0x0, 0x7fbb5d6ebb5dddb7ff775dddffddd7ff6fff76ddffd7ff7ff83bf43ffbffaffeb6ffeb6ab6d6bffd5adabadad6dbffdabab7f89ffeba6e0eafffffffffffffffffffffffff0f0f0f0, 0x0, 0x0, 0x0, 0x0]
def kmGroup7 : Array Nat := #[0xd97ebfd9e6f33f4fffccf333693f2fffdb44cdb3652fffd98666ca7ffc527ffff9ffff9fcf3fc493bfe7c5e7ff3c913dc77fff2909c4f1d1455555555555555555555555555555555, 0x0, 0xfffeffdfe7f3ff7ffffcf3ff79bf3ffffbc6ffffffffffdda7fffffffed6fffffbffffbfdf7fffffbfeffdefff7e977fcfffff7fffc7f3ff7dddddddddddddddddddddddddddddddd, 0x0, 0x0, 0x0, 0x0, 0x7fbb5d6ebb5dddb7ff775dddffddd7ff6fff76ddffd7ff7ffb83fc3ffbffaffeb6ffeb6ab6d6bffd5adabadad6dbffdabab7fedffebb4c0caffffffffffffffffffffffffffff0000, 0xffffffd9fff33fffffccfff3eb3fffffdf54cff3ed3ffffffffffffffffffffff9ffffffcfffec9fbfffd5ffff3fffffc77ffff91fcdfff35ff55ff55ff55ff55ff55ff55ff55ff55, 0x0, 0xffffffdffff3fffffffcfffffbbfffffffd6fffffffffffffffffffffffffffffbffffffdfffffffbffffdffff7fffffcfffffffffcfffff7ffddffddffddffddffddffddffddffdd, 0x0, 0xfffffff9ffff3fffffffffffffffffffffffcfffedbffffffffffffffffffffffdffffffefffefdfffffdfffffbfffffff7ffffffffdffffdfff5fff5fff5fff5fff5fff5fff5fff5, 0x0, 0x0]
def kmGroup8 : Array Nat := #[0x0, 0xffffffffe6f33ffffffff333f9bffffffffffdb3f5bfffffffe7ee7fffffffffffffff9fcfffffffffe7c5fffffeb9bdd77ffffffffff5d14ffff5555ffff5555ffff5555ffff5555, 0x0, 0x0, 0x0, 0xfffffffffeff3fffffffff3fffffffffffffffbffdbffffffffffe7fffffffffffffffdfeffffffffff7cffffffffffdff7fffffffffffdfcfffff5f5fffff5f5fffff5f5fffff5f5, 0x0, 0x0, 0x0, 0xfffffffffff33ffffffffff3fbbffffffffffff3fdbfffffffffffffffffffffffffffffcfffffffffffd5ffffffffffd77ffffffffffff35ffffff55ffffff55ffffff55ffffff55, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup9 : Array Nat := #[0x0, 0x0, 0xffffffffffffff4fffccf333eb3fffffffffffffffeffffb8667da7fffffffffffffffffff3ff4f3bfe7e5ffffffffffffffff39e9d6f1d56ffffffff55555555ffffffff55555555, 0x0, 0xffffffffffffff7ffffcf3fffbbfffffffffffffffffffffa7ffffffffffffffffffffffff7fffffbfeffdffffffffffffffff7fffd7f3ff7ffffffffddddddddffffffffdddddddd, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffccfff3eb3ffffffffffffffffffffffffffffffffffffffffffffffffffcffbffff5fffffffffffffffff9ffdffff77ffffffffff55ff55ffffffffff55ff55, 0x0, 0x0, 0x0, 0x0]
def kmGroup10 : Array Nat := #[0x0, 0x0, 0x0, 0xfffffffffffffffffffff333fbbfffffffffffffffffffffffe7fe7fffffffffffffffffffffffffffe7e5fffffffffffffffffffffff5d56ffffffffffff5555ffffffffffff5555, 0x0, 0x8a4ca691ffffe6488c88ffffffe6688c91188fffffe8a18a0c7fffc24c24d09349fffffff9294126bfffff25293fffffffc923222344fffff0000ffff0000ffff0000ffff0000ffff, 0xffcfe7ffffffe7faadffffffffe7facdfffffffffffae5ffffffffeadfffdab7dffffffffbebfffeffffff7d7bffffffffdd6fffff7ffffffaaaaffffaaaaffffaaaaffffaaaaffff, 0xfffcff9ffffffe7ffff8fffffffe7ffff39effffffffff9eaffffff76ef6ffff7bfffffffd7f7fffbfffffafef7fffffffefff7fffc7fffffccccffffccccffffccccffffccccffff, 0x0, 0xffffa7f1ffffffcd8dffffffffffed8dffff8ffffffffffffc7fffffff2fdfffcdffffffffafe37efffffff5f9bffffffffd7bbffffcffffff0f0fffff0f0fffff0f0fffff0f0ffff, 0xffffe7ffffffffffadffffffffffffcdffffffffffffffffffffffffffffdfffdfffffffffeffffefffffffdfbfffffffffd7fffffffffffffafafffffafafffffafafffffafaffff, 0x0, 0x0, 0xfffffe91ffffffffff88ffffffffffff9d1c8ffffffffffffffffffffffffddf69fffffffffd6dbfbfffffffad3ffffffffffffb3fcdfffffff00ffffff00ffffff00ffffff00ffff, 0x0]
def kmGroup11 : Array Nat := #[0xffffff9ffffffffffff8ffffffffffffff9effffffffffffffffffffffffffff7bffffffffff7fffbfffffffef7fffffffffffffffcffffffffccffffffccffffffccffffffccffff, 0x0, 0xfffffff1ffffffffffffffffffffffffffff8fffffffffffffffffffffffffffedffffffffffeffffffffffffdbffffffffffffffffdffffffff0fffffff0fffffff0fffffff0ffff, 0x0, 0xffffffffffffffffffffffffffff2fffdfc4cdb3f52ffffd8667ea7fffffffffffffffffffffffffffffffe7ff3fd13de77fff3f09e4f9d9cffffffffffffffff5555555555555555, 0x0, 0xffffffffffffffffffffffffffff3fffffc6fffffffffffda7ffffffffffffffffffffffffffffffffffffefff7fd77fefffff7fffe7fbfffffffffffffffffffdddddddddddddddd, 0x0, 0xffffffffffffffffffffffffffffefffffffcfbffdbffffffe7ffe7ffffffffffffffffffffffffffffffff7ffbffffdff7fffbffffcffdfcfffffffffffffffff5f5f5f5f5f5f5f5, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffffffffdfd4cff3fd3fffffffffffffffffffffffffffffffffffffffffffffff3fffffe77fffff1fedfffbdffffffffffffffffff55ff55ff55ff55, 0x0, 0x0]
def kmGroup12 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffffffffffffffffdb3f5bfffffffe7ee7ffffffffffffffffffffffffffffffffffffff9bdf77ffffffffffdd9cffffffffffffffffffff5555ffff5555, 0x0, 0xffffffffffffe64f8c88ffffffffffffffffffffffefa1fa0c7ffffffffffffffffffffff92971e6bfffffffffffffffffcde333e356fffffffffffff0000ffffffffffff0000ffff, 0xffffffffffffe7ffadffffffffffffffffffffffffffe5fffffffffffffffffffffffffffbebfffeffffffffffffffffffddefffff7ffffffffffffffaaaaffffffffffffaaaaffff, 0xfffffffffffffe7ffff8fffffffffffffffffffffffffffeaffffffffffffffffffffffffd7f7fffbfffffffffffffffffefff7fffd7fffffffffffffccccffffffffffffccccffff, 0x0, 0xffffffffffffffcf8dfffffffffffffffffffffffffffffffc7fffffffffffffffffffffffaff3fefffffffffffffffffffdfbbffffeffffffffffffff0f0fffffffffffff0f0ffff, 0x0, 0x0, 0x0]
def kmGroup13 : Array Nat := #[0xffffffffffffffffff88fffffffffffffffffffffffffffffffffffffffffffffffffffffffd7dffbffffffffffffffffffffffbffdffffffffffffffff00ffffffffffffff00ffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffffffffffffffffffefffff8667fa7fffffffffffffffffffffffffffffffffffffffffffffff3fe9f6f9ddeffffffffffffffffffffffff55555555, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup14 : Array Nat := #[0xe267f2f57dbeb3ee448fbea3fff3fe289fffab6b8a2e30fffd57117ffffff0a5cf0a5cf77ff9c14ae73dc7ff39e7ffe77df949e2457c9f71c33333333333333333333333333333333, 0xffe7f3fffffff3fe65fffffffff3fe69fffffffffffe74fffffffffffffffab7dfab7dfffffbfffeef7fffff7befffeffffd6fffff7fbffffbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb, 0x0, 0x0, 0xfffff3f5fdfebfefc5fffebfffffffa9ffffaf7feabffffffd7fd57fffffffffcffffcff7fffe35aff3fcffff9ffffe7fdfd59fffffcff7fcf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3, 0xfffff3ffffffffffe5ffffffffffffe9ffffffffffffffffffffffffffffffffdffffdfffffffffeff7ffffffbffffeffffd7fffffffffffffbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffe66fcc9f988fffffefe1fe0c7fffffffffffffffffffffffffffffffffff25293fffffffcf233e2364fffffffffffffffffffff0000ffff0000ffff, 0xffffffffffffffffffffffffffe7ffcdffffffffffffe5ffffffffffffffffffffffffffffffffffffffff7d7bffffffffdf6fffff7ffffffffffffffffffffffaaaaffffaaaaffff, 0xfffffffffffffffffffffffffffe7fffff9efffffffffffeafffffffffffffffffffffffffffffffffffffafef7fffffffefff7fffe7fffffffffffffffffffffccccffffccccffff, 0xfffffff5fffebfffffffffffffffffffffffafffebbfffffffffffffffffffffefffffff7fffefdfffffdffffdfffffffdfffffffffdffffdfff3fff3fff3fff3fff3fff3fff3fff3, 0xffffffffffffffffffffffffffffefcdffff8ffffffffffffc7ffffffffffffffffffffffffffffffffffff5f9bfffffffff7bbffffcffffffffffffffffffffff0f0fffff0f0ffff, 0x0]
def kmGroup15 : Array Nat := #[0x0, 0xffffffff7dbebfffffffbea3fffffffffffffb6bdbbfffffffd7bd7fffffffffffdedef77ffffffff7bdc7fffff7fff77dffffffffffdf71cffff3333ffff3333ffff3333ffff3333, 0xffffffffffffffffffffffffffffffff9f9c8fffffffffffffffffffffffffffffffffffffffffffffffffffad3fffffffffffff3fedfffffffffffffffffffffff00ffffff00ffff, 0x0, 0x0, 0xfffffffffdfebffffffffebfffffffffffffff7ffbbffffffffffd7ffffffffffffffeff7fffffffffbfcffffffffff7fdffffffffffff7fcfffff3f3fffff3f3fffff3f3fffff3f3, 0x0, 0x0, 0x0, 0xffffffffffbebfffffffffe3ffffffffffffffebfbbffffffffffffffffffffffffffff77ffffffffffdd7ffffffffff7dfffffffffffff3dffffff33ffffff33ffffff33ffffff33, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup16 : Array Nat := #[0x0, 0x0, 0xfffffffffffff3efc48fbea3ffffffffffffffffffefb0fffd57d17ffffffffffffffffffff9f1eae73de7fffffffffffffde9f3e57e9f75effffffff33333333ffffffff33333333, 0xfffffffffffff3ffe5fffffffffffffffffffffffffff4fffffffffffffffffffffffffffffbfffeef7ffffffffffffffffdefffff7fbffffffffffffbbbbbbbbffffffffbbbbbbbb, 0x0, 0x97d4abff4cffffffffffffffffffffffffffffffffffffffffffffc7fc7fdfffff1ff49ffffffffffffffffffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffff, 0xffffffffffffffefc5fffebffffffffffffffffffffffffffd7fd57ffffffffffffffffffffff3faff3feffffffffffffffdf9fffffeff7fefffffffff3f3f3f3fffffffff3f3f3f3, 0x0, 0x0, 0x0, 0xffffffffffffffffff8fffe3fffffffffffffffffffffffffffffffffffffffffffffffffffdfdfffffdf7fffffffffffffffffbfffffff7fffffffffff33ff33ffffffffff33ff33, 0xffffffffffffffffffffffffffffffffffffffffffefe1fe0c7fffffffffffffffffffffffffffffffffffffffffffffffcfe33fe376fffffffffffffffffffffffffffff0000ffff, 0x0, 0x0, 0x0]
def kmGroup17 : Array Nat := #[0x0, 0x0, 0x0, 0xffffffffffffffffffffbea3ffffffffffffffffffffffffffd7fd7ffffffffffffffffffffffffff7bde7ffffffffffffffffffffffdf75effffffffffff3333ffffffffffff3333, 0x0, 0xdb7ebfd9ffffff4fffccffffffff6fffdb5ccfffffefffdb8e7ffffffc76fffff9ffffffff3fc5b7bfffffe7ff3fffffffffff2b2bc4fffff5555ffff5555ffff5555ffff5555ffff, 0x0, 0xfffeffdfffffff7ffffcffffffff7ffffbdeffffffffffdfaffffffffef6fffffbffffffff7fffffbfffffefff7fffffffffff7fffc7fffffddddffffddddffffddddffffddddffff, 0x0, 0xffffbff9ffffffcfffffffffffffefffffffcffffffffffffe7fffffff7ffffffdffffffffbfe7fffffffff7ffbfffffffffffbffffcffffff5f5fffff5f5fffff5f5fffff5f5ffff, 0x0, 0x0, 0x0, 0xffffffd9ffffffffffccffffffffffffdf5ccffffffffffffffffffffffffffff9ffffffffffedbfbfffffffff3ffffffffffffb3fcdfffffff55ffffff55ffffff55ffffff55ffff, 0x0]
def kmGroup18 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffffff3ffe89fffab6bfa2ff0fffd57f17fffffffffffffffffffffffffffffffff39e7ffe77dff49fe457c9f79cffffffffffffffff3333333333333333, 0xfffffffffffffffffffffffffff3ffe9fffffffffffff4ffffffffffffffffffffffffffffffffffffffffff7befffefffff6fffff7fbffffffffffffffffffffbbbbbbbbbbbbbbbb, 0x0, 0x0, 0xffffffffffffffffffffffffffffffe9ffffaf7ffabffffffd7ff57ffffffffffffffffffffffffffffffffff9ffffe7fdff59fffffcff7fcfffffffffffffffff3f3f3f3f3f3f3f3, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup19 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffffffffffffffffb6bfbbfffffffd7fd7ffffffffffffffffffffffffffffffffffff7fff77dffffffffffdf79cffffffffffffffffffff3333ffff3333, 0x0, 0xffffffffffffff4fffccffffffffffffffffffffffeffffb8e7fffffffffffffffffffffff3ff5f7bfffffffffffffffffffff3bebd6fffffffffffff5555ffffffffffff5555ffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup20 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffffffffffffffffffeff0fffd57f17fffffffffffffffffffffffffffffffffffffffffffffe9ffe57e9f7deffffffffffffffffffffffff33333333, 0x0, 0x0, 0x0, 0x85c4a29344a27fffffffffffffe22843b087992611ffffffffffffc63c63d18f4918f4954fffffffffffff252924c1e5457ffffffffffffff00000000ffffffff00000000ffffffff, 0x0, 0x0, 0x0, 0x0]
def kmGroup21 : Array Nat := #[0xffffe3ffffffffffffffffffffffffcbffffffffffffffffffffffffffffdfffdffffdfffffffffffffffffdfbffffefffffffffffffffffffafafafafffffffffafafafaffffffff, 0x0, 0x0, 0xfffffe93ffa27fffffffffffffffffffbd979fe7b9fffffffffffffffffffdcf69fffff54fffffffffffffffad3fffff457ffffffffffffffff00ff00ffffffffff00ff00ffffffff, 0x0, 0xffffff9fffe3ffffffffffffffffffffff97ffffffffffffffffffffffffffff7bfffffddfffffffffffffffef7fffffcffffffffffffffffffccffccffffffffffccffccffffffff, 0x0, 0xfffffff3fffe7fffffffffffffffffffffff9ffff9ffffffffffffffffffffffedffffff6ffffffffffffffffdbffffffd7fffffffffffffffff0fff0fffffffffff0fff0ffffffff, 0xfffffffdffffbfffffcffff3ffffffffdfffeffbef3fffffffffffffffffffffffffffffffffeddfffffd7fffffffffffffffffb5ffdfff3dff77ff77ff77ff77ff77ff77ff77ff77, 0xffffffffffffffffffffffffffff6fffdfdccfffffefffff8e7fffffffffffffffffffffffffffffffffffe7ff3fffffffffff3f2be4fffffffffffffffffffff5555ffff5555ffff, 0x0, 0x0, 0x0, 0xffffffffc7e3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bddffffffffffffffffffeffffdffffffffffffffffffffccccffffffffffffccccffffffff, 0x0]
def kmGroup22 : Array Nat := #[0x0, 0xffffffffffffbfffffffffb3fffffffffffffffbffbffffffff7ff7fffffffffffffffffffffffffffffc7fffffffffffffffffffffffff1cffff7777ffff7777ffff7777ffff7777, 0x0, 0x0, 0xffffffffffa27fffffffffffffffffffffffffe7f9fffffffffffffffffffffffffffff54fffffffffffffffffffffff557ffffffffffffffffffff00ffffffffffffff00ffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup23 : Array Nat := #[0x0, 0x0, 0xffffffffffffffefffcfffb3ffffffffffffffffffefffffff77db7ffffffffffffffffffffff5fbffffe7fffffffffffffffffbedfefff5effffffff77777777ffffffff77777777, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xb7d5ffff5fffeaffffffafffffffffffffffffffffffffffffffffc7ffffffffff1ff7fff9ffffffe5fffffffffffffffffffffffffffffff0fff0fff0fff0fffffffffffffffffff, 0x0, 0x0, 0x0, 0x0]
def kmGroup24 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0xea6ff6f5fffff7eecc8ffffffff7feac9fffafffffeeb1fffd7ffffffffff0b7cffffffffff9c16effffffff39fffffffff96be2677cfffff3333ffff3333ffff3333ffff3333ffff, 0xffeff7fffffff7feedfffffffff7feedfffffffffffef5fffffffffffffffab7dffffffffffbfffeffffffff7bfffffffffd6fffff7ffffffbbbbffffbbbbffffbbbbffffbbbbffff, 0x0, 0x0, 0xfffff7f5ffffffefcdffffffffffffadffffaffffffffffffd7fffffffffffffcfffffffffffe37efffffffff9fffffffffd7bfffffcffffff3f3fffff3f3fffff3f3fffff3f3ffff, 0x0, 0x0, 0x0, 0xfffffef5ffffffffff8fffffffffffff9fffaffffffffffffffffffffffffdffeffffffffffdedffffffffffbdfffffffffffffb7ffdfffffff33ffffff33ffffff33ffffff33ffff, 0xffffffffffffffffffffffffffe22fc3bf879927f1ffffffffffffffffffffffffffffffffffffffffffff252927c1e5657ffffffffffffffffffffffffffffff00000000ffffffff]
def kmGroup25 : Array Nat := #[0xffffffffffffffffffffffffffe3ffcbffffffffffffffffffffffffffffffffffffffffffffffffffffff7d7befffeffffffffffffffffffffffffffffffffffaaaaaaaaffffffff, 0xfffffffffffffffffffffffffffe3fffff87ffffffffffffffffffffffffffffffffffffffffffffffffffafef7fd7ffeffffffffffffffffffffffffffffffffccccccccffffffff, 0x0, 0xffffffffffffffffffffffffffffefcbffff9f3ff9fffffffffffffffffffffffffffffffffffffffffffff5f9bfffe5fd7fffffffffffffffffffffffffffffff0f0f0f0ffffffff, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffffffffbf979fe7f9ffffffffffffffffffffffffffffffffffffffffffffffad3fffff657ffffffffffffffffffffffffffffffff00ff00ffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup26 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffff7efcc8fffffffffffffffffffffffefb1fffd7ffffffffffffffffffffffff9f1eefffffffffffffffffffdebf3e77efffffffffffff3333ffffffffffff3333ffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup27 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffeffdfe7f3ffffffffffffffff3ffffbc7fffffffffffffffffffffef7fffffbffffbfdfffffffffffffefff7ed7ffcffffffffffffffffddddddddffffffffddddddddffffffff, 0x0, 0x0]
def kmGroup28 : Array Nat := #[0xa545febf57abe2ffffaaabea9522bfff94a4f9e3ffea48a4c7c7ffc54ffff1537f1537f5f9f97fffe5fd7f3f2fe4927f47cfffe9234791f170f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0x0, 0xfffdffbfd7ebfefffffaebfef5bebffff7a6ffffffffffbce7fffff56fffffff7ffff7fdfdff7ffffdff7fbfeffe977fcfefffffffc7f3ff7cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf, 0xffffffdbfff37fffffffffffffffffffffd7dff7fdfffffffffffffffffffffff9ffffffcfffffffffffffffff3fffffc77ffffffffffffffff55ff55ffffffffff55ff55ffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffebfffabffffffaaffebb73fffff9db4ffe3fffffffffffffffffffffd5f7ffffff5fffd7ffffffd7fffafffffff47fffff93fcffff37ff0fff0fff0fff0fff0fff0fff0fff0f, 0xfffffffffffffffffffffffffff7ffec9fffafffffeff1fffd7fffffffffffffffffffffffffffffffffffff39ffffffffff6bfe677cfffffffffffffffffffff3333ffff3333ffff, 0xffffffbfffebfffffffafffff7bfffffffb6ffffffffffffffffffffffffffff7ffffffdffff7fffffff7fffefffffffcfffffffffcfffff7ffcfffcfffcfffcfffcfffcfffcfffcf, 0xffffffffe6f37ffffffffffffffffffffffffdb7f5ffffffffffffffffffffffffffff9fcffffffffffffffffffef9fdd77ffffffffffffffffff5555ffffffffffff5555ffffffff, 0x0, 0x0, 0x0]
def kmGroup29 : Array Nat := #[0x0, 0xffffffff57abffffffffabebd5bffffffffff9e3ffffffffffc7ffffffffffffffd7f7f5fffffffff5fd7ffffff6bbff57ffffffffffd5f17ffff0f0fffff0f0fffff0f0fffff0f0f, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffabffffffffffebf7bfffffffffffe3fffffffffffffffffffffffffffffff5fffffffffffd7fffffffffff57fffffffffffff37ffffff0fffffff0fffffff0fffffff0f, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup30 : Array Nat := #[0x0, 0x0, 0xffffffffffffe2ffffaaabebf73fffffffffffffffefe8fec7c7fffffffffffffffffffff9f97fffe5fd7fffffffffffffcffff9e35791f57ffffffff0f0f0f0fffffffff0f0f0f0f, 0xffffffffffffe3ffffffffffffffffffffffffffffffecfffffffffffffffffffffffffffbfbffffefffffffffffffffffdfffffff7fbffffffffffffafafafafffffffffafafafaf, 0xfffffffffffffefffffaebfff7bffffffffffffffffffffee7fffffffffffffffffffffffdff7ffffdff7fffffffffffffefffffffd7f3ff7ffffffffcfcfcfcfffffffffcfcfcfcf, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffaaffebf73ffffffffffffffffffffffffffffffffffffffffffffffffd7ffffffd7ffffffffffffffffff9ffdffff77ffffffffff0fff0fffffffffff0fff0f, 0x0, 0x0, 0x0, 0x0]
def kmGroup31 : Array Nat := #[0x0, 0xffcfe7ffffffffffffffffffffe7facfffffffffffffffffffffffeeffffdbbfdfffffffffffffffffffff7d7bfffffffffffffffffffffffaaaaffffffffffffaaaaffffffffffff, 0x0, 0xffffffffffffffffffffabebf7bfffffffffffffffffffffffc7fffffffffffffffffffffffffffff5fd7fffffffffffffffffffffffd5f57ffffffffffff0f0fffffffffffff0f0f, 0xffffa7f3ffffffffffffffffffffedcfffff9fffffffffffffffffffff6fdfffcdfffffffffffffffffffff5f9bfffffffffffffffffffffff0f0fffffffffffff0f0ffffffffffff, 0xfb7ffffdffffffefffcfffffffffffffdfffefffffefffffff7fffffffffffffffffffffffffc5ffffffffffffffffffffffffeb6ffcfffff7777ffff7777ffff7777ffff7777ffff, 0x0, 0x0, 0xfffffe93ffffffffffffffffffffffffbd9f9ffffffffffffffffffffffffddf69ffffffffffffffffffffffad3ffffffffffffffffffffffff00ffffffffffffff00ffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffff2fffffc7ddb7f5ffffffffffffffffffffffffffffffffffffffffffffe7ff3fd1fde77ffffffffffffffffffffffffffffff55555555ffffffff]
def kmGroup32 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffe2bfff9fa4f9e3ffefc8fcc7c7ffffffffffffffffffffffffffffffffff3f2fe7d27f67cfffff236799f9fffffffffffffffff0f0f0f0f0f0f0f0f, 0xffffffffffffffffffffffffffe3ffffffffffffffffecffffffffffffffffffffffffffffffffffffffff7f7fefffffffdfffffff7fbffffffffffffffffffffafafafafafafafaf, 0xfffffffffffffffffffffffffffebfffffa6fffffffffffce7ffffffffffffffffffffffffffffffffffffbfefffd77fefefffffffe7fbfffffffffffffffffffcfcfcfcfcfcfcfcf, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffffffff9fb4ffe3ffffffffffffffffffffffffffffffffffffffffffffffffafffffff67ffffff3feffffbfffffffffffffffffff0fff0fff0fff0f, 0x0, 0x0]
def kmGroup33 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffffffffffffffff9e3ffffffffffc7fffffffffffffffffffffffffffffffffffffff7fbff77ffffffffffddf9fffffffffffffffffffff0f0fffff0f0f, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup34 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffffffffffffffffffefe8fec7c7ffffffffffffffffffffffffffffffffffffffffffffffcfffffe37799fdfffffffffffffffffffffffff0f0f0f0f, 0x0, 0x0, 0x0, 0x0, 0xffe7f3fffffffffffffffffffff3fe6bfffffffffffffffffffffffffffffbbfdfbbfdffffffffffffffffff7befffeffffffffffffffffffbbbbbbbbffffffffbbbbbbbbffffffff, 0x0, 0x0, 0xfffff3f7fdfeffffffffffffffffffebffffbf7ffbffffffffffffffffffffffcffffcff7ffffffffffffffff9ffffe7fdffffffffffffffff3f3f3f3fffffffff3f3f3f3ffffffff]
def kmGroup35 : Array Nat := #[0xfd7ffffff7fbffffffeefbfbfd3fbfffdfe4fdf3ffeffffdc7e7fffffffffffffffffffffffffffffffffffffffc937fc7ffffe92bc7f1f175f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f, 0x0, 0xfffffffff7fbfffffffefbfffdbfbfffffe6fffffffffffde7fffffffffffffffffffffffffffffffffffffffffe977fcfffffffffc7f3ff7dfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdf, 0x0, 0xffffffffffffffffffffffffffe66fcfbf9f9fffffffffffffffffffffffffffffffffffffffffffffffff25293ffffffffffffffffffffffffffffffffffffff0000ffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffbffffffeefffbff3fffffdff4fff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7fffff93fcffff37ff5fff5fff5fff5fff5fff5fff5fff5f, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup36 : Array Nat := #[0x0, 0xfffffffff7fbfffffffffbfbfdbffffffffffdf3ffffffffffe7fffffffffffffffffffffffffffffffffffffffebbffd7fffffffffff5f17ffff5f5fffff5f5fffff5f5fffff5f5f, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup37 : Array Nat := #[0x0, 0x0, 0xffffffffffffffffffeefbfbff3fffffffffffffffefffffc7e7fffffffffffffffffffffffffffffffffffffffffffffffffff9ebd7f1f57ffffffff5f5f5f5fffffffff5f5f5f5f, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup38 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0xaf4dfebfffffe6ffffaaffffffe6ffff95bcffffffeae9aecfffffc74ffff1d37ffffffff9f97fffffffff3f2fffffffffcfffeb2347fffff0f0fffff0f0fffff0f0fffff0f0fffff, 0xffcfffffffffe7ffffffffffffe7fffffffffffffffaedffffffffefdffffbf7fffffffffbfbffffffffff7f7fffffffffdfffffff7ffffffafafffffafafffffafafffffafafffff, 0xfffdffbffffffefffffafffffffefffff7beffffffffffbeeffffff76fffffff7ffffffffdff7fffffffffbfefffffffffefffffffc7fffffcfcfffffcfcfffffcfcfffffcfcfffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffebfffffffffffaaffffffffffff9dbcfffffffffffffffffffffffffddf7ffffffffffd7fffffffffffaffffffffffffffb3fcffffffff0fffffff0fffffff0fffffff0fffff, 0xfffffffffffffffffffffffffff3ffebbfffbb6ffbffffffffffffffffffffffffffffffffffffffffffffff39e7ffe77dfffffffffffffffffffffffffffffff33333333ffffffff]
def kmGroup39 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffffbfffdfe4fdf3ffeffffdc7e7ffffffffffffffffffffffffffffffffffffffffd37fe7ffffff2be7f9f9fffffffffffffffff5f5f5f5f5f5f5f5f, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup40 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffe6ffffaaffffffffffffffffffffffefe9fecffffffffffffffffffffffff9f97fffffffffffffffffffffcffffbe357fffffffffffff0f0fffffffffffff0f0fffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup41 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x83c4a2914ca622480799a62603ffffffffffffffffffffffffffffc1fc1fd07f4907f495492940fea52545fffffffffffffffffffffffffff0000000000000000ffffffffffffffff, 0x0, 0x0, 0x0, 0xffffa3f1fcfe3fcd87fffe3fffffffffffffffffffffffffffffffffff3fdfffcdfffcdf6fafe3feff37cfffffffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff, 0xffffe3ffffffffffa7ffffffffffffffffffffffffffffffffffffffffffdfffdffffdffffeffffeff7fffffffffffffffffffffffffffffffafafafafafafafaffffffffffffffff, 0x0, 0x0, 0x0, 0x0]
def kmGroup42 : Array Nat := #[0xe767feff7fbff3ffffafbfebfff3ffff9ffffbebffee78ffffd7fffffffff1f7ff1f7ff7fff9ffffe7fdffff3fe7ffff7fffffeb677f9ff1f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f, 0xffe7fffffffff3fffffffffffff3fffffffffffffffe7cfffffffffffffffbf7ffbf7ffffffbffffefffffff7fefffffffffffffff7fbffffbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbf, 0xfffffff1fffe3fffffffffffffffffffffffffffffffffffffffffffffffffffedffffff6fffefffffffdfffffffffffffffffffffffffffffff0fff0fff0fff0ffffffffffffffff, 0x0, 0x0, 0x0, 0xffffffff4ca63fffffffa627d3ffffffffffffffffffffffffffffffffffffffffd7f6954ffffffff5a545fffffffffffffffffffffffffffffff0000ffff0000ffffffffffffffff, 0x0, 0xfffffeffffbfffffffafffebffffffff9fffffebfffffffffffffffffffffdfffffffff7fffdfffffffdffffbfffffff7ffffffb7ffffff3fff3fff3fff3fff3fff3fff3fff3fff3f, 0xffffffffffffffffffffffffffe6ffff9fbcffffffefe9fecfffffffffffffffffffffffffffffffffffff3f2fffffffffcfffff2367fffffffffffffffffffff0f0fffff0f0fffff, 0xfffffffffcfe3ffffffffe3ffffffffffffffffffffffffffffffffffffffffffffffedf6fffffffffb7cfffffffffffffffffffffffffffffffff0f0fffff0f0ffffffffffffffff, 0x0, 0x0, 0x0, 0xffffffffffa63fffffffffe7f3fffffffffffffffffffffffffffffffffffffffffffff54ffffffffffd55fffffffffffffffffffffffffffffffff00ffffff00ffffffffffffffff]
def kmGroup43 : Array Nat := #[0x0, 0xffffffff7fbfffffffffbfebfffffffffffffbebffffffffffd7ffffffffffffffdffff7fffffffff7fdfffffff7ffff7fffffffffffdff1fffff3f3fffff3f3fffff3f3fffff3f3f, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffe24f8799a627e3fffffffffffffffffffffffffffffffffffffffffffffff92970fea52565fffffffffffffffffffffffffffffffffff00000000ffffffffffffffff, 0xffffffffffffe3ffa7fffffffffffffffffffffffffffffffffffffffffffffffffffffffbebfffeef7ffffffffffffffffffffffffffffffffffffffaaaaaaaaffffffffffffffff, 0x0, 0x0, 0xffffffffffffffcf87fffe3fffffffffffffffffffffffffffffffffffffffffffffffffffaff3feff37efffffffffffffffffffffffffffffffffffff0f0f0f0ffffffffffffffff, 0x0, 0x0, 0x0]
def kmGroup44 : Array Nat := #[0xffffffffffffffffff99ffe7e3fffffffffffffffffffffffffffffffffffffffffffffffffd7cffbffd75fffffffffffffffffffffffffffffffffffff00ff00ffffffffffffffff, 0x0, 0xfffffffffffff3ffffafbfebffffffffffffffffffeff8ffffd7fffffffffffffffffffffff9ffffe7fdfffffffffffffffffffbe77f9ff5fffffffff3f3f3f3fffffffff3f3f3f3f, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffa627f3fffffffffffffffffffffffffffffffffffffffffffffffffffffff5a565fffffffffffffffffffffffffffffffffffffff0000ffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup45 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup46 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffffff3ffff9ffffbebffeff8ffffd7ffffffffffffffffffffffffffffffffffff3fe7ffff7fffffff677f9ff9fffffffffffffffff3f3f3f3f3f3f3f3f, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup47 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup48 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffbff9feff3fcfffffff3fffffffffffffffffffffffffffffffffff7ffffffdffffdfefbfe7fffff7cfffffffffffffffffffffffffffff5f5f5f5f5f5f5f5ffffffffffffffff, 0xa5c5febf57abffffffffffffffe2bfffb4a7f9e7ffffffffffffffc77ffff1df7f1df7f5ffffffffffffff3f2fe4d3ff47fffffffffffffff0f0f0f0fffffffff0f0f0f0fffffffff, 0xffc7ffffffffffffffffffffffe3ffffffffffffffffffffffffffeffffffbffffbfffffffffffffffffff7f7feffffffffffffffffffffffafafafafffffffffafafafafffffffff, 0xfffdffbfd7ebfffffffffffffffebffff7a7fffffffffffffffffff77fffffff7ffff7fdffffffffffffffbfeffed7ffcffffffffffffffffcfcfcfcfffffffffcfcfcfcfffffffff, 0xffffffd9fff73fffffddfff7ebfffffffffffffffffffffffffffffffffffffff9ffffffcfffecffbfffd5fffffffffffffffffffffffffffff55ff55ff55ff55ffffffffffffffff, 0x0]
def kmGroup49 : Array Nat := #[0xff7fffffffffffffffeffffbffffffffdffffffbffeffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffeb6ffffff1f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f, 0x0, 0x0, 0xfffffebfffabffffffffffffffffffffbdb7ffe7fffffffffffffffffffffddf7ffffff5ffffffffffffffffafffffff47fffffffffffffffff0fff0fffffffffff0fff0fffffffff, 0x0, 0x0, 0xffffffffeef73ffffffff737fbffffffffffffffffffffffffffffffffffffffffffff9fcfffffffffe7c5fffffffffffffffffffffffffffffff5555ffff5555ffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xffffffff57abfffffffffffffffffffffffff9e7ffffffffffffffffffffffffffdff7f5fffffffffffffffffff6fbff57fffffffffffffffffff0f0fffffffffffff0f0fffffffff, 0x0, 0x0, 0x0]
def kmGroup50 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffff4fffddf737ebffffffffffffffffffffffffffffffffffffffffffffffff3ff4ffbfe7e5fffffffffffffffffffffffffffffffffff55555555ffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup51 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8bcca691ffffe6488f99ffffffffffffffffffffffffffffffffffc3fc3fd0ff49fffffff92941febffffffffffffffffffffffffffffffff0000ffff0000ffffffffffffffffffff, 0x0, 0x0, 0x0, 0xffffa7f1ffffffcd8fffffffffffffffffffffffffffffffffffffffff3fdfffcdffffffffafe3feffffffffffffffffffffffffffffffffff0f0fffff0f0ffffffffffffffffffff]
def kmGroup52 : Array Nat := #[0x0, 0x0, 0x0, 0xfffffe91ffffffffff99fffffffffffffffffffffffffffffffffffffffffdff69fffffffffd6dffbffffffffffffffffffffffffffffffffff00ffffff00ffffffffffffffffffff, 0x0, 0xef6ffefffffff7ffffaffffffff7ffff9fffffffffeef9fffffffffffffff1f7fffffffffff9ffffffffffff3fffffffffffffeb677ffffff3f3fffff3f3fffff3f3fffff3f3fffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffe2bfffbfa7f9e7ffffffffffffffffffffffffffffffffffffffffffffff3f2fe7d3ff67fffffffffffffffffffffffffffffff0f0f0f0fffffffff]
def kmGroup53 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffe64f8f99fffffffffffffffffffffffffffffffffffffffffffffffffffff92971febffffffffffffffffffffffffffffffffffffffff0000ffffffffffffffffffff, 0x0, 0x0]
def kmGroup54 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup55 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0xe3e7f2f57dbeb3ee479fbea7fffffffffffffffffffffffffffffffffffff0ffcf0ffcf77ff9c1fee73dc7fffffffffffffffffffffffffff3333333333333333ffffffffffffffff, 0x0, 0x0, 0x0, 0xfffff3f5fdfebfefc7fffebfffffffffffffffffffffffffffffffffffffffffcffffcff7fffe3feff3fcfffffffffffffffffffffffffffff3f3f3f3f3f3f3f3ffffffffffffffff, 0xfdfffffff7fbffffffffffffffffbfffffe7fdf7fffffffffffffffffffffffffffffffffffffffffffffffffffcd3ffc7fffffffffffffff5f5f5f5fffffffff5f5f5f5fffffffff, 0x0, 0x0, 0xfffffef5ffbebfffff9fffe7fffffffffffffffffffffffffffffffffffffdffeffffff77ffdedfffffdd7fffffffffffffffffffffffffffff33ff33ff33ff33ffffffffffffffff, 0x0]
def kmGroup56 : Array Nat := #[0x94d4abff44ffea5931ffa27fffea2951fffff93ffff9469434cca4c2c42c5fffff0b149ff92fffffe527ff25ffe44a25ffc9613fffff915ff00ff00ff00ff00ff00ff00ff00ff00ff, 0xffd7ebffffffebfb35ffffffffebfb59fffffffffffb66ffffffffeadfffdfffffab7dfffbefffffef7fff7dffefffefffdd6fffffffbffffaaffaaffaaffaaffaaffaaffaaffaaff, 0x0, 0x0, 0xffffabfffcffffddb5fffe7fffffedd9ffffff3ffffffffffcfef4ffff2f5ffffffffcdfffafffffff37fff5ffffffe5fffd79bfffffff5fff0fff0fff0fff0fff0fff0fff0fff0ff, 0xffffebffffffffffb5ffffffffffffd9ffffffffffffffffffffffffffffdffffffffdffffefffffff7ffffdffffffeffffd7fffffffffffffafffafffafffafffafffafffafffaff, 0xffffffff7dbebfffffffbea7ffffffffffffffffffffffffffffffffffffffffffdffef77ffffffff7bdc7fffffffffffffffffffffffffffffff3333ffff3333ffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup57 : Array Nat := #[0x0, 0x0, 0x0, 0xffffffffc7ffffffffffe3fffffffffffffffffffffffffffffffffffffffffffffff7bffffffffffdeffffffffefffffffffffffffff7fffffffccffffffccffffffccffffffccff, 0x0, 0x0, 0x0, 0xfffffffffffff3efc79fbea7fffffffffffffffffffffffffffffffffffffffffffffffffff9f1fee73de7fffffffffffffffffffffffffffffffffff33333333ffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup58 : Array Nat := #[0x0, 0x0, 0xffffffffffffea5fb5ffa27fffffffffffffffffffffe6fe34cff4fffffffffffffffffff92fffffe527ffffffffffffffcde13fffff915ffffffffff00ff00ffffffffff00ff00ff, 0xffffffffffffebffb5ffffffffffffffffffffffffffe6fffffffffffffffffffffffffffbefffffef7fffffffffffffffddefffffffbffffffffffffaaffaaffffffffffaaffaaff, 0xfffffffffffffe7fffffe3fffffffffffffffffffffffffeb7fffffffffffffffffffffffd7ffffffdefffffffffffffffefff7ffffff3fffffffffffccffccffffffffffccffccff, 0x0, 0xffffffffffffffdfb5fffe7ffffffffffffffffffffffffffcfff4ffffffffffffffffffffafffffff37fffffffffffffffdf9bfffffff5fffffffffff0fff0fffffffffff0fff0ff, 0x0, 0x0, 0x0, 0xdbfebfd9ffffff4fffddfffffffffffffffffffffffffffffffffffffc7ffffff9ffffffff3fc5ffbffffffffffffffffffffffffffffffff5555ffff5555ffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0]
def kmGroup59 : Array Nat := #[0xafcdfebfffffffffffffffffffe6ffffb5bfffffffffffffffffffc77ffff1df7fffffffffffffffffffff3f2ffffffffffffffffffffffff0f0fffffffffffff0f0fffffffffffff, 0x0, 0x0, 0xffffffffffffffffffffa27fffffffffffffffffffffffffffcffcfffffffffffffffffffffffffff5a7ffffffffffffffffffffffffd55ffffffffffffff00ffffffffffffff00ff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup60 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffea2fd1fffff93fffffc6fc34cfe4ffffffffffffffffffffffffffffffff25ffe7ca25ffcf613fffff995ffffffffffffffffff00ff00ff00ff00ff, 0xffffffffffffffffffffffffffebffd9ffffffffffffe6ffffffffffffffffffffffffffffffffffffffff7dffefffefffdf6fffffffbffffffffffffffffffffaaffaaffaaffaaff, 0xfffffffffffffffffffffffffffe3ffffffffffffffffffcb7ffffffffffffffffffffffffffffffffffffafffffdf7fffefff7ffffffbfffffffffffffffffffccffccffccffccff, 0x0, 0xffffffffffffffffffffffffffffefd9ffffff3ffffffffffcfff4fffffffffffffffffffffffffffffffff5ffffffe5ffff79bfffffff5fffffffffffffffffff0fff0fff0fff0ff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup61 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup62 : Array Nat := #[0x87c4a2934ca67fffffffffffffffffffffffffffffffffffffffffc7fc7fd1ff491ff4954ffffffffffffffffffffffffffffffffffffffff00000000ffffffffffffffffffffffff, 0xffc7e3ffffffffffffffffffffffffffffffffffffffffffffffffefffffdbffdfbffdfffffffffffffffffffffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffff, 0xfffcff9fcfe7fffffffffffffffffffffffffffffffffffffffffff7feffffff7bfff7bddffffffffffffffffffffffffffffffffffffffffccccccccffffffffffffffffffffffff, 0x0, 0xffffa3f3fcfe7fffffffffffffffffffffffffffffffffffffffffffff7fdfffcdfffcdf6fffffffffffffffffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffff, 0xfbfffffdffffbfefffdfffb7ffffffffffffffffffffffffffffffffffffffffffffffffffffc5ffffffc7fffffffffffffffffffffffffff7777777777777777ffffffffffffffff, 0xffffffffffffffffffffffffffffffffffffffffffffe6fe34cff4ffffffffffffffffffffffffffffffffffffffffffffcfe13fffff995ffffffffffffffffffffffffff00ff00ff, 0x0, 0xfffffe93ffa67ffffffffffffffffffffffffffffffffffffffffffffffffdff69fffff54ffffffffffffffffffffffffffffffffffffffffff00ff00ffffffffffffffffffffffff, 0x0, 0xe7e7feff7fbffffffffffffffff3ffffbffffbeffffffffffffffffffffff1ffff1ffff7ffffffffffffffff3fe7ffff7ffffffffffffffff3f3f3f3fffffffff3f3f3f3fffffffff, 0x0, 0x0, 0x0, 0x0]
def kmGroup63 : Array Nat := #[0x0, 0xffffffff4ca67fffffffffffffffffffffffffffffffffffffffffffffffffffffdff6954ffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffffffffffffffff, 0xfffeffffe7ffff7ffffff3ffffff3fffffffffffffffffddb7fffffffefeffffffffffbfff7fffffffefffeffffedf7fffffff7ffffff3fffddffddffddffddffddffddffddffddff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup64 : Array Nat := #[0x0, 0xffffffffe6fffffffffff37ffffffffffffffdbfffffffffffefeeffffffffffffffff9fffffffffffe7fffffffefbbdfffffffffffff5dffffff55ffffff55ffffff55ffffff55ff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup65 : Array Nat := #[0x0, 0x0, 0xffffffffffffff5ffffff37fffffffffffffffffffffffffb6effeffffffffffffffffffff3fffffffe7ffffffffffffffffff3ffffff1dffffffffff55ff55ffffffffff55ff55ff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xebeff6f5fffff7eecf9ffffffffffffffffffffffffffffffffffffffffff0ffcffffffffff9c1fefffffffffffffffffffffffffffffffff3333ffff3333ffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0]
def kmGroup66 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x9edcafffffffee59bdffffffffee69ddfffffffffff9e79e3cffffc2cc2cdffffffffffff92fffffffffff25ffffffffffc9633ffffffffff00ffffff00ffffff00ffffff00ffffff, 0xffdfefffffffeffbbdffffffffeffbddfffffffffffbe7ffffffffeadfffdffffffffffffbefffffffffff7dffffffffffdd6ffffffffffffaaffffffaaffffffaaffffffaaffffff, 0x0, 0x0, 0xffffafffffffffddbdffffffffffedddfffffffffffffffffcffffffff2fdfffffffffffffaffffffffffff5fffffffffffd7bbfffffffffff0fffffff0fffffff0fffffff0ffffff, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup67 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffff2ffffffffdbffffffffdb6efeeffffffffffffffffffffffffffffffffe7ffffdb3dffffff3ffffff9dffffffffffffffffff55ff55ff55ff55ff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup68 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffee5fbdffffffffffffffffffffffffffe7fe3cfffffffffffffffffffffff92fffffffffffffffffffffffcde33ffffffffffffffffff00ffffffffffffff00ffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup69 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffc7ffffffffe3ffffffffffffffffffffffffffffffffffffffffeffffffbffffbffffffbfbffffeffffffffffffffffffffffffffffffffafafafafafafafafffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup70 : Array Nat := #[0xf6f7fbff7dfffbff75ffbefffffbff79fffffb7fffff76fffddfb5ffffffffffff0b5cffffffffffe73fffffffe7ffe7fff969ffffff9f7ff33ff33ff33ff33ff33ff33ff33ff33ff, 0xfff7fbfffffffbff75fffffffffbff79ffffffffffff76ffffffffffffffffffffab7dffffffffffef7fffffffefffeffffd6fffffffbffffbbffbbffbbffbbffbbffbbffbbffbbff, 0x0, 0x0, 0xfffffbfffdfffffff5fffefffffffff9ffffff7ffffffffffdfff5fffffffffffffffcffffffffffff3fffffffffffe7fffd79ffffffff7fff3fff3fff3fff3fff3fff3fff3fff3ff, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffee6fddffffffffffffe7fe3cffffffffffffffffffffffffffffffffffff25ffffffffffcf633ffffffffffffffffffffffffff00ffffff00ffffff, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup71 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffe2ffffbbafeff7fffffffffffffffffffffffffffffffffffffffffffffff9f97fffe5fd7ffffffffffffffffffffffffffffffffffff0f0f0f0fffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup72 : Array Nat := #[0x0, 0x0, 0xfffffffffffffbfff5ffbefffffffffffffffffffffff6fffddff5ffffffffffffffffffffffffffe73ffffffffffffffffde9ffffff9f7ffffffffff33ff33ffffffffff33ff33ff, 0x0, 0x0, 0x8fcca693ffffffffffffffffffffffffffffffffffffffffffffffc7fc7fd1ff49fffffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup73 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0xdffebfffffffff5fffffffffffff6fffffffffffffffffdfbefffffffc7effffffffffffff3fffffffffffe7ffffffffffffff3ffffffffff55ffffff55ffffff55ffffff55ffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup74 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffffffbfff9fffffb7ffffff6fffddff5ffffffffffffffffffffffffffffffffffffe7ffe7ffff69ffffff9f7ffffffffffffffffff33ff33ff33ff33ff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup75 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup76 : Array Nat := #[0xe7e7f2f77dbefffffffffffffffffffffffffffffffffffffffffffffffff1ffcf1ffcf77ffffffffffffffffffffffffffffffffffffffff33333333ffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x95d4abff44ffffffffffffffffea2953fffff93fffffffffffffffc6fc6fdfffff1bf49fffffffffffffff25ffe4cbe5fffffffffffffffff00ff00ffffffffff00ff00ffffffffff, 0xffd7ebffffffffffffffffffffebfb5bffffffffffffffffffffffeeffffdfffffbbfdffffffffffffffff7dffefffeffffffffffffffffffaaffaaffffffffffaaffaaffffffffff, 0xfffcffffc7fffffffffffffffffe3ffffffffffffffffffffffffff7fefffffffffff7bfffffffffffffffaffffedffffffffffffffffffffccffccffffffffffccffccffffffffff, 0x0, 0x0]
def kmGroup77 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff44fffffffffffffffffffffffffff93fffffffffffffffffffffffffffdff69ffffffffffffffffffff6fbf5fffffffffffffffffffff00ffffffffffffff00ffffffffff, 0x0, 0x0, 0x0]
def kmGroup78 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup79 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xafcdfebfffffe6ffffbbffffffffffffffffffffffffffffffffffc7fffff1ff7ffffffff9f97ffffffffffffffffffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0]
def kmGroup80 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0xfefffffffffffffffdfffffffffffffdfffffffffffff7fffdfffffffffffffffffffffffffffffffffffffffffffffffff96bfffffffffff33ffffff33ffffff33ffffff33ffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffea2fd3fffff93fffffffffffffffffffffffffffffffffffffffffffffff25ffe7cbe5fffffffffffffffffffffffffffffffff00ff00ffffffffff]
def kmGroup81 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup82 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup83 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0xe7e7feff7fbff3ffffbfbfeffffffffffffffffffffffffffffffffffffff1ffff1ffff7fff9ffffe7fdfffffffffffffffffffffffffffff3f3f3f3f3f3f3f3fffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xddfebfffe6ffffffffffffffffff2ffffffffdbffffffffffffffffffc7fffffffffff9fffffffffffffffe7fffcdbfdfffffffffffffffff55ff55ffffffffff55ff55ffffffffff, 0x0, 0x0, 0x0, 0x0]
def kmGroup84 : Array Nat := #[0x0, 0xffd7ffffffffebffffffffffffebfffffffffffffffb6effffffffefdfffffffffbf7ffffbffffffefffff7fffefffffffdfffffffffbffffafffafffafffafffafffafffafffafff, 0xfffdffffd7fffeffffffebfffffebfffffffffffffffffbcf7fffff7effffffffffff7fffdfffffffdffffbffffedf7fffeffffffffff3fffcfffcfffcfffcfffcfffcfffcfffcfff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup85 : Array Nat := #[0x0, 0xffffffff57ffffffffffabfffffffffffffff9ffffffffffffcfffffffffffffffdff7fffffffffff5fffffffff6fbffffffffffffffd5fffffff0fffffff0fffffff0fffffff0fff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup86 : Array Nat := #[0x0, 0x0, 0xffffffffffffeaffffffabffffffffffffffffffffffeefef7cffffffffffffffffffffff9ffffffe5ffffffffffffffffcfffffffff91fffffffffff0fff0fffffffffff0fff0fff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup87 : Array Nat := #[0x9fdcafffffffffffffffffffffee69dfffffffffffffffffffffffc6fc6fdfffffffffffffffffffffffff25fffffffffffffffffffffffff00ffffffffffffff00ffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup88 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0xffffffffffffffffffffffffffeabffffffff9ffffffcefcf7cfffffffffffffffffffffffffffffffffff3fffe7da7fffcfffffffff99fffffffffffffffffff0fff0fff0fff0fff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup89 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup90 : Array Nat := #[0xa7c5febf5fafffffffffffffffffffffffffffffffffffffffffffc7fffff1ff7f1ff7f5fffffffffffffffffffffffffffffffffffffffff0f0f0f0fffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup91 : Array Nat := #[0xfdfffffff7fffffffffffbffffffbffffffffdfffffffffdf7effffffffffffffffffffffffffffffffffffffffcdb7ffffffffffffff1fff5fff5fff5fff5fff5fff5fff5fff5fff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup92 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup93 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup94 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0xbfddffffffffeeffffffffffffeefffffffffffffffbefbeffffffc7cffffffffffffffff9ffffffffffff3fffffffffffcffffffffffffff0fffffff0fffffff0fffffff0fffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup95 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup96 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup97 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffcffffcffffe7fffffe7fffffffffffffffffffffffffffffffff7fefffffffffff7bffd7ffffffdeffffffffffffffffffffffffffffffccffccffccffccffffffffffffffffff, 0x0, 0xffffabfffcffffddb7fffe7fffffffffffffffffffffffffffffffffff3fdffffffffcdfffafffffff37ffffffffffffffffffffffffffffff0fff0fff0fff0ffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup98 : Array Nat := #[0xf7f7ffff7ffffbffffffbffffffbfffffffffbffffff7effffdfffffffffffffff1f7fffffffffffe7ffffffffe7ffffffffffffffff9ffff3fff3fff3fff3fff3fff3fff3fff3fff, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff4cffffffffffa67fffffffffffffffffffffffffffffffffffffffffffdff69ffffffffff5a7fffffffffffffffffffffffffffffffff00ffffff00ffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup99 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffea5fb7ffa67ffffffffffffffffffffffffffffffffffffffffffffffffff92fffffe527fffffffffffffffffffffffffffffffffffff00ff00ffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup100 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup101 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmAll : Array (Array Nat) := #[kmGroup0, kmGroup1, kmGroup2, kmGroup3, kmGroup4, kmGroup5, kmGroup6, kmGroup7, kmGroup8, kmGroup9, kmGroup10, kmGroup11, kmGroup12, kmGroup13, kmGroup14, kmGroup15, kmGroup16, kmGroup17, kmGroup18, kmGroup19, kmGroup20, kmGroup21, kmGroup22, kmGroup23, kmGroup24, kmGroup25, kmGroup26, kmGroup27, kmGroup28, kmGroup29, kmGroup30, kmGroup31, kmGroup32, kmGroup33, kmGroup34, kmGroup35, kmGroup36, kmGroup37, kmGroup38, kmGroup39, kmGroup40, kmGroup41, kmGroup42, kmGroup43, kmGroup44, kmGroup45, kmGroup46, kmGroup47, kmGroup48, kmGroup49, kmGroup50, kmGroup51, kmGroup52, kmGroup53, kmGroup54, kmGroup55, kmGroup56, kmGroup57, kmGroup58, kmGroup59, kmGroup60, kmGroup61, kmGroup62, kmGroup63, kmGroup64, kmGroup65, kmGroup66, kmGroup67, kmGroup68, kmGroup69, kmGroup70, kmGroup71, kmGroup72, kmGroup73, kmGroup74, kmGroup75, kmGroup76, kmGroup77, kmGroup78, kmGroup79, kmGroup80, kmGroup81, kmGroup82, kmGroup83, kmGroup84, kmGroup85, kmGroup86, kmGroup87, kmGroup88, kmGroup89, kmGroup90, kmGroup91, kmGroup92, kmGroup93, kmGroup94, kmGroup95, kmGroup96, kmGroup97, kmGroup98, kmGroup99, kmGroup100, kmGroup101]
def kz (Z : Nat) : Nat := let h := (Z % 128 + 105*(Z / 128)) % 1525; (kmAll[h/15]?.getD #[])[h%15]?.getD 0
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
def MM : ℕ := 57
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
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
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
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
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hlgt hmW hyk ?_ ?_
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
      have : Std.Symm (fun u w : V_meta_97132__k14.X => hb p.1 (u.s + w.s) = true → (h u w = false ∨ h w u = false)) :=
        ⟨fun u w h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
      exact (hpw.imp (S := fun u w => hb p.1 (u.s + w.s) = true → (h u w = false ∨ h w u = false)) fun h e => Or.inl (h e)).forall
        (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr)
        (fun e => hbi.1 (by rw [← hax, ← hcy]; exact congrArg V_meta_97132__k14.X.s e)) (by change hb p.1 (wa.s + wc.s) = true; rw [hax, hcy]; exact hpb)) (or_false' X (un2 p hpM)).1
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl l P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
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
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, (NoShort.of_sol fun q' hq' => Nat.find_min hex (by omega)).mono hCS⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (lz Z) (PZ Q) (mz Z) (rawL E)
  set v := (avl (lz Z) (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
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
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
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
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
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
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  have hmax0 : max0 v = 0 := max0_zero fun w hw => by obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); simp [mkW, mkWC]
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod hmax0 (by omega) hl ?_
  intro q u _ hq _ hs
  rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.sol.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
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
lemma appS {T : List (ℕ × ℕ)} {Z K : ℕ} {A B : List (ℕ × ℕ × ℕ)} (ha : A.all (okS T Z K) = true) (hb : B.all (okS T Z K) = true) : (A ++ B).all (okS T Z K) = true := by
  rw [List.all_append, ha, hb]; rfl
def cut0 : List (ℕ × ℕ) := []
lemma bounds0 : ∀ e ∈ cut0, Imp [] e.1 e.2 := by simp [cut0]
def face1part0 : List (ℕ × ℕ) := [(26,3), (28,3), (37,4), (42,3), (50,3), (52,3), (56,3), (69,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part0Test : face1part0.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part0Bound : ∀ e ∈ face1part0, Imp [] e.1 e.2 := okAll face1part0Test bounds0
def face1part1 : List (ℕ × ℕ) := [(74,4), (76,3), (84,4), (88,3), (97,4), (98,4), (100,3), (112,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part1Test : face1part1.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part1Bound : ∀ e ∈ face1part1, Imp [] e.1 e.2 := okAll face1part1Test bounds0
def face1part2 : List (ℕ × ℕ) := [(138,4), (140,2), (148,3), (152,4), (162,4), (168,2), (176,4), (194,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part2Test : face1part2.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part2Bound : ∀ e ∈ face1part2, Imp [] e.1 e.2 := okAll face1part2Test bounds0
def face1part3 : List (ℕ × ℕ) := [(196,3), (200,4), (208,3), (224,4), (261,4), (268,2), (276,3), (280,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part3Test : face1part3.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part3Bound : ∀ e ∈ face1part3, Imp [] e.1 e.2 := okAll face1part3Test bounds0
def face1part4 : List (ℕ × ℕ) := [(289,4), (292,4), (296,3), (304,4), (321,4), (324,6), (336,3), (352,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part4Test : face1part4.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part4Bound : ∀ e ∈ face1part4, Imp [] e.1 e.2 := okAll face1part4Test bounds0
def face1part5 : List (ℕ × ℕ) := [(392,3), (400,4), (416,3), (522,4), (536,4), (545,3), (546,4), (552,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part5Test : face1part5.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part5Bound : ∀ e ∈ face1part5, Imp [] e.1 e.2 := okAll face1part5Test bounds0
def face1part6 : List (ℕ × ℕ) := [(560,4), (577,3), (578,4), (584,4), (592,4), (608,6), (642,4), (648,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part6Test : face1part6.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part6Bound : ∀ e ∈ face1part6, Imp [] e.1 e.2 := okAll face1part6Test bounds0
def face1part7 : List (ℕ × ℕ) := [(656,4), (672,4), (704,4), (769,2), (776,3), (784,4), (800,5), (832,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part7Test : face1part7.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part7Bound : ∀ e ∈ face1part7, Imp [] e.1 e.2 := okAll face1part7Test bounds0
def face1part8 : List (ℕ × ℕ) := [(896,3), (1029,4), (1042,3), (1057,4), (1058,4), (1060,4), (1072,4), (1089,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part8Test : face1part8.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part8Bound : ∀ e ∈ face1part8, Imp [] e.1 e.2 := okAll face1part8Test bounds0
def face1part9 : List (ℕ × ℕ) := [(1090,3), (1092,4), (1120,6), (1154,3), (1168,3), (1184,4), (1216,3), (1281,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part9Test : face1part9.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part9Bound : ∀ e ∈ face1part9, Imp [] e.1 e.2 := okAll face1part9Test bounds0
def face1part10 : List (ℕ × ℕ) := [(1284,4), (1312,4), (1344,4), (1537,2), (1538,3), (1552,3), (1568,6), (1600,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part10Test : face1part10.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part10Bound : ∀ e ∈ face1part10, Imp [] e.1 e.2 := okAll face1part10Test bounds0
def face1part11 : List (ℕ × ℕ) := [(1664,3), (1792,2), (2053,4), (2058,4), (2060,3), (2081,4), (2082,4), (2084,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part11Test : face1part11.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part11Bound : ∀ e ∈ face1part11, Imp [] e.1 e.2 := okAll face1part11Test bounds0
def face1part12 : List (ℕ × ℕ) := [(2088,3), (2113,4), (2114,4), (2116,6), (2120,4), (2144,6), (2178,4), (2180,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part12Test : face1part12.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part12Bound : ∀ e ∈ face1part12, Imp [] e.1 e.2 := okAll face1part12Test bounds0
def face1part13 : List (ℕ × ℕ) := [(2184,5), (2208,5), (2240,4), (2305,4), (2308,6), (2312,4), (2336,7), (2368,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part13Test : face1part13.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part13Bound : ∀ e ∈ face1part13, Imp [] e.1 e.2 := okAll face1part13Test bounds0
def face1part14 : List (ℕ × ℕ) := [(2432,4), (2561,2), (2562,4), (2568,3), (2592,5), (2624,5), (2816,4), (3073,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part14Test : face1part14.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part14Bound : ∀ e ∈ face1part14, Imp [] e.1 e.2 := okAll face1part14Test bounds0
def face1part15 : List (ℕ × ℕ) := [(3076,4), (3104,6), (3136,6), (3200,2), (3328,4), (3584,2), (4101,3), (4106,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part15Test : face1part15.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part15Bound : ∀ e ∈ face1part15, Imp [] e.1 e.2 := okAll face1part15Test bounds0
def face1part16 : List (ℕ × ℕ) := [(4108,2), (4114,3), (4120,4), (4161,3), (4162,3), (4164,4), (4168,4), (4226,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part16Test : face1part16.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part16Bound : ∀ e ∈ face1part16, Imp [] e.1 e.2 := okAll face1part16Test bounds0
def face1part17 : List (ℕ × ℕ) := [(4232,4), (4240,3), (4288,3), (4353,2), (4356,3), (4416,3), (4609,3), (4610,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part17Test : face1part17.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part17Bound : ∀ e ∈ face1part17, Imp [] e.1 e.2 := okAll face1part17Test bounds0
def face1part18 : List (ℕ × ℕ) := [(4616,4), (4624,3), (4672,6), (4736,3), (4864,3), (5121,2), (5122,4), (5136,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part18Test : face1part18.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part18Bound : ∀ e ∈ face1part18, Imp [] e.1 e.2 := okAll face1part18Test bounds0
def face1part19 : List (ℕ × ℕ) := [(5184,6), (5248,4), (5632,6), (6145,2), (6148,3), (6152,3), (6208,5), (6656,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part19Test : face1part19.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part19Bound : ∀ e ∈ face1part19, Imp [] e.1 e.2 := okAll face1part19Test bounds0
def face1part20 : List (ℕ × ℕ) := [(7168,3), (8197,3), (8204,3), (8212,4), (8216,4), (8225,3), (8228,4), (8232,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part20Test : face1part20.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part20Bound : ∀ e ∈ face1part20, Imp [] e.1 e.2 := okAll face1part20Test bounds0
def face1part21 : List (ℕ × ℕ) := [(8240,4), (8324,3), (8328,3), (8336,4), (8352,3), (8452,5), (8456,3), (8464,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part21Test : face1part21.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part21Bound : ∀ e ∈ face1part21, Imp [] e.1 e.2 := okAll face1part21Test bounds0
def face1part22 : List (ℕ × ℕ) := [(8480,5), (8576,3), (8705,3), (8736,4), (8960,3), (9218,2), (9220,3), (9232,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part22Test : face1part22.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part22Bound : ∀ e ∈ face1part22, Imp [] e.1 e.2 := okAll face1part22Test bounds0
def face1part23 : List (ℕ × ℕ) := [(9248,5), (9728,3), (10244,4), (10248,4), (10272,4), (10368,4), (10496,4), (10752,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part23Test : face1part23.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part23Bound : ∀ e ∈ face1part23, Imp [] e.1 e.2 := okAll face1part23Test bounds0
def face1part24 : List (ℕ × ℕ) := [(11264,3), (12289,3), (12290,2), (12292,4), (12296,3), (12304,3), (12544,3), (12800,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part24Test : face1part24.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part24Bound : ∀ e ∈ face1part24, Imp [] e.1 e.2 := okAll face1part24Test bounds0
def face1part25 : List (ℕ × ℕ) := [(13312,5), (14336,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part25Test : face1part25.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part25Bound : ∀ e ∈ face1part25, Imp [] e.1 e.2 := okAll face1part25Test bounds0
def cut1 := (face1part0 ++ (face1part1 ++ (face1part2 ++ (face1part3 ++ (face1part4 ++ (face1part5 ++ (face1part6 ++ (face1part7 ++ (face1part8 ++ (face1part9 ++ (face1part10 ++ (face1part11 ++ (face1part12 ++ (face1part13 ++ (face1part14 ++ (face1part15 ++ (face1part16 ++ (face1part17 ++ (face1part18 ++ (face1part19 ++ (face1part20 ++ (face1part21 ++ (face1part22 ++ (face1part23 ++ (face1part24 ++ (face1part25)))))))))))))))))))))))))) ++ cut0
lemma bounds1 : ∀ e ∈ cut1, Imp [] e.1 e.2 := apI (apI face1part0Bound (apI face1part1Bound (apI face1part2Bound (apI face1part3Bound (apI face1part4Bound (apI face1part5Bound (apI face1part6Bound (apI face1part7Bound (apI face1part8Bound (apI face1part9Bound (apI face1part10Bound (apI face1part11Bound (apI face1part12Bound (apI face1part13Bound (apI face1part14Bound (apI face1part15Bound (apI face1part16Bound (apI face1part17Bound (apI face1part18Bound (apI face1part19Bound (apI face1part20Bound (apI face1part21Bound (apI face1part22Bound (apI face1part23Bound (apI face1part24Bound (face1part25Bound)))))))))))))))))))))))))) bounds0
def face2part0 : List (ℕ × ℕ) := [(2304,9), (2112,9), (1056,9), (1088,8), (544,8), (576,8), (5,5), (10,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part0Test : face2part0.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part0Bound : ∀ e ∈ face2part0, Imp [] e.1 e.2 := okAll face2part0Test bounds1
def face2part1 : List (ℕ × ℕ) := [(24,5), (33,5), (34,5), (36,5), (48,5), (65,5), (66,5), (68,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part1Test : face2part1.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part1Bound : ∀ e ∈ face2part1, Imp [] e.1 e.2 := okAll face2part1Test bounds1
def face2part2 : List (ℕ × ℕ) := [(72,5), (96,7), (130,5), (136,6), (144,5), (160,6), (192,5), (257,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part2Test : face2part2.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part2Bound : ∀ e ∈ face2part2, Imp [] e.1 e.2 := okAll face2part2Test bounds1
def face2part3 : List (ℕ × ℕ) := [(260,7), (272,5), (288,8), (320,7), (514,5), (520,5), (528,5), (640,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part3Test : face2part3.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part3Bound : ∀ e ∈ face2part3, Imp [] e.1 e.2 := okAll face2part3Test bounds1
def face2part4 : List (ℕ × ℕ) := [(768,6), (1025,5), (1028,5), (1280,5), (2049,5), (2050,5), (2052,7), (2056,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part4Test : face2part4.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part4Bound : ∀ e ∈ face2part4, Imp [] e.1 e.2 := okAll face2part4Test bounds1
def face2part5 : List (ℕ × ℕ) := [(2080,8), (2176,6), (2560,6), (3072,7), (4104,5), (4160,7), (4608,7), (5120,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part5Test : face2part5.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part5Bound : ∀ e ∈ face2part5, Imp [] e.1 e.2 := okAll face2part5Test bounds1
def face2part6 : List (ℕ × ℕ) := [(8196,6), (8208,5), (8224,6), (8448,6), (10240,6), (12288,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part6Test : face2part6.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part6Bound : ∀ e ∈ face2part6, Imp [] e.1 e.2 := okAll face2part6Test bounds1
def cut2 := (face2part0 ++ (face2part1 ++ (face2part2 ++ (face2part3 ++ (face2part4 ++ (face2part5 ++ (face2part6))))))) ++ cut1
lemma bounds2 : ∀ e ∈ cut2, Imp [] e.1 e.2 := apI (apI face2part0Bound (apI face2part1Bound (apI face2part2Bound (apI face2part3Bound (apI face2part4Bound (apI face2part5Bound (face2part6Bound))))))) bounds1
def face3part0 : List (ℕ × ℕ) := [(64,11), (2048,11), (32,11), (8192,8), (1,6), (2,6), (4,8), (8,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face3part0Test : face3part0.all (fun e => okE [] (pr cut2 e.1) e) = true := by decide +kernel
lemma face3part0Bound : ∀ e ∈ face3part0, Imp [] e.1 e.2 := okAll face3part0Test bounds2
def face3part1 : List (ℕ × ℕ) := [(16,6), (128,7), (256,10), (512,9), (1024,10), (4096,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face3part1Test : face3part1.all (fun e => okE [] (pr cut2 e.1) e) = true := by decide +kernel
lemma face3part1Bound : ∀ e ∈ face3part1, Imp [] e.1 e.2 := okAll face3part1Test bounds2
def cut3 := (face3part0 ++ (face3part1)) ++ cut2
lemma bounds3 : ∀ e ∈ cut3, Imp [] e.1 e.2 := apI (apI face3part0Bound (face3part1Bound)) bounds2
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
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rootCached_self (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    rootCached (look (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K)
      (look1 (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K K) E Q Z K t H ph =
      chk E Q Z K t H ph := by
  unfold rootCached chk
  simp only [frc_eq, st_eq] <;> rfl

lemma okS1 {T : List (ℕ × ℕ)} {Z K t h ph : ℕ} (hc : chk [] (pr T Z) Z K t h ph = false) :
    [(t, h, ph)].all (okS T Z K) = true := by
  simp only [List.all_cons, List.all_nil, okS, hc, Bool.not_false, Bool.and_true]
def csig0 : ℕ := (rawP.getD 2 0 &&& mz 0) &&& (rawP.getD 4 0 &&& mz 0)
def csig1 : ℕ := (rawP.getD 0 0 &&& mz 0) &&& (rawP.getD 3 0 &&& mz 0)
def csig2 : ℕ := (rawP.getD 1 0 &&& mz 0) &&& (rawP.getD 4 0 &&& mz 0)
def csig3 : ℕ := (rawP.getD 3 0 &&& mz 0) &&& (rawP.getD 4 0 &&& mz 0)
def csig4 : ℕ := (rawP.getD 1 0 &&& mz 0) &&& (rawP.getD 3 0 &&& mz 0)
def csig5 : ℕ := (rawP.getD 0 0 &&& mz 0) &&& (rawP.getD 1 0 &&& mz 0)
def csig6 : ℕ := (rawP.getD 2 0 &&& mz 0) ||| (rawP.getD 3 0 &&& mz 0)
def csig7 : ℕ := (rawP.getD 0 0 &&& mz 0) &&& (rawP.getD 2 0 &&& mz 0)
def csig8 : ℕ := (rawP.getD 0 0 &&& mz 0) ||| (rawP.getD 1 0 &&& mz 0)
def csig9 : ℕ := (rawP.getD 0 0 &&& mz 0) ||| csig4
def csig10 : ℕ := (rawP.getD 0 0 &&& mz 0) ||| (rawP.getD 6 0 &&& mz 0)
def csig11 : ℕ := (rawP.getD 3 0 &&& mz 0) ||| (rawP.getD 5 0 &&& mz 0)
def csig12 : ℕ := (rawP.getD 0 0 &&& mz 0) ||| (rawP.getD 2 0 &&& mz 0)
def csig13 : ℕ := (rawP.getD 2 0 &&& mz 0) &&& (rawP.getD 3 0 &&& mz 0)
def csig14 : ℕ := 0x381c0000001c07ff000000001c07ff000000000007ff000000001520522548205482000414049110800082841091100022900908804000000000000000000000000000000000000492a1400a2001504ca005101211504a6090404812104994982224a3ff800200000ffeb00061000001ac000c2001800180037fe0000006080055005500550055005500550055005500
def kw0 (s a b r : Nat) : W := mkWC (lz 0) s a b (Nat.lor a b) r
def cwire15 : W := kw0 (rawP.getD 6 0 &&& mz 0) 0x4000000100000004000002000400004210800000000004000002000000080000040000021084200000000000080000040000400004210800000000080000040000021084200000000000084210000000000084210800000000084210842108000000000000000000080000000000000000000002000001000000842108000000000802008000000000000000001 0x2108421084210842108421084210842108421084210842108420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000842108400000000000000000000000000000000000000000000000000000000000000000000000008000 0x3
def cwire16 : W := kw0 (rawP.getD 5 0 &&& mz 0) 0x100001000000800100001000010842000000000000000000000000000000000000000000000000000000200000100000004000002000020000010842000000004000002000020004000042108000004000002000020000010842000400080000842100000080000042100000084210000000421084000000100000000000040000000000000000100000080000800000421080000040100000000000000000400 0x2108421084200000000000000000000000000000000000000001084210842108421084210842108421084210842108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000021084000000000000000000000000000000000000000000000000000000020000000000000000 0x3
def cwire17 : W := kw0 (rawP.getD 4 0 &&& mz 0) 0x20000000000000000080000000008000080010000108000000000000008000000200000000020000000042000000000000000000000000000000000000000000000000000000200000000001000000040000400000200000100001000010000100020004000800008400004000040008400080000840000421000210000008000000000000000000000010000008000004000000000400004000000000000000010000000000 0x2000000000010842108400000000000000000000000000000001084210800000000000000000000000000000000000021084210842108421084210842108421084210842108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000210842108400000000000000000000000000000000000000000008400000000000000020 0x3
def cwire18 : W := kw0 (rawP.getD 3 0 &&& mz 0) 0x1000000000008000000000000000400004000800100400000200000000000000010000000001004000040108000000000000008000000200000100001000010000108000000000000000000000000000000000000010000008000080000800108001000000040008020000200002008021000000802100400080210000000000004000002000000000000800000000000200040000000004200000000000000000800000000 0x100000000010000000021084200000000000000000000000001000000042108420000000000000000000000000000021084210800000000000000000000000000000000000021084210842108421084210842108420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000200000000021080000000000000000000000000000000000002100001000000000000000 0x3
def cwire19 : W := kw0 (rawP.getD 2 0 &&& mz 0) 0x80000000000400004000000000020000200040008420000010000000000000000000100000000200000100400000010000000000000010000008000080000800100400000000000100000000200002000020000000000000000000000000000000000200002000421000010000000420004000042008020004200000000400000000000100001000000000000400000000002000020000010000000000000000040000000 0x8000000000800000020000010840000000000000000000000080000040000001084210840000000000000000000020000000042108420000000000000000000000000000021084210800000000000000000000001084210842108421084210842108000000000000000000000000000000000000000000000000000000000000001000010000000000004210840000000000000000000000000000840000000080000000000000 0x3
def cwire20 : W := kw0 csig0 0x20080000000000400084000000008020080210040108420000010000008000000200000100020000200042100400000010000000000000010000008000080000800100400000200000100001000200042000420000200000100001000010000100020004200802008421004010040008420084000842008421004210000008400000000000100001000010000008400004000002000420004010000000000000010040000000 0x800000000000000000000000000000000000000080000000000000000000000000000000000000000020000000042108420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000 0x0
def cwire21 : W := kw0 (rawP.getD 1 0 &&& mz 0) 0x4000000000000000200000000000000000000000000000000000000400000000800000000080010002008000000000000000400000000000000400004000040008000000010000000000080010000100400000000000000400004000040008000000000000000000000000800100001000200000100001080010000000000000000000008000000000040000000000010000100001000200000000000000000002000000 0x400000000040000000000010002108420000000000000000000000000000001000000002108000000000000000001000000040000001084210800000000000000000000020000000042108000000000000000001084210800000000000000000000421084210842108421000000000000000000000000000000000000002000000000000000000020004000002108420000000000000000000000000000400004000000000000 0x3
def cwire22 : W := kw0 (rawP.getD 0 0 &&& mz 0) 0x200000000000000000040000000000000002000020000000800000020000000040008000000000800000400000000800000020000000800000000000200002000400000000800008000000000800008020000000800000000000200002000000000010000100001000000000000000000010000008000004000000000000000000000000400080000000000020000000000008000080010000000000000000000100000 0x2000000000000002000001084200000000000000000002000000080000000000421080000000000000080000000000001000000042108400000000000000001000000000000421080000000000001000000042108400000000000000421000000000000000084210842108421000000000000000000000000000000000000800000000000200000000001084210000000000000000000000000000200000000000 0x3
def cwire23 : W := kw0 csig1 0x1000200000008000000000040000400004000802100420000200800000020000010040008001004000840108400000000800008020000200800100001000210002108400000000800008000000000800008020000010800008000080200802108001000010040108021000200002008021000010802108400084210000000000004000002000400080000800000020000200040008000084210000000000000000800100000 0x2000000000000000000000000000000000000080000000000000000000000000000000000000000001000000000000421080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x0
def cwire24 : W := kw0 csig2 0x20004000000000000080200000008000080010000108000000000000008400000200800000020080010042008000000000000000400000000000000400004000040008000000210000000001080010040100400000200000100401004010040108020004000800008400004000840108401080200840100421080210000008000000000000008000000010040008000004010000100401004200000000000000010002000000 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000001000000040000001084210800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000 0x0
def cwire25 : W := kw0 csig3 0x21000000000008000080000000008400084010800108400000200000008000000210000000021004000042108000000000000008000000200000100001000010000108000000200000000001000000040000400000210000108001080010800108021004000840008420004200042008421080000842100421080210000008000004000002000000000010800008000004200040000400004200000000000000010800000000 0x10000000000000000000000000000000000000001000000000000000000000000000000000000000000021084210800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000 0x0
def cwire26 : W := kw0 csig4 0x1004000000008000000200000000400004000800100400000200000000400000010800000001084010042108000000000000008400000200000100401004010040108000000010000000000080010000100400000010000008400084000840108001000000040008020000200802108021000200802100401080210000000000004000002008000000000840000000000210040100001004200000000000000000802000000 0x1000000000000000000000000000000000000000000020000000042108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000 0x0
def cwire27 : W := kw0 csig5 0x4200000000000000200040000000000000002000020000000800000420000000840008000080010802008400000000800000420000000800000400004200042008400000010800008000080010800108420000000800000400004200042008000000010000100001000000800100001000210000108001084010000000000000000000008400080000040000020000010000108001080210000000000000000002100000 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000001000000000000000000000000000421000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x0
def cwire28 : W := kw0 csig6 0x400000000000000000000000000000000000000000100000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000020000000002000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x108000000010800000021084210840000000000000000000001080000042108421084210840000000000000000000021084210842108420000000000000000000000000000021084210842108421084210842108421084210842108421084210842108000000000000000000000000000000000000000000000000000000000000021000210000000021084210840000000000000000000000000000842100001080000000000000 0x0
def cwire29 : W := kw0 csig7 0x80200000000400004000040000020000200042008420000010800000020000000040108000000200800100400000010800000020000010800008000080200802100400000000800108000000200802008020000000800000000000200002000000000210002100421000010000000420004010042008020004200000000400000000000100401080000000000420000000002008020080010000000000000000040100000 0x80000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000001000000042108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000 0x0
def cwire30 : W := kw0 csig8 0x0 0x400000000042000000000010002108421084200000000000000000002000001080000002108421080000000000001080000040000001084210842108400000000000000021000000042108421080000000000001084210842108400000000000000421084210842108421084210842108421000000000000000000000002000000000000800000020004200002108421084210000000000000000000000400004200000000000 0x0
def cwire31 : W := kw0 csig9 0x0 0x2000000000000002000001084200000000000000000002000000080000000000421080000000000001080000000000001000000042108400000000000000021000000042108421080000000000001000000042108400000000000000421000000000000000084210842108421000000000000000000000000000000000000800000020000200000000001084210000000000000000000000000000200000000000 0x0
def cwire32 : W := kw0 csig10 0x800000000000000000000000000000000000000000200000000000000000000000000000000800000000000000000000000000200000000000000010000000000000000000000000000010000008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000 0x2108421084210842108421084210842108421084210842108420000000002000000080000000000421080000000000000080000000000001000000042108400000000000000001000000000000421080000000000001000000042108400000000000000421000000000000000084210842108421000000000000000000000842108400000000800000000000200000000001084210000000000000000000000000000200000008000 0x0
def cwire33 : W := kw0 csig11 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000800000000000000040000000000000002000000000000000000400080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x2108421084210000000021084200000000000000000000000001084210842108421084210842108421084210842108421084210800000000000000000000000000000000000021084210842108421084210842108420000000000000000000000000000000000000000000000000000000000000000000000000000000000800000021084200000000021080000000000000000000000000000000000002100021000000000000000 0x0
def cwire34 : W := kw0 csig12 0x20000000000000000000000000000000000000000000400000000000000000000000000000000000000000000400000000000000000000000000000020000000000000000000000000000000000000000000001000000000000000000000000008000004000000000000000000000000000000000000000000000000000000000000010000000000000000000000000 0x8000000000802000020000010842000001084200000000000080000042000001084210840000421080000000000020080000042108421000000042108400000000000000021084210800000421080000000000001084210842108421084210842108421000000000000000084210842108421000000000000000000000000000001000010800000000004210840000001084210000000000000000840000000080200000000000 0x0
def cwire35 : W := kw0 csig13 0x1080000000008400004000000000420004200840108420000210000000000000010000100001004200040108400000010000008000000210000108001080010800108400000000000100000000200002000020000010000008000080000800108001000200042008421000210002008421004000842108420084210000000400004000002100001000000800000400000200042000020004210000000000000000840000000 0x20000000000000000000000000000000000000040000000000000000000000000000000000020000000000000000000000000000000000000000000021084210800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x0
def cwire36 : W := kw0 csig14 0x1000000000008000000000000000400004000800100400000200002000000000010000000001004000040108000080000000008000000200000100001000010000108001000000000000421080000000000000000010000008000080000800108001000000040008020000200002008021000000802100400080210000000000004000002000000000000800000000000200040000000004200000000000000000800000000 0x20000000000000000000000000000000000000800000000000000000000000000000000000000000000800008000000000800008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000 0x0
def rootGuard_r1 : ℕ := pL ((pr cut3 0).map fun _ => 16)
noncomputable def nextFirst_r1 (p q : Runner) (k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv p (lz 0) (mz 0) rootGuard_r1 k t z v y) true
        (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rootGuard_r1 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
    true (Nat.ble v.length 1)
noncomputable def r1first13f12 : Runner := look1 (lz 0) (mz 0) rootGuard_r1 13 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf0 : r1first13f12 11 1 (0x294adeb5a62b5ad6959d2b4a52f6ad2d5a56769d694b52b2a4e75ad295aca939d6d6aceb3b52f5b5a94b5297acab4a4eb4aca539d2739d2949ca729d272a527395674a56739cad49ca95ad6b3a5693ace76a4e75a5255a5294ad2939d2749d694ad6929da75b5654a569495692ad294aced595294ad6d49d27494eb5aca73ad2b5a4e73a52539ca52aceb3a52949d693a4a95a4e75a5256a5296a4a9294a518c69194a949cad4a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire20, cwire21, cwire22, cwire23] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf1 : r1first13f12 11 1 (0x294b5ab5b5ab5b52959d6d4a5ab6b56b4a52969d6d4b5ab2a56b5b5296ace939ced6b52b4ad6d6ada94a52d5acab6956d3aca549d294a52b39465295272ace739d274ad27494ed5a4e94b52949d6939ceb4a4eb3a5295a5294ad6b3a4e94a52b4b52b295674ad673a52b3956b3ad2969ced3952d2ade949d2b2a4eb59d273ad295a5674a52549ca53a4e95a52b4a5272a4e75a4e73a5294a52d4a4a549ce518c2919c6949d294a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire24, cwire22, cwire23] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf2 : r1first13f12 11 1 (0x294b5eb4b62b5b56959d6d4adaf7b56d5a52b69d2d4adab3a52b5b5296ace93a56d7b52b3bd6f7b5a93b4ed7aceb59d6d4aca549d694a56b49ca739d272ad2739d674ad6749cef5a4eb6b56b5a5694aceb6a52b5a5696ad694b56b39d6949dab4adab39da74b5694a52d49d6b4ad276aceb59d2b3aded4a5293a52b5a5294ad2b5a5674a4e549ca53aceb5a56b49da93a5295a4e55a4e96a52d6a4e749ce518c6919ca94952d4a4611) [cwire15, cwire16, cwire17, cwire25, cwire19, cwire21, cwire22, cwire23] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf3 : r1first13f12 11 1 (0x2b4b5af4b5ab6bd6b69dad4b5ad6b56b4ad296ad2d6adab3b52b6bd697b4e93ad2d6b52f3ad6d6adad3a4ed5aceb59d6f4b4e75a56b5a52d49ca739d692b4e93a5294b52949d2d5a4ed5b52949d695a4eb5a56b4a5695a52b4ad6b59ce969d2b6ad2b39d694ada73ad2b39dab3ada769d6b39dab3bde94a5a93a52f5a5294ad695b5674a4e75a4e54a5295a52b69d272ace75a5653a4e94a5ad4a4e749ce51946919c69695294a4631) [cwire15, cwire16, cwire17, cwire19, cwire21, cwire26, cwire22, cwire23] = false := by
  decide +kernel
noncomputable def r1first13f13 : Runner := look1 (lz 0) (mz 0) rootGuard_r1 13 13
noncomputable def r1plain13f13 : Runner := look (lz 0) (mz 0) rootGuard_r1 13
noncomputable def r1cuts0 : Runner := (cutAt (cutAt (cutAt (cutAt r1first13f12 11 1 (0x294adeb5a62b5ad6959d2b4a52f6ad2d5a56769d694b52b2a4e75ad295aca939d6d6aceb3b52f5b5a94b5297acab4a4eb4aca539d2739d2949ca729d272a527395674a56739cad49ca95ad6b3a5693ace76a4e75a5255a5294ad2939d2749d694ad6929da75b5654a569495692ad294aced595294ad6d49d27494eb5aca73ad2b5a4e73a52539ca52aceb3a52949d693a4a95a4e75a5256a5296a4a9294a518c69194a949cad4a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire20, cwire21, cwire22, cwire23]) 11 1 (0x294b5ab5b5ab5b52959d6d4a5ab6b56b4a52969d6d4b5ab2a56b5b5296ace939ced6b52b4ad6d6ada94a52d5acab6956d3aca549d294a52b39465295272ace739d274ad27494ed5a4e94b52949d6939ceb4a4eb3a5295a5294ad6b3a4e94a52b4b52b295674ad673a52b3956b3ad2969ced3952d2ade949d2b2a4eb59d273ad295a5674a52549ca53a4e95a52b4a5272a4e75a4e73a5294a52d4a4a549ce518c2919c6949d294a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire24, cwire22, cwire23]) 11 1 (0x294b5eb4b62b5b56959d6d4adaf7b56d5a52b69d2d4adab3a52b5b5296ace93a56d7b52b3bd6f7b5a93b4ed7aceb59d6d4aca549d694a56b49ca739d272ad2739d674ad6749cef5a4eb6b56b5a5694aceb6a52b5a5696ad694b56b39d6949dab4adab39da74b5694a52d49d6b4ad276aceb59d2b3aded4a5293a52b5a5294ad2b5a5674a4e549ca53aceb5a56b49da93a5295a4e55a4e96a52d6a4e749ce518c6919ca94952d4a4611) [cwire15, cwire16, cwire17, cwire25, cwire19, cwire21, cwire22, cwire23]) 11 1 (0x2b4b5af4b5ab6bd6b69dad4b5ad6b56b4ad296ad2d6adab3b52b6bd697b4e93ad2d6b52f3ad6d6adad3a4ed5aceb59d6f4b4e75a56b5a52d49ca739d692b4e93a5294b52949d2d5a4ed5b52949d695a4eb5a56b4a5695a52b4ad6b59ce969d2b6ad2b39d694ada73ad2b39dab3ada769d6b39dab3bde94a5a93a52f5a5294ad695b5674a4e75a4e54a5295a52b69d272ace75a5653a4e94a5ad4a4e749ce51946919c69695294a4631) [cwire15, cwire16, cwire17, cwire19, cwire21, cwire26, cwire22, cwire23])
lemma r1cuts0_eq : r1cuts0 = r1first13f12 := by
  simp only [r1cuts0, cutAt_eq r1leaf0, cutAt_eq r1leaf1, cutAt_eq r1leaf2, cutAt_eq r1leaf3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf4 : r1first13f13 12 1 (0x2b4b5ef5b62b6bdab6a5ad4b5af7b56d5b56b6ad6d6b5ab4b56b6bd6b7b4e93ad6d7b52f4bd6f7b5ad4b52d7ad2f6a56f5b4e75a5ab5adad5a4e94a5693b5694a5a95b5a95a52f5a4ed6b56b5a5695aceb6a56b5a5a96ad6d5b56b5a5696a5ab6b5ab4a5ab5b5e94b56d4a5ed4ada96ad6d5a5ad4bded4adab4a56f7ad2b5ad6b5b5674a5275a4e74b52b5a56b6a5a93b5295a5675a5296a5ad6a52949ce5194a919ca969d2d4a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire23] = false := by
  change nextFirst_r1 r1plain13f13 r1first13f12 12 1 (0x2b4b5ef5b62b6bdab6a5ad4b5af7b56d5b56b6ad6d6b5ab4b56b6bd6b7b4e93ad6d7b52f4bd6f7b5ad4b52d7ad2f6a56f5b4e75a5ab5adad5a4e94a5693b5694a5a95b5a95a52f5a4ed6b56b5a5695aceb6a56b5a5a96ad6d5b56b5a5696a5ab6b5ab4a5ab5b5e94b56d4a5ed4ada96ad6d5a5ad4bded4adab4a56f7ad2b5ad6b5b5674a5275a4e74b52b5a56b6a5a93b5295a5675a5296a5ad6a52949ce5194a919ca969d2d4a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire23] = false
  rewrite [← r1cuts0_eq]
  decide +kernel
noncomputable def r1cuts1 : Runner := (cutAt r1first13f13 12 1 (0x2b4b5ef5b62b6bdab6a5ad4b5af7b56d5b56b6ad6d6b5ab4b56b6bd6b7b4e93ad6d7b52f4bd6f7b5ad4b52d7ad2f6a56f5b4e75a5ab5adad5a4e94a5693b5694a5a95b5a95a52f5a4ed6b56b5a5695aceb6a56b5a5a96ad6d5b56b5a5696a5ab6b5ab4a5ab5b5e94b56d4a5ed4ada96ad6d5a5ad4bded4adab4a56f7ad2b5ad6b5b5674a5275a4e74b52b5a56b6a5a93b5295a5675a5296a5ad6a52949ce5194a919ca969d2d4a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire23])
lemma r1cuts1_eq : r1cuts1 = r1first13f13 := by
  simp only [r1cuts1, cutAt_eq r1leaf4]
noncomputable def r1c0run (H ph : ℕ) : Bool := rootCached r1plain13f13 r1cuts1 [] (pr cut3 0) 0 13 1 H ph
lemma r1c0run_eq (H ph : ℕ) : r1c0run H ph = chk [] (pr cut3 0) 0 13 1 H ph := by
  unfold r1c0run
  rewrite [r1cuts1_eq]
  exact rootCached_self [] (pr cut3 0) 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf5 : r1first13f12 11 1 (0x295adab7a5ab6ad295ad2d5ad6d5ad2b49da569da94c52b4a5676ad2d5aceb4a52d5aceb5a52d4b5a95ada95ad276a4ed4b4e749ce73aca93946919d273a4e7594e76a4e759cad5a4eb4ad6b3a5ab4ad295a5294a4e549ce75ad293a4e74ace94bce949d655ad2349da749d2b2ad2b4a4ef49d2b4ad694ad2b4956b3acab3ad295a4e93a5a739ca929ceb4a4e94ace729c695a4e94a5a54a5294a529294a728c29294694aca94a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire20, cwire21, cwire22, cwire27] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf6 : r1first13f12 11 1 (0x295b5ab7b56b6b5295ad6f5adeb6b56b4a5a969dad4c5ab4a5eb6b52d6ad2b4a4ed6b52b6a56d6b5a95a5ad4ad2989d6f4b4e759d294b4eb3946929d273ace759ce76ace769cef6ad2b4b56b5a5ab4a52d4a52d3a5295a5296b56b3ace94b4eb4c4eb49d675ad674a5ab4a56f4ad2b69cef39d2f3ade74ad2f3a56b4a52b4ad295a5694a5a749ca939ceb6a52b4b4e72a4e95a4e93a5a93a52d3a52749ce728c2929c694ad274a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire24, cwire22, cwire27] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf7 : r1first13f12 11 1 (0x2b3a5af6adab5ad6b6ad6b3ad694a4eb4ad676ad6b6bd6b5ad695ad6d6b4a72a4a94a4ab49ced5b5ad4ad6b5ad6b69d2d3aca5494e73aca949ca92a5693ad2959d296ad2959ceb49cab3a4e73952749ca939529294e5394a74a4e739ca54a4a74b4a7495694ada54ad694a56b3ada95a56d4a56b3bda94b56b39dad5a4eb4ad695b5252a5653a4e93a527494a74a4a72aca95a5674a5674a5ab4a56738c630946908c696a4e94a4631) [cwire15, cwire16, cwire17, cwire28, cwire18, cwire19, cwire21, cwire22, cwire27] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf8 : r1first13f12 11 1 (0x2b4b5af5b56b6bd6b6a5ad4b5ab6b56b4ad696ad2d6b5ab4b56b6bd6b7b4e93aceb6b52f4a56d6b5ad3a52d4ad2969d6f4b4e759d6b5aced49ca93a5692b4e94a4e95b4e959d2d5a4ed4ad2949d695a4eb49d6b39d275a52b5b56b59ce96a4eb6b4eb49d694ada74ad6b4a5ad4ada769d6b39dab3bde74adab3a56f4a52b4ad695b5674a5275a4e749d2959d2b6a4e72ace95a5653a5293a5ad3a52749ce51946919c6969d274a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire26, cwire22, cwire27] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf9 : r1first13f12 11 1 (0x2b4b5af5b5a76bd696a5ad4b5ab6b4e94ad295a52b6b5a74b5676bd6b7a4e73ace96ad2f4aced6a56b3a52d59d2b694ef4ace75956b5ad2939ca7395272ace94a5255b525594ad4a4ed4a5294952749ceb4956b395254a52b4a52949ce96a5276b527495273ada72ad2b29dab2a56759d2b39d6b2bde92adab2956f59cab3ad695b5674a52759ce74a4a9595296a5272ace549d253a529495ad4952529ce51946919c6769d292a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire23, cwire27] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf10 : r1first13f12 11 1 (0x2b5adaf7a5a77b5696b52d5bd6d5ace94ada55a5696c5276a5677b56f5a4e94b5295a4ed5a4ed4a56b4a5a959dab6a4ef5b529495294b4e939cab195273a4e9695257a5255a4ad4a4ed4a56b395695a529595a94956539ce95a4e739ca75ace75bce759d274ada32ada72ad2b2a56949d2d3a52b3bd692bd2b495eb5acab5ad695b4e93a5a949ceb2a4ab494e75ace72ac6549d273a5a5495a9495a9294a729469294676aca92a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire29, cwire27] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf11 : r1first13f12 11 1 (0x2b5adaf7a5a97b56b6b52d5bd6d5ad2b4ada56adab6c5296a5697b56f5aceb4b52b5aced5a52d4adad5ada95a5ab6a52f5bd2949d294b4eb49cab19d694ad29695277a5275a4ed5a4ed4ad6b39dab6ad2959da949d6749ce95ad294a4e75ace95bce959d695ada33ada73ad2b3adab5a56f4ad6d4bd693bd2b49deb5aceb5ad695b4e93a5a94a4eb2a4eb49ce95ace72ac675a5694a5a549da949da9394a729469294696aca93a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire29, cwire27] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf12 : r1first13f12 11 1 (0x2b5b56f7b5a97bd276b5af5bded5b5293a56749d296c5a96b5e97bd6f7ad274b52b5a52f6ad2b5ad293a5ad5a5ab8a5314ad2969d2b5bd2b3946929ce52a4e96a5277b5277a4ed4ad2f5ad2949d274a52d59dad49d6749ce95ace739ce96b5296c5296a5274a5653a5693a56d39d2749ceb39d2b3bde93bdaf49def5acef5ad675b5694a5a9594eb4a4e969ce76b5251a4a7394e53a5a949dad49da939ce72942929c256ad293a4631) [cwire30, cwire15, cwire16, cwire17, cwire18, cwire19, cwire22, cwire27] = false := by
  decide +kernel
noncomputable def r1cuts2 : Runner := (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt r1first13f12 11 1 (0x2b5adaf7a5a77b5696b52d5bd6d5ace94ada55a5696c5276a5677b56f5a4e94b5295a4ed5a4ed4a56b4a5a959dab6a4ef5b529495294b4e939cab195273a4e9695257a5255a4ad4a4ed4a56b395695a529595a94956539ce95a4e739ca75ace75bce759d274ada32ada72ad2b2a56949d2d3a52b3bd692bd2b495eb5acab5ad695b4e93a5a949ceb2a4ab494e75ace72ac6549d273a5a5495a9495a9294a729469294676aca92a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire29, cwire27]) 11 1 (0x2b5adaf7a5a97b56b6b52d5bd6d5ad2b4ada56adab6c5296a5697b56f5aceb4b52b5aced5a52d4adad5ada95a5ab6a52f5bd2949d294b4eb49cab19d694ad29695277a5275a4ed5a4ed4ad6b39dab6ad2959da949d6749ce95ad294a4e75ace95bce959d695ada33ada73ad2b3adab5a56f4ad6d4bd693bd2b49deb5aceb5ad695b4e93a5a94a4eb2a4eb49ce95ace72ac675a5694a5a549da949da9394a729469294696aca93a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire29, cwire27]) 11 1 (0x2b5b56f7b5a97bd276b5af5bded5b5293a56749d296c5a96b5e97bd6f7ad274b52b5a52f6ad2b5ad293a5ad5a5ab8a5314ad2969d2b5bd2b3946929ce52a4e96a5277b5277a4ed4ad2f5ad2949d274a52d59dad49d6749ce95ace739ce96b5296c5296a5274a5653a5693a56d39d2749ceb39d2b3bde93bdaf49def5acef5ad675b5694a5a9594eb4a4e969ce76b5251a4a7394e53a5a949dad49da939ce72942929c256ad293a4631) [cwire30, cwire15, cwire16, cwire17, cwire18, cwire19, cwire22, cwire27]) 11 1 (0x295adab7a5ab6ad295ad2d5ad6d5ad2b49da569da94c52b4a5676ad2d5aceb4a52d5aceb5a52d4b5a95ada95ad276a4ed4b4e749ce73aca93946919d273a4e7594e76a4e759cad5a4eb4ad6b3a5ab4ad295a5294a4e549ce75ad293a4e74ace94bce949d655ad2349da749d2b2ad2b4a4ef49d2b4ad694ad2b4956b3acab3ad295a4e93a5a739ca929ceb4a4e94ace729c695a4e94a5a54a5294a529294a728c29294694aca94a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire20, cwire21, cwire22, cwire27]) 11 1 (0x295b5ab7b56b6b5295ad6f5adeb6b56b4a5a969dad4c5ab4a5eb6b52d6ad2b4a4ed6b52b6a56d6b5a95a5ad4ad2989d6f4b4e759d294b4eb3946929d273ace759ce76ace769cef6ad2b4b56b5a5ab4a52d4a52d3a5295a5296b56b3ace94b4eb4c4eb49d675ad674a5ab4a56f4ad2b69cef39d2f3ade74ad2f3a56b4a52b4ad295a5694a5a749ca939ceb6a52b4b4e72a4e95a4e93a5a93a52d3a52749ce728c2929c694ad274a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire24, cwire22, cwire27]) 11 1 (0x2b3a5af6adab5ad6b6ad6b3ad694a4eb4ad676ad6b6bd6b5ad695ad6d6b4a72a4a94a4ab49ced5b5ad4ad6b5ad6b69d2d3aca5494e73aca949ca92a5693ad2959d296ad2959ceb49cab3a4e73952749ca939529294e5394a74a4e739ca54a4a74b4a7495694ada54ad694a56b3ada95a56d4a56b3bda94b56b39dad5a4eb4ad695b5252a5653a4e93a527494a74a4a72aca95a5674a5674a5ab4a56738c630946908c696a4e94a4631) [cwire15, cwire16, cwire17, cwire28, cwire18, cwire19, cwire21, cwire22, cwire27]) 11 1 (0x2b4b5af5b56b6bd6b6a5ad4b5ab6b56b4ad696ad2d6b5ab4b56b6bd6b7b4e93aceb6b52f4a56d6b5ad3a52d4ad2969d6f4b4e759d6b5aced49ca93a5692b4e94a4e95b4e959d2d5a4ed4ad2949d695a4eb49d6b39d275a52b5b56b59ce96a4eb6b4eb49d694ada74ad6b4a5ad4ada769d6b39dab3bde74adab3a56f4a52b4ad695b5674a5275a4e749d2959d2b6a4e72ace95a5653a5293a5ad3a52749ce51946919c6969d274a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire26, cwire22, cwire27]) 11 1 (0x2b4b5af5b5a76bd696a5ad4b5ab6b4e94ad295a52b6b5a74b5676bd6b7a4e73ace96ad2f4aced6a56b3a52d59d2b694ef4ace75956b5ad2939ca7395272ace94a5255b525594ad4a4ed4a5294952749ceb4956b395254a52b4a52949ce96a5276b527495273ada72ad2b29dab2a56759d2b39d6b2bde92adab2956f59cab3ad695b5674a52759ce74a4a9595296a5272ace549d253a529495ad4952529ce51946919c6769d292a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire23, cwire27])
lemma r1cuts2_eq : r1cuts2 = r1first13f12 := by
  simp only [r1cuts2, cutAt_eq r1leaf10, cutAt_eq r1leaf11, cutAt_eq r1leaf12, cutAt_eq r1leaf5, cutAt_eq r1leaf6, cutAt_eq r1leaf7, cutAt_eq r1leaf8, cutAt_eq r1leaf9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf13 : r1first13f13 12 1 (0x2b5b5af7b5ab7bd6b6b5af5bded6b56b4ada96adad6c5ab6b5eb7bd6f7b52b4b52d6b52f6ad6d6b5ad5adad5adab8a5715bd296a56b5bd2d49cab3a5694b5296a5297b5297a52f6ad2f5b56b5a5ab6ad2d5a5ad4a5695a52b6b56b5ad296b52b6c52b6a5695ada74adab4adaf4adab6a56f4adaf4bde94bdaf4a5ef5ad2f5ad695b5694a5a95a4eb4a52b6a52b6b5272ace95a5694a5a94a5ad4a5a949ce72946929c696ad294a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire27] = false := by
  change nextFirst_r1 r1plain13f13 r1first13f12 12 1 (0x2b5b5af7b5ab7bd6b6b5af5bded6b56b4ada96adad6c5ab6b5eb7bd6f7b52b4b52d6b52f6ad6d6b5ad5adad5adab8a5715bd296a56b5bd2d49cab3a5694b5296a5297b5297a52f6ad2f5b56b5a5ab6ad2d5a5ad4a5695a52b6b56b5ad296b52b6c52b6a5695ada74adab4adaf4adab6a56f4adaf4bde94bdaf4a5ef5ad2f5ad695b5694a5a95a4eb4a52b6a52b6b5272ace95a5694a5a94a5ad4a5a949ce72946929c696ad294a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire27] = false
  rewrite [← r1cuts2_eq]
  decide +kernel
noncomputable def r1cuts3 : Runner := (cutAt r1first13f13 12 1 (0x2b5b5af7b5ab7bd6b6b5af5bded6b56b4ada96adad6c5ab6b5eb7bd6f7b52b4b52d6b52f6ad6d6b5ad5adad5adab8a5715bd296a56b5bd2d49cab3a5694b5296a5297b5297a52f6ad2f5b56b5a5ab6ad2d5a5ad4a5695a52b6b56b5ad296b52b6c52b6a5695ada74adab4adaf4adab6a56f4adaf4bde94bdaf4a5ef5ad2f5ad695b5694a5a95a4eb4a52b6a52b6b5272ace95a5694a5a94a5ad4a5a949ce72946929c696ad294a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire27])
lemma r1cuts3_eq : r1cuts3 = r1first13f13 := by
  simp only [r1cuts3, cutAt_eq r1leaf13]
noncomputable def r1c1run (H ph : ℕ) : Bool := rootCached r1plain13f13 r1cuts3 [] (pr cut3 0) 0 13 1 H ph
lemma r1c1run_eq (H ph : ℕ) : r1c1run H ph = chk [] (pr cut3 0) 0 13 1 H ph := by
  unfold r1c1run
  rewrite [r1cuts3_eq]
  exact rootCached_self [] (pr cut3 0) 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf14 : r1plain13f13 11 1 (0x2b4b5af5b5ad6bd696a5ad4b5ad6b5a94ad695a52b6b5ad4b56d6bd6b7bce73ad2d6ad2f4adad6b56b3a52d5b52b6a5af3ace75a56b5ad2f39ca93a5272ace94a52b5b52b5a56b4a4ed5b4e739d274a4eb5a56b4a5694a52b5b52949ce96a52d6b52d4a5274ada74ad6b4a5ad4a56759d2b39d6b3bde95adab4ad6f5ad6b5ad695b5674a52759ce74a5675a5296a5272ace949d253a5294adad4ad2959ce51946919c6769d295a4631) [cwire31, cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf15 : r1first13f12 11 1 (0x272a52b3a52b4ace9495292a5294a56929ce55a4eb4a52b2a4eb6bd2b7bce72ad2d6acef4adab6b56b29ceb4ad2b6a5af4aca75a5695ad2f394a93a5271aca739ce95b52b5a56d49ced5b4e949d2749ca949d6b4a56949d2b5b529494a759ceb6b52d4a5273a5653ad6b4a5ad4a56559529295692b5a74a5693a56f5ad6b59ce53a4e749d2759ce74a5695a5296a5252ace949d2329ce73a5ad4ad29594e318c6919c6769d29594630) [cwire32, cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire26, cwire22] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf16 : r1first13f12 11 1 (0x273a52b4a52b5bd6d5a5ab3ad6b6aded3ad696b56f5ad6d4b56f5ace95b4a92a4ed4acab39d694ad6b39ce93ace759d6d3b4a54a56b4ad3159c693ada93bd274a52d4aceb5a5ab59cab4b4e739d695a4a94a5293a5296a4eb5bdab6a5276a52f5aced4a56b5a5a75a5294a5ad5ade97a56b3a5ed4b5a75adab4b52d4a56b59d694b565294e55aca74a5a74a52d6a5271aceb6a5a749d294b56b3ad2969ca30946509c6b69d296a4231) [cwire15, cwire33, cwire16, cwire17, cwire19, cwire21, cwire26, cwire22] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf17 : r1first13f12 11 1 (0x294adab5a5af5ad2b59d2b4a52d5adad49d657a56b4b52f2a4eb5ad295bcab39d2f5b4eb3a5ad4bdeb4ad295bca74a56b3b4a53a4e739cad494671a5692ace7394eb4a4eb39d2b59ca94b5292a5ab4ace75ace74ace759ce74b56b49ce749ced4aced29da75ad2359d67595293b5695a52d495694ad6969d274a4eb3ad273ad295a4e73a5253a4a529d693aceb49ce729c6b6ad274a5254b5294b4a9494a518c291946b49ca96a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire20, cwire21, cwire26, cwire22] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf18 : r1first13f12 11 1 (0x2b4a5af5adad6ad696a5694b56d4a5694ad675a4eb6b56d4ad2b6ad6b6bc673ad2d4acab29d6d5b56b29d2b5b52b5a56b4ace74a4e739cad39ca92a5271aca949d2b5ad2b4a529494693ad2939d2749ce95a5694a567494a73ad29494a5494ab4a4ab295273ada54ad694a56b3a56559529295692bda95ad694a56d5ad295ad695b5272a52739ce73a5694a4a9494a72aca949d232a5274adab4ad2948c651946918c6769ce95a4631) [cwire15, cwire16, cwire17, cwire18, cwire34, cwire19, cwire21, cwire26, cwire22] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf19 : r1first13f12 11 1 (0x2b4adaf4a5af6b56d69d2b4b56d5adad4ad257b52b6ad2f3a52b6b5695c4ab3ad2f5b4ed3a5ad4bdef3ace95bceb59d6d4bce74ad294a4ef59ca71adab2ad293952d4a52d49d2b59cab4b5293a5ab6ace95ad694ad6959ce94b56b59ce759ced5aced39dab4ada35ad2759d2b3b5e75a5ab49d6b3bd696a5293a52b5a5294ad695b4e73a4e74ace52a5a94aceb59ce72ac6b6ada54a4e54b5a94b4e7494a5194691946b694a96a4631) [cwire15, cwire16, cwire17, cwire19, cwire35, cwire21, cwire26, cwire22] = false := by
  decide +kernel
noncomputable def r1cuts4 : Runner := (cutAt r1plain13f13 11 1 (0x2b4b5af5b5ad6bd696a5ad4b5ad6b5a94ad695a52b6b5ad4b56d6bd6b7bce73ad2d6ad2f4adad6b56b3a52d5b52b6a5af3ace75a56b5ad2f39ca93a5272ace94a52b5b52b5a56b4a4ed5b4e739d274a4eb5a56b4a5694a52b5b52949ce96a52d6b52d4a5274ada74ad6b4a5ad4a56759d2b39d6b3bde95adab4ad6f5ad6b5ad695b5674a52759ce74a5675a5296a5272ace949d253a5294adad4ad2959ce51946919c6769d295a4631) [cwire31, cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22])
lemma r1cuts4_eq : r1cuts4 = r1plain13f13 := by
  simp only [r1cuts4, cutAt_eq r1leaf14]
noncomputable def r1cuts5 : Runner := (cutAt (cutAt (cutAt (cutAt (cutAt r1first13f12 11 1 (0x272a52b3a52b4ace9495292a5294a56929ce55a4eb4a52b2a4eb6bd2b7bce72ad2d6acef4adab6b56b29ceb4ad2b6a5af4aca75a5695ad2f394a93a5271aca739ce95b52b5a56d49ced5b4e949d2749ca949d6b4a56949d2b5b529494a759ceb6b52d4a5273a5653ad6b4a5ad4a56559529295692b5a74a5693a56f5ad6b59ce53a4e749d2759ce74a5695a5296a5252ace949d2329ce73a5ad4ad29594e318c6919c6769d29594630) [cwire32, cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire26, cwire22]) 11 1 (0x273a52b4a52b5bd6d5a5ab3ad6b6aded3ad696b56f5ad6d4b56f5ace95b4a92a4ed4acab39d694ad6b39ce93ace759d6d3b4a54a56b4ad3159c693ada93bd274a52d4aceb5a5ab59cab4b4e739d695a4a94a5293a5296a4eb5bdab6a5276a52f5aced4a56b5a5a75a5294a5ad5ade97a56b3a5ed4b5a75adab4b52d4a56b59d694b565294e55aca74a5a74a52d6a5271aceb6a5a749d294b56b3ad2969ca30946509c6b69d296a4231) [cwire15, cwire33, cwire16, cwire17, cwire19, cwire21, cwire26, cwire22]) 11 1 (0x294adab5a5af5ad2b59d2b4a52d5adad49d657a56b4b52f2a4eb5ad295bcab39d2f5b4eb3a5ad4bdeb4ad295bca74a56b3b4a53a4e739cad494671a5692ace7394eb4a4eb39d2b59ca94b5292a5ab4ace75ace74ace759ce74b56b49ce749ced4aced29da75ad2359d67595293b5695a52d495694ad6969d274a4eb3ad273ad295a4e73a5253a4a529d693aceb49ce729c6b6ad274a5254b5294b4a9494a518c291946b49ca96a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire20, cwire21, cwire26, cwire22]) 11 1 (0x2b4a5af5adad6ad696a5694b56d4a5694ad675a4eb6b56d4ad2b6ad6b6bc673ad2d4acab29d6d5b56b29d2b5b52b5a56b4ace74a4e739cad39ca92a5271aca949d2b5ad2b4a529494693ad2939d2749ce95a5694a567494a73ad29494a5494ab4a4ab295273ada54ad694a56b3a56559529295692bda95ad694a56d5ad295ad695b5272a52739ce73a5694a4a9494a72aca949d232a5274adab4ad2948c651946918c6769ce95a4631) [cwire15, cwire16, cwire17, cwire18, cwire34, cwire19, cwire21, cwire26, cwire22]) 11 1 (0x2b4adaf4a5af6b56d69d2b4b56d5adad4ad257b52b6ad2f3a52b6b5695c4ab3ad2f5b4ed3a5ad4bdef3ace95bceb59d6d4bce74ad294a4ef59ca71adab2ad293952d4a52d49d2b59cab4b5293a5ab6ace95ad694ad6959ce94b56b59ce759ced5aced39dab4ada35ad2759d2b3b5e75a5ab49d6b3bd696a5293a52b5a5294ad695b4e73a4e74ace52a5a94aceb59ce72ac6b6ada54a4e54b5a94b4e7494a5194691946b694a96a4631) [cwire15, cwire16, cwire17, cwire19, cwire35, cwire21, cwire26, cwire22])
lemma r1cuts5_eq : r1cuts5 = r1first13f12 := by
  simp only [r1cuts5, cutAt_eq r1leaf15, cutAt_eq r1leaf16, cutAt_eq r1leaf17, cutAt_eq r1leaf18, cutAt_eq r1leaf19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf20 : r1first13f13 12 1 (0x2b4b5af5b5af6bd6d6a5ad4b5ad6b5ed4ad697b56f6b5af4b56f6bd6b7c4eb3ad2f6bd2f4aded6bdef4ad2d5bd2b6a5ef4bce75ad6b5ad3159ca93adab3bd294a52d5b52d5a5ad6a4ed5bd294a5ab6aceb5ad6b4ad6b6a52b5bdad6a5296a52f6b52f4a5ab5ada75ad6b5a5ad5b5e97a5ad4a5ed4bde96adab4b56f5adab5ad695b5674a5275ace74a5a95ad2d6a5272aceb6ada74a5294b5ad4b52969ce51946919c6b69d296a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire26, cwire22] = false := by
  change nextFirst_r1 r1plain13f13 r1first13f12 12 1 (0x2b4b5af5b5af6bd6d6a5ad4b5ad6b5ed4ad697b56f6b5af4b56f6bd6b7c4eb3ad2f6bd2f4aded6bdef4ad2d5bd2b6a5ef4bce75ad6b5ad3159ca93adab3bd294a52d5b52d5a5ad6a4ed5bd294a5ab6aceb5ad6b4ad6b6a52b5bdad6a5296a52f6b52f4a5ab5ada75ad6b5a5ad5b5e97a5ad4a5ed4bde96adab4b56f5adab5ad695b5674a5275ace74a5a95ad2d6a5272aceb6ada74a5294b5ad4b52969ce51946919c6b69d296a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire26, cwire22] = false
  rewrite [← r1cuts4_eq, ← r1cuts5_eq]
  decide +kernel
noncomputable def r1cuts6 : Runner := (cutAt r1first13f13 12 1 (0x2b4b5af5b5af6bd6d6a5ad4b5ad6b5ed4ad697b56f6b5af4b56f6bd6b7c4eb3ad2f6bd2f4aded6bdef4ad2d5bd2b6a5ef4bce75ad6b5ad3159ca93adab3bd294a52d5b52d5a5ad6a4ed5bd294a5ab6aceb5ad6b4ad6b6a52b5bdad6a5296a52f6b52f4a5ab5ada75ad6b5a5ad5b5e97a5ad4a5ed4bde96adab4b56f5adab5ad695b5674a5275ace74a5a95ad2d6a5272aceb6ada74a5294b5ad4b52969ce51946919c6b69d296a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire26, cwire22])
lemma r1cuts6_eq : r1cuts6 = r1first13f13 := by
  simp only [r1cuts6, cutAt_eq r1leaf20]
noncomputable def r1c2run (H ph : ℕ) : Bool := rootCached r1plain13f13 r1cuts6 [] (pr cut3 0) 0 13 1 H ph
lemma r1c2run_eq (H ph : ℕ) : r1c2run H ph = chk [] (pr cut3 0) 0 13 1 H ph := by
  unfold r1c2run
  rewrite [r1cuts6_eq]
  exact rootCached_self [] (pr cut3 0) 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf21 : r1first13f12 11 1 (0x2b4adaf5a5ab6b56b6a52b4b52d5ad6b4ad656ad2b6b52b4a4eb6b56b5b4a93ad2b5aced3a56d4adad3a5295ad2b4a56d4b4e739d294a4ed49ca919d692ace9495295a5293a52b49cab4ad29295695a4e759d6749d6749ce94ad29494a759ceb5aceb39d694ada33ad673a5293ada759d6b39d693bd694ad274a56b5ad275ad695b4e73a5274a4e72a52939ce959ce72ac675a5653a5254a5a94a529494a5194691946969ca94a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire26, cwire22, cwire29] = false := by
  decide +kernel
noncomputable def r1cuts7 : Runner := (cutAt r1first13f12 11 1 (0x2b4adaf5a5ab6b56b6a52b4b52d5ad6b4ad656ad2b6b52b4a4eb6b56b5b4a93ad2b5aced3a56d4adad3a5295ad2b4a56d4b4e739d294a4ed49ca919d692ace9495295a5293a52b49cab4ad29295695a4e759d6749d6749ce94ad29494a759ceb5aceb39d694ada33ad673a5293ada759d6b39d693bd694ad274a56b5ad275ad695b4e73a5274a4e72a52939ce959ce72ac675a5653a5254a5a94a529494a5194691946969ca94a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire26, cwire22, cwire29])
lemma r1cuts7_eq : r1cuts7 = r1first13f12 := by
  simp only [r1cuts7, cutAt_eq r1leaf21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1leaf22 : r1first13f13 12 1 (0x2b5adef7a62b7b5ab6b52d5bd716ad6d5b5e76adab6c52b6a56b7b56f5b4eb4b5ad6aced5b56f5b5ad5b5a97adaf6b56f6bd294a5694b56d5a4ed2a5694ad69695a97a5a95b52f5a4ed6b5ad4a5ab6b5297a5a96a5e95a52b6b5294a5275ad6b5bd6b5adab6b5e54b5e94b56d4adab5ad6f5ad6d5bd6d4bd2b6a5eb7bd2b7ad6b5b4e93a5a94a4eb2b52d4a5295ad693b4a95a5695a5a56a5a96a5ad494a7294a9294a96acad4a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire29] = false := by
  change nextFirst_r1 r1plain13f13 r1first13f12 12 1 (0x2b5adef7a62b7b5ab6b52d5bd716ad6d5b5e76adab6c52b6a56b7b56f5b4eb4b5ad6aced5b56f5b5ad5b5a97adaf6b56f6bd294a5694b56d5a4ed2a5694ad69695a97a5a95b52f5a4ed6b5ad4a5ab6b5297a5a96a5e95a52b6b5294a5275ad6b5bd6b5adab6b5e54b5e94b56d4adab5ad6f5ad6d5bd6d4bd2b6a5eb7bd2b7ad6b5b4e93a5a94a4eb2b52d4a5295ad693b4a95a5695a5a56a5a96a5ad494a7294a9294a96acad4a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire29] = false
  rewrite [← r1cuts7_eq]
  decide +kernel
noncomputable def r1cuts8 : Runner := (cutAt r1first13f13 12 1 (0x2b5adef7a62b7b5ab6b52d5bd716ad6d5b5e76adab6c52b6a56b7b56f5b4eb4b5ad6aced5b56f5b5ad5b5a97adaf6b56f6bd294a5694b56d5a4ed2a5694ad69695a97a5a95b52f5a4ed6b5ad4a5ab6b5297a5a96a5e95a52b6b5294a5275ad6b5bd6b5adab6b5e54b5e94b56d4adab5ad6f5ad6d5bd6d4bd2b6a5eb7bd2b7ad6b5b4e93a5a94a4eb2b52d4a5295ad693b4a95a5695a5a56a5a96a5ad494a7294a9294a96acad4a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire29])
lemma r1cuts8_eq : r1cuts8 = r1first13f13 := by
  simp only [r1cuts8, cutAt_eq r1leaf22]
noncomputable def r1c3run (H ph : ℕ) : Bool := rootCached r1plain13f13 r1cuts8 [] (pr cut3 0) 0 13 1 H ph
lemma r1c3run_eq (H ph : ℕ) : r1c3run H ph = chk [] (pr cut3 0) 0 13 1 H ph := by
  unfold r1c3run
  rewrite [r1cuts8_eq]
  exact rootCached_self [] (pr cut3 0) 0 13 1 H ph
def rootGuard_r2 : ℕ := pL ((pr cut3 0).map fun _ => 16)
noncomputable def nextFirst_r2 (p q : Runner) (k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv p (lz 0) (mz 0) rootGuard_r2 k t z v y) true
        (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rootGuard_r2 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
    true (Nat.ble v.length 1)
noncomputable def r2first13f12 : Runner := look1 (lz 0) (mz 0) rootGuard_r2 13 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf0 : r2first13f12 11 2 (0x2b3a5af6adab5ad6b6ad6b3ad694a4eb4ad676ad6b6bd6b5ad695ad6d6b4a72a4a94a4ab49ced5b5ad4ad6b5ad6b69d2d3aca5494e73aca949ca92a5693ad2959d296ad2959ceb49cab3a4e73952749ca939529294e5394a74a4e739ca54a4a74b4a7495694ada54ad694a56b3ada95a56d4a56b3bda94b56b39dad5a4eb4ad695b5252a5653a4e93a527494a74a4a72aca95a5674a5674a5ab4a56738c630946908c696a4e94a4631) [cwire15, cwire16, cwire17, cwire28, cwire18, cwire19, cwire21, cwire22, cwire27] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf1 : r2first13f12 11 2 (0x2b4b5af5b56b6bd6b6a5ad4b5ab6b56b4ad696ad2d6b5ab4b56b6bd6b7b4e93aceb6b52f4a56d6b5ad3a52d4ad2969d6f4b4e759d6b5aced49ca93a5692b4e94a4e95b4e959d2d5a4ed4ad2949d695a4eb49d6b39d275a52b5b56b59ce96a4eb6b4eb49d694ada74ad6b4a5ad4ada769d6b39dab3bde74adab3a56f4a52b4ad695b5674a5275a4e749d2959d2b6a4e72ace95a5653a5293a5ad3a52749ce51946919c6969d274a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire26, cwire22, cwire27] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf2 : r2first13f12 11 2 (0x2b4b5af5b5a76bd696a5ad4b5ab6b4e94ad295a52b6b5a74b5676bd6b7a4e73ace96ad2f4aced6a56b3a52d59d2b694ef4ace75956b5ad2939ca7395272ace94a5255b525594ad4a4ed4a5294952749ceb4956b395254a52b4a52949ce96a5276b527495273ada72ad2b29dab2a56759d2b39d6b2bde92adab2956f59cab3ad695b5674a52759ce74a4a9595296a5272ace549d253a529495ad4952529ce51946919c6769d292a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire23, cwire27] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf3 : r2first13f12 11 2 (0x2b5adaf7a5a97b56b6b52d5bd6d5ad2b4ada56adab6c5296a5697b56f5aceb4b52b5aced5a52d4adad5ada95a5ab6a52f5bd2949d294b4eb49cab19d694ad29695277a5275a4ed5a4ed4ad6b39dab6ad2959da949d6749ce95ad294a4e75ace95bce959d695ada33ada73ad2b3adab5a56f4ad6d4bd693bd2b49deb5aceb5ad695b4e93a5a94a4eb2a4eb49ce95ace72ac675a5694a5a549da949da9394a729469294696aca93a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire29, cwire27] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf4 : r2first13f12 11 2 (0x2b5b56f7b5a97bd276b5af5bded5b5293a56749d296c5a96b5e97bd6f7ad274b52b5a52f6ad2b5ad293a5ad5a5ab8a5314ad2969d2b5bd2b3946929ce52a4e96a5277b5277a4ed4ad2f5ad2949d274a52d59dad49d6749ce95ace739ce96b5296c5296a5274a5653a5693a56d39d2749ceb39d2b3bde93bdaf49def5acef5ad675b5694a5a9594eb4a4e969ce76b5251a4a7394e53a5a949dad49da939ce72942929c256ad293a4631) [cwire30, cwire15, cwire16, cwire17, cwire18, cwire19, cwire22, cwire27] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf5 : r2first13f12 11 2 (0x2b5b56f7b5ab7bd296b5af5bded5b56b3a5675a56b6c5ab6b5eb7bd6f7b5294b52d5ad2f6ad6b5b56b4adad5adab8a5714b5296a52b5bd2d494692a5273ad296a5297b5297a52d5ad2f5b5294a5695ad2d5a5ad4a56959ce95b5294a5296b52b6c52b6a5695a5654a5694a56d4a5695a52d4a56d4bde94bdaf4a5ef5ad2f5ad675b5694a5a959ceb4a5296a4e96b5251a4a949d274a5a94a5ad4a5a949ce72942929c276ad294a4631) [cwire30, cwire15, cwire16, cwire17, cwire18, cwire19, cwire27] = false := by
  decide +kernel
noncomputable def r2first13f13 : Runner := look1 (lz 0) (mz 0) rootGuard_r2 13 13
noncomputable def r2plain13f13 : Runner := look (lz 0) (mz 0) rootGuard_r2 13
noncomputable def r2cuts0 : Runner := (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt r2first13f12 11 2 (0x2b3a5af6adab5ad6b6ad6b3ad694a4eb4ad676ad6b6bd6b5ad695ad6d6b4a72a4a94a4ab49ced5b5ad4ad6b5ad6b69d2d3aca5494e73aca949ca92a5693ad2959d296ad2959ceb49cab3a4e73952749ca939529294e5394a74a4e739ca54a4a74b4a7495694ada54ad694a56b3ada95a56d4a56b3bda94b56b39dad5a4eb4ad695b5252a5653a4e93a527494a74a4a72aca95a5674a5674a5ab4a56738c630946908c696a4e94a4631) [cwire15, cwire16, cwire17, cwire28, cwire18, cwire19, cwire21, cwire22, cwire27]) 11 2 (0x2b4b5af5b56b6bd6b6a5ad4b5ab6b56b4ad696ad2d6b5ab4b56b6bd6b7b4e93aceb6b52f4a56d6b5ad3a52d4ad2969d6f4b4e759d6b5aced49ca93a5692b4e94a4e95b4e959d2d5a4ed4ad2949d695a4eb49d6b39d275a52b5b56b59ce96a4eb6b4eb49d694ada74ad6b4a5ad4ada769d6b39dab3bde74adab3a56f4a52b4ad695b5674a5275a4e749d2959d2b6a4e72ace95a5653a5293a5ad3a52749ce51946919c6969d274a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire26, cwire22, cwire27]) 11 2 (0x2b4b5af5b5a76bd696a5ad4b5ab6b4e94ad295a52b6b5a74b5676bd6b7a4e73ace96ad2f4aced6a56b3a52d59d2b694ef4ace75956b5ad2939ca7395272ace94a5255b525594ad4a4ed4a5294952749ceb4956b395254a52b4a52949ce96a5276b527495273ada72ad2b29dab2a56759d2b39d6b2bde92adab2956f59cab3ad695b5674a52759ce74a4a9595296a5272ace549d253a529495ad4952529ce51946919c6769d292a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire23, cwire27]) 11 2 (0x2b5adaf7a5a97b56b6b52d5bd6d5ad2b4ada56adab6c5296a5697b56f5aceb4b52b5aced5a52d4adad5ada95a5ab6a52f5bd2949d294b4eb49cab19d694ad29695277a5275a4ed5a4ed4ad6b39dab6ad2959da949d6749ce95ad294a4e75ace95bce959d695ada33ada73ad2b3adab5a56f4ad6d4bd693bd2b49deb5aceb5ad695b4e93a5a94a4eb2a4eb49ce95ace72ac675a5694a5a549da949da9394a729469294696aca93a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire29, cwire27]) 11 2 (0x2b5b56f7b5a97bd276b5af5bded5b5293a56749d296c5a96b5e97bd6f7ad274b52b5a52f6ad2b5ad293a5ad5a5ab8a5314ad2969d2b5bd2b3946929ce52a4e96a5277b5277a4ed4ad2f5ad2949d274a52d59dad49d6749ce95ace739ce96b5296c5296a5274a5653a5693a56d39d2749ceb39d2b3bde93bdaf49def5acef5ad675b5694a5a9594eb4a4e969ce76b5251a4a7394e53a5a949dad49da939ce72942929c256ad293a4631) [cwire30, cwire15, cwire16, cwire17, cwire18, cwire19, cwire22, cwire27]) 11 2 (0x2b5b56f7b5ab7bd296b5af5bded5b56b3a5675a56b6c5ab6b5eb7bd6f7b5294b52d5ad2f6ad6b5b56b4adad5adab8a5714b5296a52b5bd2d494692a5273ad296a5297b5297a52d5ad2f5b5294a5695ad2d5a5ad4a56959ce95b5294a5296b52b6c52b6a5695a5654a5694a56d4a5695a52d4a56d4bde94bdaf4a5ef5ad2f5ad675b5694a5a959ceb4a5296a4e96b5251a4a949d274a5a94a5ad4a5a949ce72942929c276ad294a4631) [cwire30, cwire15, cwire16, cwire17, cwire18, cwire19, cwire27])
lemma r2cuts0_eq : r2cuts0 = r2first13f12 := by
  simp only [r2cuts0, cutAt_eq r2leaf0, cutAt_eq r2leaf1, cutAt_eq r2leaf2, cutAt_eq r2leaf3, cutAt_eq r2leaf4, cutAt_eq r2leaf5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf6 : r2first13f13 12 2 (0x2b5b5af7b5ab7bd6b6b5af5bded6b56b4ada96adad6c5ab6b5eb7bd6f7b52b4b52d6b52f6ad6d6b5ad5adad5adab8a5715bd296a56b5bd2d49cab3a5694b5296a5297b5297a52f6ad2f5b56b5a5ab6ad2d5a5ad4a5695a52b6b56b5ad296b52b6c52b6a5695ada74adab4adaf4adab6a56f4adaf4bde94bdaf4a5ef5ad2f5ad695b5694a5a95a4eb4a52b6a52b6b5272ace95a5694a5a94a5ad4a5a949ce72946929c696ad294a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire27] = false := by
  change nextFirst_r2 r2plain13f13 r2first13f12 12 2 (0x2b5b5af7b5ab7bd6b6b5af5bded6b56b4ada96adad6c5ab6b5eb7bd6f7b52b4b52d6b52f6ad6d6b5ad5adad5adab8a5715bd296a56b5bd2d49cab3a5694b5296a5297b5297a52f6ad2f5b56b5a5ab6ad2d5a5ad4a5695a52b6b56b5ad296b52b6c52b6a5695ada74adab4adaf4adab6a56f4adaf4bde94bdaf4a5ef5ad2f5ad695b5694a5a95a4eb4a52b6a52b6b5272ace95a5694a5a94a5ad4a5a949ce72946929c696ad294a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire27] = false
  rewrite [← r2cuts0_eq]
  decide +kernel
noncomputable def r2cuts1 : Runner := (cutAt r2first13f13 12 2 (0x2b5b5af7b5ab7bd6b6b5af5bded6b56b4ada96adad6c5ab6b5eb7bd6f7b52b4b52d6b52f6ad6d6b5ad5adad5adab8a5715bd296a56b5bd2d49cab3a5694b5296a5297b5297a52f6ad2f5b56b5a5ab6ad2d5a5ad4a5695a52b6b56b5ad296b52b6c52b6a5695ada74adab4adaf4adab6a56f4adaf4bde94bdaf4a5ef5ad2f5ad695b5694a5a95a4eb4a52b6a52b6b5272ace95a5694a5a94a5ad4a5a949ce72946929c696ad294a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire27])
lemma r2cuts1_eq : r2cuts1 = r2first13f13 := by
  simp only [r2cuts1, cutAt_eq r2leaf6]
noncomputable def r2c4run (H ph : ℕ) : Bool := rootCached r2plain13f13 r2cuts1 [] (pr cut3 0) 0 13 2 H ph
lemma r2c4run_eq (H ph : ℕ) : r2c4run H ph = chk [] (pr cut3 0) 0 13 2 H ph := by
  unfold r2c4run
  rewrite [r2cuts1_eq]
  exact rootCached_self [] (pr cut3 0) 0 13 2 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf7 : r2plain13f13 10 1 (0x2b4b5ef4b6296bdab69dad4b5af7b52d5b52b6ad2d6ada93b5296bd697ace73ad6b7b52f3bd2f7adad3b4ed7a4ef59d2f5ace759dab5a5ab5a4e749d692b5693a5a74b5a749cef4a4ed6ad6b59d274a4eb69d6b59da76ad6d4ad6b59d6969da96ada939dab4b5e93b52d39deb3ada76ad6b59dab3bded3a5a939d2f7a4e94ad6b5b5674a4e75a4e54b4eb59d6b69da93b5275a5655a4e969dad69ce739ce5194a919ca96952d3a4631) [cwire15, cwire16, cwire17, cwire19, cwire21, cwire22, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf8 : r2first13f12 11 2 (0x294adeb5a62b5ad6959d2b4a52f6ad2d5a56769d694b52b2a4e75ad295aca939d6d6aceb3b52f5b5a94b5297acab4a4eb4aca539d2739d2949ca729d272a527395674a56739cad49ca95ad6b3a5693ace76a4e75a5255a5294ad2939d2749d694ad6929da75b5654a569495692ad294aced595294ad6d49d27494eb5aca73ad2b5a4e73a52539ca52aceb3a52949d693a4a95a4e75a5256a5296a4a9294a518c69194a949cad4a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire20, cwire21, cwire22, cwire23] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf9 : r2first13f12 11 2 (0x294b5ab5b5ab5b52959d6d4a5ab6b56b4a52969d6d4b5ab2a56b5b5296ace939ced6b52b4ad6d6ada94a52d5acab6956d3aca549d294a52b39465295272ace739d274ad27494ed5a4e94b52949d6939ceb4a4eb3a5295a5294ad6b3a4e94a52b4b52b295674ad673a52b3956b3ad2969ced3952d2ade949d2b2a4eb59d273ad295a5674a52549ca53a4e95a52b4a5272a4e75a4e73a5294a52d4a4a549ce518c2919c6949d294a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire24, cwire22, cwire23] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf10 : r2first13f12 11 2 (0x2b4b5af4b5ab6bd6b69dad4b5ad6b56b4ad296ad2d6adab3b52b6bd697b4e93ad2d6b52f3ad6d6adad3a4ed5aceb59d6f4b4e75a56b5a52d49ca739d692b4e93a5294b52949d2d5a4ed5b52949d695a4eb5a56b4a5695a52b4ad6b59ce969d2b6ad2b39d694ada73ad2b39dab3ada769d6b39dab3bde94a5a93a52f5a5294ad695b5674a4e75a4e54a5295a52b69d272ace75a5653a4e94a5ad4a4e749ce51946919c69695294a4631) [cwire15, cwire16, cwire17, cwire19, cwire21, cwire26, cwire22, cwire23] = false := by
  decide +kernel
noncomputable def r2cuts2 : Runner := (cutAt r2plain13f13 10 1 (0x2b4b5ef4b6296bdab69dad4b5af7b52d5b52b6ad2d6ada93b5296bd697ace73ad6b7b52f3bd2f7adad3b4ed7a4ef59d2f5ace759dab5a5ab5a4e749d692b5693a5a74b5a749cef4a4ed6ad6b59d274a4eb69d6b59da76ad6d4ad6b59d6969da96ada939dab4b5e93b52d39deb3ada76ad6b59dab3bded3a5a939d2f7a4e94ad6b5b5674a4e75a4e54b4eb59d6b69da93b5275a5655a4e969dad69ce739ce5194a919ca96952d3a4631) [cwire15, cwire16, cwire17, cwire19, cwire21, cwire22, cwire36])
lemma r2cuts2_eq : r2cuts2 = r2plain13f13 := by
  simp only [r2cuts2, cutAt_eq r2leaf7]
noncomputable def r2cuts3 : Runner := (cutAt (cutAt (cutAt r2first13f12 11 2 (0x2b4b5af4b5ab6bd6b69dad4b5ad6b56b4ad296ad2d6adab3b52b6bd697b4e93ad2d6b52f3ad6d6adad3a4ed5aceb59d6f4b4e75a56b5a52d49ca739d692b4e93a5294b52949d2d5a4ed5b52949d695a4eb5a56b4a5695a52b4ad6b59ce969d2b6ad2b39d694ada73ad2b39dab3ada769d6b39dab3bde94a5a93a52f5a5294ad695b5674a4e75a4e54a5295a52b69d272ace75a5653a4e94a5ad4a4e749ce51946919c69695294a4631) [cwire15, cwire16, cwire17, cwire19, cwire21, cwire26, cwire22, cwire23]) 11 2 (0x294adeb5a62b5ad6959d2b4a52f6ad2d5a56769d694b52b2a4e75ad295aca939d6d6aceb3b52f5b5a94b5297acab4a4eb4aca539d2739d2949ca729d272a527395674a56739cad49ca95ad6b3a5693ace76a4e75a5255a5294ad2939d2749d694ad6929da75b5654a569495692ad294aced595294ad6d49d27494eb5aca73ad2b5a4e73a52539ca52aceb3a52949d693a4a95a4e75a5256a5296a4a9294a518c69194a949cad4a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire20, cwire21, cwire22, cwire23]) 11 2 (0x294b5ab5b5ab5b52959d6d4a5ab6b56b4a52969d6d4b5ab2a56b5b5296ace939ced6b52b4ad6d6ada94a52d5acab6956d3aca549d294a52b39465295272ace739d274ad27494ed5a4e94b52949d6939ceb4a4eb3a5295a5294ad6b3a4e94a52b4b52b295674ad673a52b3956b3ad2969ced3952d2ade949d2b2a4eb59d273ad295a5674a52549ca53a4e95a52b4a5272a4e75a4e73a5294a52d4a4a549ce518c2919c6949d294a4611) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire24, cwire22, cwire23])
lemma r2cuts3_eq : r2cuts3 = r2first13f12 := by
  simp only [r2cuts3, cutAt_eq r2leaf10, cutAt_eq r2leaf8, cutAt_eq r2leaf9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf11 : r2first13f13 12 2 (0x2b4b5ef5b62b6bdab6a5ad4b5af7b56d5b56b6ad6d6b5ab4b56b6bd6b7b4e93ad6d7b52f4bd6f7b5ad4b52d7ad2f6a56f5b4e75a5ab5adad5a4e94a5693b5694a5a95b5a95a52f5a4ed6b56b5a5695aceb6a56b5a5a96ad6d5b56b5a5696a5ab6b5ab4a5ab5b5e94b56d4a5ed4ada96ad6d5a5ad4bded4adab4a56f7ad2b5ad6b5b5674a5275a4e74b52b5a56b6a5a93b5295a5675a5296a5ad6a52949ce5194a919ca969d2d4a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire23] = false := by
  change nextFirst_r2 r2plain13f13 r2first13f12 12 2 (0x2b4b5ef5b62b6bdab6a5ad4b5af7b56d5b56b6ad6d6b5ab4b56b6bd6b7b4e93ad6d7b52f4bd6f7b5ad4b52d7ad2f6a56f5b4e75a5ab5adad5a4e94a5693b5694a5a95b5a95a52f5a4ed6b56b5a5695aceb6a56b5a5a96ad6d5b56b5a5696a5ab6b5ab4a5ab5b5e94b56d4a5ed4ada96ad6d5a5ad4bded4adab4a56f7ad2b5ad6b5b5674a5275a4e74b52b5a56b6a5a93b5295a5675a5296a5ad6a52949ce5194a919ca969d2d4a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire23] = false
  rewrite [← r2cuts2_eq, ← r2cuts3_eq]
  decide +kernel
noncomputable def r2cuts4 : Runner := (cutAt r2first13f13 12 2 (0x2b4b5ef5b62b6bdab6a5ad4b5af7b56d5b56b6ad6d6b5ab4b56b6bd6b7b4e93ad6d7b52f4bd6f7b5ad4b52d7ad2f6a56f5b4e75a5ab5adad5a4e94a5693b5694a5a95b5a95a52f5a4ed6b56b5a5695aceb6a56b5a5a96ad6d5b56b5a5696a5ab6b5ab4a5ab5b5e94b56d4a5ed4ada96ad6d5a5ad4bded4adab4a56f7ad2b5ad6b5b5674a5275a4e74b52b5a56b6a5a93b5295a5675a5296a5ad6a52949ce5194a919ca969d2d4a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22, cwire23])
lemma r2cuts4_eq : r2cuts4 = r2first13f13 := by
  simp only [r2cuts4, cutAt_eq r2leaf11]
noncomputable def r2c5run (H ph : ℕ) : Bool := rootCached r2plain13f13 r2cuts4 [] (pr cut3 0) 0 13 2 H ph
lemma r2c5run_eq (H ph : ℕ) : r2c5run H ph = chk [] (pr cut3 0) 0 13 2 H ph := by
  unfold r2c5run
  rewrite [r2cuts4_eq]
  exact rootCached_self [] (pr cut3 0) 0 13 2 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf12 : r2plain13f13 11 2 (0x2b4b5af5b5ad6bd696a5ad4b5ad6b5a94ad695a52b6b5ad4b56d6bd6b7bce73ad2d6ad2f4adad6b56b3a52d5b52b6a5af3ace75a56b5ad2f39ca93a5272ace94a52b5b52b5a56b4a4ed5b4e739d274a4eb5a56b4a5694a52b5b52949ce96a52d6b52d4a5274ada74ad6b4a5ad4a56759d2b39d6b3bde95adab4ad6f5ad6b5ad695b5674a52759ce74a5675a5296a5272ace949d253a5294adad4ad2959ce51946919c6769d295a4631) [cwire31, cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22] = false := by
  decide +kernel
noncomputable def r2cuts5 : Runner := (cutAt r2plain13f13 11 2 (0x2b4b5af5b5ad6bd696a5ad4b5ad6b5a94ad695a52b6b5ad4b56d6bd6b7bce73ad2d6ad2f4adad6b56b3a52d5b52b6a5af3ace75a56b5ad2f39ca93a5272ace94a52b5b52b5a56b4a4ed5b4e739d274a4eb5a56b4a5694a52b5b52949ce96a52d6b52d4a5274ada74ad6b4a5ad4a56759d2b39d6b3bde95adab4ad6f5ad6b5ad695b5674a52759ce74a5675a5296a5272ace949d253a5294adad4ad2959ce51946919c6769d295a4631) [cwire31, cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire22])
lemma r2cuts5_eq : r2cuts5 = r2plain13f13 := by
  simp only [r2cuts5, cutAt_eq r2leaf12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2leaf13 : r2first13f13 12 2 (0x2b4b5af5b5af6bd6d6a5ad4b5ad6b5ed4ad697b56f6b5af4b56f6bd6b7c4eb3ad2f6bd2f4aded6bdef4ad2d5bd2b6a5ef4bce75ad6b5ad3159ca93adab3bd294a52d5b52d5a5ad6a4ed5bd294a5ab6aceb5ad6b4ad6b6a52b5bdad6a5296a52f6b52f4a5ab5ada75ad6b5a5ad5b5e97a5ad4a5ed4bde96adab4b56f5adab5ad695b5674a5275ace74a5a95ad2d6a5272aceb6ada74a5294b5ad4b52969ce51946919c6b69d296a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire26, cwire22] = false := by
  change nextFirst_r2 r2plain13f13 r2first13f12 12 2 (0x2b4b5af5b5af6bd6d6a5ad4b5ad6b5ed4ad697b56f6b5af4b56f6bd6b7c4eb3ad2f6bd2f4aded6bdef4ad2d5bd2b6a5ef4bce75ad6b5ad3159ca93adab3bd294a52d5b52d5a5ad6a4ed5bd294a5ab6aceb5ad6b4ad6b6a52b5bdad6a5296a52f6b52f4a5ab5ada75ad6b5a5ad5b5e97a5ad4a5ed4bde96adab4b56f5adab5ad695b5674a5275ace74a5a95ad2d6a5272aceb6ada74a5294b5ad4b52969ce51946919c6b69d296a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire26, cwire22] = false
  rewrite [← r2cuts5_eq]
  decide +kernel
noncomputable def r2cuts6 : Runner := (cutAt r2first13f13 12 2 (0x2b4b5af5b5af6bd6d6a5ad4b5ad6b5ed4ad697b56f6b5af4b56f6bd6b7c4eb3ad2f6bd2f4aded6bdef4ad2d5bd2b6a5ef4bce75ad6b5ad3159ca93adab3bd294a52d5b52d5a5ad6a4ed5bd294a5ab6aceb5ad6b4ad6b6a52b5bdad6a5296a52f6b52f4a5ab5ada75ad6b5a5ad5b5e97a5ad4a5ed4bde96adab4b56f5adab5ad695b5674a5275ace74a5a95ad2d6a5272aceb6ada74a5294b5ad4b52969ce51946919c6b69d296a4631) [cwire15, cwire16, cwire17, cwire18, cwire19, cwire21, cwire26, cwire22])
lemma r2cuts6_eq : r2cuts6 = r2first13f13 := by
  simp only [r2cuts6, cutAt_eq r2leaf13]
noncomputable def r2c6run (H ph : ℕ) : Bool := rootCached r2plain13f13 r2cuts6 [] (pr cut3 0) 0 13 2 H ph
lemma r2c6run_eq (H ph : ℕ) : r2c6run H ph = chk [] (pr cut3 0) 0 13 2 H ph := by
  unfold r2c6run
  rewrite [r2cuts6_eq]
  exact rootCached_self [] (pr cut3 0) 0 13 2 H ph
def flP0 : List (ℕ × ℕ × ℕ) := [(2,0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP0Ok : flP0.all (okS cut3 0 13) = true := by decide +kernel
def flP1 : List (ℕ × ℕ × ℕ) := [(3,0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP1Ok : flP1.all (okS cut3 0 13) = true := by decide +kernel
def flP2 : List (ℕ × ℕ × ℕ) := [(1,0x1000000000008,0), (0,0x1ffffffffffffff,1), (5,0x1ffffffffffffff,1), (6,0x1ffffffffffffff,1), (7,0x1ffffffffffffff,1), (8,0x1ffffffffffffff,1), (9,0x1ffffffffffffff,1), (10,0x1ffffffffffffff,1), (11,0x1ffffffffffffff,1), (12,0x1ffffffffffffff,1), (13,0x1ffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP2Ok : flP2.all (okS cut3 0 13) = true := by decide +kernel
def flP3 : List (ℕ × ℕ × ℕ) := [(2,0x2000000490000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP3Ok : flP3.all (okS cut3 0 13) = true := by decide +kernel
def flP4 : List (ℕ × ℕ × ℕ) := [(1,0x1000052,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP4Ok : flP4.all (okS cut3 0 13) = true := by decide +kernel
def flP5 : List (ℕ × ℕ × ℕ) := [(2,0x5000000000000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP5Ok : flP5.all (okS cut3 0 13) = true := by decide +kernel
def flP6 : List (ℕ × ℕ × ℕ) := [(1,0x200000490000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP6Ok : flP6.all (okS cut3 0 13) = true := by decide +kernel
def flP7 : List (ℕ × ℕ × ℕ) := [(2,0x800060,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP7Ok : flP7.all (okS cut3 0 13) = true := by decide +kernel
def flP8 : List (ℕ × ℕ × ℕ) := [(2,0x1000288,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP8Ok : flP8.all (okS cut3 0 13) = true := by decide +kernel
def flP9 : List (ℕ × ℕ × ℕ) := [(3,0x3000000001020,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP9Ok : flP9.all (okS cut3 0 13) = true := by decide +kernel
def flP10 : List (ℕ × ℕ × ℕ) := [(3,0x1fcfbffff7feed5,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP10Ok : flP10.all (okS cut3 0 13) = true := by decide +kernel
def flP11 : List (ℕ × ℕ × ℕ) := [(2,0x240000000102,0), (4,0x1ffffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP11Ok : flP11.all (okS cut3 0 13) = true := by decide +kernel
def flP12 : List (ℕ × ℕ × ℕ) := [(1,0x800180,0), (2,0x10,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP12Ok : flP12.all (okS cut3 0 13) = true := by decide +kernel
def flP13 : List (ℕ × ℕ × ℕ) := [(1,0x220,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP13Ok : flP13.all (okS cut3 0 13) = true := by decide +kernel
def flP14 : List (ℕ × ℕ × ℕ) := [(1,0x4040000000000,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP14Ok : flP14.all (okS cut3 0 13) = true := by decide +kernel
def flP15 : List (ℕ × ℕ × ℕ) := [(3,0x4000080010a,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flP15Ok : flP15.all (okS cut3 0 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hvP0 : chk [] (pr cut3 0) 0 13 1 0x1f8dbfffe36e405 0 = false := (r1c0run_eq 0x1f8dbfffe36e405 0).symm.trans (by decide +kernel)
def hvL0 : List (ℕ × ℕ × ℕ) := [(1,0x1f8dbfffe36e405,0)]
lemma hvL0Ok : hvL0.all (okS cut3 0 13) = true := okS1 hvP0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hvP1 : chk [] (pr cut3 0) 0 13 1 0x800 0 = false := (r1c1run_eq 0x800 0).symm.trans (by decide +kernel)
def hvL1 : List (ℕ × ℕ × ℕ) := [(1,0x800,0)]
lemma hvL1Ok : hvL1.all (okS cut3 0 13) = true := okS1 hvP1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hvP2 : chk [] (pr cut3 0) 0 13 1 0x1000 0 = false := (r1c2run_eq 0x1000 0).symm.trans (by decide +kernel)
def hvL2 : List (ℕ × ℕ × ℕ) := [(1,0x1000,0)]
lemma hvL2Ok : hvL2.all (okS cut3 0 13) = true := okS1 hvP2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hvP3 : chk [] (pr cut3 0) 0 13 1 0x2000000000000 0 = false := (r1c3run_eq 0x2000000000000 0).symm.trans (by decide +kernel)
def hvL3 : List (ℕ × ℕ × ℕ) := [(1,0x2000000000000,0)]
lemma hvL3Ok : hvL3.all (okS cut3 0 13) = true := okS1 hvP3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hvP4 : chk [] (pr cut3 0) 0 13 2 0x1f8dbfffe36cc05 0 = false := (r2c4run_eq 0x1f8dbfffe36cc05 0).symm.trans (by decide +kernel)
def hvL4 : List (ℕ × ℕ × ℕ) := [(2,0x1f8dbfffe36cc05,0)]
lemma hvL4Ok : hvL4.all (okS cut3 0 13) = true := okS1 hvP4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hvP5 : chk [] (pr cut3 0) 0 13 2 0x2000 0 = false := (r2c5run_eq 0x2000 0).symm.trans (by decide +kernel)
def hvL5 : List (ℕ × ℕ × ℕ) := [(2,0x2000,0)]
lemma hvL5Ok : hvL5.all (okS cut3 0 13) = true := okS1 hvP5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hvP6 : chk [] (pr cut3 0) 0 13 2 0x1000 0 = false := (r2c6run_eq 0x1000 0).symm.trans (by decide +kernel)
def hvL6 : List (ℕ × ℕ × ℕ) := [(2,0x1000,0)]
lemma hvL6Ok : hvL6.all (okS cut3 0 13) = true := okS1 hvP6
def flAll := flP0 ++ (flP1 ++ (flP2 ++ (flP3 ++ (flP4 ++ (flP5 ++ (flP6 ++ (flP7 ++ (flP8 ++ (flP9 ++ (flP10 ++ (flP11 ++ (flP12 ++ (flP13 ++ (flP14 ++ (flP15 ++ (hvL0 ++ (hvL1 ++ (hvL2 ++ (hvL3 ++ (hvL4 ++ (hvL5 ++ (hvL6))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iroot : Imp [] 0 14 := imp_run flAll bounds3 (by decide +kernel) (appS flP0Ok (appS flP1Ok (appS flP2Ok (appS flP3Ok (appS flP4Ok (appS flP5Ok (appS flP6Ok (appS flP7Ok (appS flP8Ok (appS flP9Ok (appS flP10Ok (appS flP11Ok (appS flP12Ok (appS flP13Ok (appS flP14Ok (appS flP15Ok (appS hvL0Ok (appS hvL1Ok (appS hvL2Ok (appS hvL3Ok (appS hvL4Ok (appS hvL5Ok (hvL6Ok)))))))))))))))))))))))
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
def f (x : Fin 7 → Bool) : Bool := !((((((((((x 0 && x 1) && x 3) || (((x 0 && x 2) && x 3) && x 4)) || (((x 1 && x 2) && x 3) && x 4)) || ((x 0 && x 1) && x 5)) || (((x 0 && x 2) && x 4) && x 5)) || (((x 1 && x 3) && x 4) && x 5)) || ((x 0 && x 2) && x 6)) || (((x 1 && x 3) && x 4) && x 6)))
def EF : ℕ := (((((((((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 3 0) ||| (((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 3 0) &&& rawP.getD 4 0)) ||| (((rawP.getD 1 0 &&& rawP.getD 2 0) &&& rawP.getD 3 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 5 0)) ||| (((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0)) ||| (((rawP.getD 1 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 6 0)) ||| (((rawP.getD 1 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0) &&& rawP.getD 6 0)) ^^^ mz 0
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
def target : (Fin 7 → Bool) → Bool := fun x => (25708833215087063764366098077145069567 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem f_target : ∀ x : Fin 7 → Bool, f x = target x := by
  decide +kernel
def witness : Circuit :=
  ⟨[⟨.and, [1, 0]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [13, 18]⟩, ⟨.not, [19]⟩], 20⟩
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
end PEqualNP.Outside.V_meta_97132__k14
theorem PEqualNP.Outside.V_meta_97132__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25708833215087063764366098077145069567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25708833215087063764366098077145069567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_97132__k14.upper, PEqualNP.Outside.V_meta_97132__k14.lower⟩
