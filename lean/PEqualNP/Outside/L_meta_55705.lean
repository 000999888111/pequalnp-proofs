import PEqualNP.Defs
-- Generic search checker adapted from L-meta-51934, amadsalmon, PR #57022.
-- Packed data layout adapted from L-meta-32153, willakone, PR #45024.
-- The monotone witness for this graph was generated independently.

namespace PEqualNP.Outside.L_meta_55705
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
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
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
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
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
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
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
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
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
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl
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
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl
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
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx => ?_))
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
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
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
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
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
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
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
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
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
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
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
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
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
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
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
def NN : Nat := 780
def AA : Nat := 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000
def HX : Nat := 0x140280500a0154028040240150054014a00900540150052802401200a4a0080292802000000000000000000000000000000000000000000000000000000000000000000
def HY : Nat := 0x800002000000204000000408000000810000001020000004104411040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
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
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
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
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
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
def segsX : List (ℕ × ℕ) := [(255, 265), (265, 275), (275, 277), (277, 280), (280, 283), (283, 285), (285, 295), (295, 305), (305, 307), (307, 310), (310, 313), (313, 315), (315, 325), (325, 328), (328, 338), (338, 341), (341, 351), (351, 353), (353, 356), (356, 358), (358, 368), (368, 370), (370, 372), (372, 382), (382, 384), (384, 386), (386, 396), (396, 399), (399, 409), (409, 411), (411, 414), (414, 416), (416, 426), (426, 428), (428, 430), (430, 440), (440, 442), (442, 444), (444, 454), (454, 457), (457, 466), (466, 475), (475, 477), (477, 486), (486, 488), (488, 490), (490, 492), (492, 501), (501, 503), (503, 512), (512, 514), (514, 523), (523, 525), (525, 534), (534, 536)]
def segsY : List (ℕ × ℕ) := [(536, 558), (558, 564), (564, 568), (568, 574), (574, 578), (578, 584), (584, 590), (590, 617), (617, 624), (624, 652), (652, 659), (659, 687), (687, 694), (694, 722), (722, 729), (729, 757), (757, 779)]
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
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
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
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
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
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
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
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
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
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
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
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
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
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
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
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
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
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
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
        simp only [cond_true, cond_false]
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
        simp only [cond_true, cond_false]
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
        simp only [cond_false]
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
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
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
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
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
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S)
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
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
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
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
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
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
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
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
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
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S' := by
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
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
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
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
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
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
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
  have : Std.Symm (fun a c : L_meta_55705.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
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
    {go : (L_meta_55705.X → L_meta_55705.X → Bool) → List L_meta_55705.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_55705.X.s e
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
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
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
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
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
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R d0 a b := hR _ _ _ (by
      by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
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
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z
        by_cases hz : z = o
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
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
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_55705.X → L_meta_55705.X → Bool) → List L_meta_55705.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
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
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_55705.X.s e))
end sound
def rawP : List ℕ := [0x1ffffff80f83e0f800000008010020048811020180040010004840420300040012101080c002414040190501006000000000000000000000000000000000000000000000000000000000000000001089402018940804103281008211502010422a0412295680f83e0f80844a000000000008801003fc000000000084006ff800000021001bfe000434007fd0d001ffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x1ffffffc03ffffff80000000000000000001ffffffbe003ee0000000949310620c4a191331919442510944b0a465209842612c3119880c2484c631121318c400000000000000000000000000000000000000000000000000000000000000000200290555028010a0aa500010002a0402000540814211b3e003ee001001480100000000a0017f8018002000800b00060008002002c001800000585ff001617fc00cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0x7ffffff00ffffffe01ffffffbefb800000000003807216434a8780e07001c80b2034941e00e202c80d25078038c2a5b02c0b16c0d03400000000000000000000000000000000000000000000000000000000000000000411000806100101020c00212252b0001429518001831923efb800002088000000200400abfc000000008002000b5ff00020008002d7fc000c005b0000016c00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xffffffefc00000000000000000000010020044180020040200080022018000800400088060002001040c000080204806018000000000000000000000000000000000000000000000000000000000000000008224c101824c202043098404084c308183199efc20422382080220841126000000005fe0000000000000002bfe00000000000aff80000000dff000000016d7fdffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0x7ffffff7e000000000000000000000000000000200421802000400804001080c00200010008203000800040020830120300c000080200000000000000000000000000000000000000000000000000000000000000000104470206047040408c0e0818318fc7e20421e01040843c04100441082238000002ff000000000000000aff800000000002bfe00000000000dff5b5ff7fc0000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0x3ffffffbf00000000000000000000000000000000000000041180200400080100808600100040002001008c0230081810c00400004010000100400000000000000000000000000000000000000000000000000000000000000000208780418078081830ff03f2041f00104083e00208107c0082088021043c00017f800000000000001bfe000000000000002bfeaffad7fdbfe000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0x1ffffffdf8000000000000000000000000000000000000000000000098020040080010020101180260098020c0460010004000200100080000802000020080000000000000000000000000000000000000000000000000000000000000000040f80181ff801fa03f00010407e0002080fc0004101f80010411004207c00bfc00000000000000001bfeaffabfeb5ff6ff800000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0x7ffffc0000000000000000000000000000000000000000000000000000000200400801000200402002000800200010008002000800040020010000100400004010000000000000000000000000000000000000000000000000000000000000000007f0001fe0000103fc0000207f8000040ff0000081fe0000208220883f8000bfd7faff5feabfd7fbfc00000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdfffffffffffffffffffffffffffffffffefffffffffffffffafffffffaffeeee00
def kz (Z : ℕ) : ℕ := (List.range 8).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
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
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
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
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 214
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
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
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
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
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
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_55705.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_55705.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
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
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 16) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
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
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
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
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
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
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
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
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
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
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 16 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp [] e.1 e.2) (hb : ∀ e ∈ B, Imp [] e.1 e.2) : ∀ e ∈ A ++ B, Imp [] e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
noncomputable def okS (T : List (ℕ × ℕ)) (Z K : ℕ) (p : ℕ × ℕ × ℕ) : Bool := !chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M : List (ℕ × ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) := (M.filter (fun p => Nat.beq p.1 t)).map Prod.snd
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool := pOk Z (pr T Z) && Nat.ble L 16 && (List.range L).all (fun t => mFull (selT M t))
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
lemma one1 {Z L : ℕ} (h : Imp [] Z L) : ∀ e ∈ [(Z, L)], Imp [] e.1 e.2 := fun e he => by
  simp only [List.mem_singleton] at he; subst he; exact h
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
def f (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 3 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 4 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
def EF : ℕ := (rawP.getD 0 0 &&& rawP.getD 3 0) ||| (rawP.getD 1 0 &&& rawP.getD 3 0) ||| (rawP.getD 0 0 &&& rawP.getD 4 0) ||| (rawP.getD 1 0 &&& rawP.getD 4 0) ||| (rawP.getD 3 0 &&& rawP.getD 4 0) ||| (rawP.getD 0 0 &&& rawP.getD 5 0) ||| (rawP.getD 2 0 &&& rawP.getD 5 0) ||| (rawP.getD 3 0 &&& rawP.getD 5 0) ||| (rawP.getD 4 0 &&& rawP.getD 5 0) ||| (rawP.getD 0 0 &&& rawP.getD 6 0) ||| (rawP.getD 2 0 &&& rawP.getD 6 0) ||| (rawP.getD 3 0 &&& rawP.getD 6 0) ||| (rawP.getD 4 0 &&& rawP.getD 6 0) ||| (rawP.getD 5 0 &&& rawP.getD 6 0) ||| (rawP.getD 0 0 &&& rawP.getD 7 0) ||| (rawP.getD 1 0 &&& rawP.getD 7 0) ||| (rawP.getD 2 0 &&& rawP.getD 7 0) ||| (rawP.getD 3 0 &&& rawP.getD 7 0) ||| (rawP.getD 4 0 &&& rawP.getD 7 0) ||| (rawP.getD 5 0 &&& rawP.getD 7 0) ||| (rawP.getD 6 0 &&& rawP.getD 7 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
def CC : List PEqualNP.CircuitLowerBounds.Gate := [⟨.or, [3, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [18, 19]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [20, 21]⟩]
set_option maxRecDepth 100000 in
lemma dec_f : ∀ x : Fin 8 → Bool, decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) = f x := by decide +kernel
set_option maxRecDepth 100000 in
lemma CC_f : ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨CC, 22⟩ (List.ofFn x) = f x := by decide +kernel
open PEqualNP.CircuitLowerBounds

def rowIndex (x : Fin 8 → Bool) : ℕ := 1 * (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat + 16 * (x 4).toNat + 32 * (x 5).toNat + 64 * (x 6).toNat + 128 * (x 7).toNat

abbrev ordered (positive a b : Bool) : Prop := (bif positive then a && !b else b && !a) = false

lemma inputOrder : ∀ (x : Fin 8 → Bool) (i : Fin 8), ordered (f x)
    (((rawP.getD i.val 0) &&& mz 0).testBit (rowIndex x)) (x i) := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

lemma targetRow : ∀ x : Fin 8 → Bool, (tz 0).testBit (rowIndex x) = f x := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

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

def binaryGate (d : Bool) (i j : ℕ) : Gate := ⟨bif d then GateOp.or else GateOp.and, [i,j]⟩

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

lemma initialMono {k : ℕ} {S : Finset ℕ} (hs : (S : Set ℕ) ⊆ WZ [] 0)
    (hl : Live Z0 (mz 0) (tz 0) k 0 S) : monoResult k := by
  have h := liveMono hl rfl [] (by simp [monoGates]) (by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := hs ha
    simp only [rawL, List.map_nil, List.append_nil] at hw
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
lemma minimumInputLive {Z q : ℕ}
    (h0 : tz Z ≠ 0) (h1 : tz Z ≠ mz Z)
    (hs : Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z))) :
    ∃ k ≤ q, ∃ t, ∃ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] Z ∧
      Live Z0 (mz Z) (tz Z) k t S ∧
      ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := by
  classical
  have hex : ∃ j, Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := ⟨q,hs⟩
  obtain ⟨k,hk,t,S,hS,hl⟩ := (Nat.find_spec hex).live
  have heq := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) :=
    fun j hj => Nat.find_min hex (by omega)
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ [] Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S :=
    ⟨hl,fun j hj h => lower j hj (h.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w,_,rfl⟩ | h
    · rw [Nat.and_assoc,Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  obtain ⟨hz,ho⟩ := hm.proper hT h0 h1 hbd
  refine ⟨k, hk.trans (Nat.find_min' hex hs),t,S,?_,hl,lower⟩
  intro x hx
  rcases hS hx with h | h
  · exact h
  · simp at h; rcases h with rfl | rfl
    · exact absurd hx hz
    · exact absurd hx ho
namespace BinarySearch
noncomputable section core
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < P.length, ∀ q u, u ≤ t → q + b j + t < k + u →
    ¬ Steps (P.getD j 0) (T &&& P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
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
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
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
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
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
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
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
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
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
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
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
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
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
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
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
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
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
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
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
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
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
    by_cases hkill : a.c.testBit (5*j) = true
    · exact hcl j hj q u (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
    · exact hcl j hj (q+1) (u+1) (by omega) (by dsimp [b'] at hq; omega)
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
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st z (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) z = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) z <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_55705.X → L_meta_55705.X → Bool) → List L_meta_55705.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_55705.X.s e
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
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k t z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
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
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_55705.X → L_meta_55705.X → Bool) → List L_meta_55705.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_55705.X.s e))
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
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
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
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_55705.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_55705.X.s e)) hpb
end sound
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimum {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 16) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl,fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW))⟩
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
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
  set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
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
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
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
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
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
  refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine lower q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx

end BinarySearch
lemma Steps.signCount {m T q u S} (h : Steps m T q u S) : u ≤ q := by
  induction h <;> omega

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
    have hm : Min Z0 (mz z) (tz z) h t S := by
      refine ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl ?_)⟩
      rintro x (hx | hx)
      · exact hS hx
      · exact Or.inr hx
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
  pOk e.1 Q && (e.2+1 ≤ 16) &&
    (e.2 < t || !BinarySearch.chk [] Q e.1 e.2 t FF 1)

lemma checkedGrade {t : ℕ} {before : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (floor : Imp [] e.1 e.2)
    (prior : ∀ x ∈ before, HasGrade t (gradedRow t x))
    (tested : gradeTest t before e = true) : HasGrade t (gradedRow t e) := by
  rcases e with ⟨z,h⟩
  let Q := pr (before.map (gradedRow t)) z
  change pOk z Q && decide (h+1 ≤ 16) && (decide (h < t) || !BinarySearch.chk [] Q z h t FF 1) = true at tested
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at tested
  obtain ⟨⟨hp,hlim⟩,branch⟩ := tested
  have pn := hp
  simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
  obtain ⟨⟨p0,p1⟩,_⟩ := pn
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e,Nat.beq_refl] at h; simp at h
  apply gradeFromFloor floor (nb p0) (nb p1)
  intro S sw hl
  have hm : Min Z0 (mz z) (tz z) h t S :=
    ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl (C_mono sw))⟩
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
open PEqualNP.CircuitLowerBounds
open scoped Classical in
noncomputable def countNot : List Gate → ℕ
  | [] => 0
  | g :: gs => (if g.op = GateOp.not then 1 else 0) + countNot gs

lemma countNotZero (gs : List Gate) (h : ∀ i : Fin gs.length, (gs.get i).op ≠ GateOp.not) : countNot gs = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hn : g.op ≠ GateOp.not := h ⟨0,by simp⟩
    have tail : ∀ i : Fin gs.length, (gs.get i).op ≠ GateOp.not := fun i => h i.succ
    simp [countNot,hn,ih tail]
lemma countNotAtMostOne (gs : List Gate)
    (h : ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j) :
    countNot gs ≤ 1 := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    by_cases hg : g.op = GateOp.not
    · have tail : ∀ i : Fin gs.length, (gs.get i).op ≠ GateOp.not := by
        intro i hi
        have he := h ⟨0,by simp⟩ i.succ hg hi
        have hv := congrArg Fin.val he
        simp at hv
      simp [countNot,hg,countNotZero gs tail]
    · have tail : ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j := by
        intro i j hi hj
        exact Fin.succ_inj.mp (h i.succ j.succ hi hj)
      simpa [countNot,hg] using ih tail

lemma exSteps (m T : ℕ) (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),
    (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    ∃ k u, k ≤ gs.length ∧ u ≤ countNot gs ∧ Steps m T k u S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i,rfl⟩
    exact ⟨0,0,le_rfl,le_rfl,.done (getD_mem hw h0 i)⟩
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → ∃ k u, k ≤ (g::gs).length ∧ u ≤ countNot (g::gs) ∧ Steps m T k u S := by
      intro h
      obtain ⟨k,u,hk,hu,st⟩ := ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append,List.mem_singleton] at hx
        exact hx.elim (hw x) (fun e => e ▸ h)) h0 hm hgs hT
      exact ⟨k,u,by simp; omega,by simp only [countNot]; omega,st⟩
    obtain ⟨k,u,hk,hu,go⟩ := ih (w ++ [gv m w g]) (insert (gv m w g) S) (fun x hx => by
      simp only [List.mem_append,List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inr (hw x hx)
      · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop,_⟩ := hg g List.mem_cons_self
    obtain ⟨o,l⟩ := g
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact ⟨k+1,u,by simpa using hk,by simpa [countNot] using hu,.bi (d := false) (rd i) (rd j) go⟩
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact ⟨k+1,u,by simpa using hk,by simpa [countNot] using hu,.bi (d := true) (rd i) (rd j) go⟩
    · match l with
      | [] => exact stay hm
      | i :: _ => exact ⟨k+1,u+1,by simpa using hk,by simp [countNot]; omega,.un (rd i) go⟩

theorem stepsBridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ y : Fin 8 → Bool, D.eval (List.ofFn y) = f y) :
    ∃ k u, k ≤ D.size ∧ u ≤ countNot D.gates ∧ Steps (mz 0) (tz 0) k u (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 8 → Bool := fun k v => (rawP.getD v.val 0).testBit k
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
      exact (f_bit k).symm
  exact exSteps (mz 0) (tz 0) gates init (C (mz 0) (WZ [] 0))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma compareShort {q u budget : ℕ} (hbudget : budget < 15) (hq : q ≤ budget) (hu : u ≤ 1)
    (st : Steps (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0))) (floor : Imp [] 0 14)
    (no : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] 0 → Live Z0 (mz 0) (tz 0) 14 1 S → False) : monoResult budget := by
  obtain ⟨k,t,S,hk,ht,_,hS,hl⟩ := st.liveCount
  have hlow : 14 ≤ k := by
    by_contra bad
    exact floor k (by omega) (hl.sol.mono le_rfl hS)
  have he : k = 14 := by omega
  subst k
  have hm : Min Z0 (mz 0) (tz 0) 14 t S := by
    refine ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl ?_)⟩
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hT : tz 0 &&& mz 0 = tz 0 := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hbd : ∀ x ∈ S, x &&& mz 0 = x := by
    intro x hx
    rcases hS hx with ⟨w,_,rfl⟩ | c
    · rw [Nat.and_assoc,Nat.and_self]
    · simp at c; rcases c with rfl | rfl <;> simp
  obtain ⟨h0,h1⟩ := hm.proper hT (by decide +kernel) (by decide +kernel) hbd
  have sw : (S : Set ℕ) ⊆ WZ [] 0 := by
    intro x hx
    rcases hS hx with h | c
    · exact h
    · simp at c; rcases c with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  by_cases hz : t = 0
  · subst t
    obtain ⟨gs,out,hg,hlen,valid⟩ := initialMono sw hl
    exact ⟨gs,out,hg,by omega,valid⟩
  · have he : t = 1 := by omega
    exact False.elim (no S sw (he ▸ hl))

theorem targetWithAcceptedFramework (baseFloor : Imp [] 0 14)
    (signedImpossible : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] 0 →
      Live Z0 (mz 0) (tz 0) 14 1 S → False) : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg one hf
  by_cases size : 15 ≤ gates.length
  · exact ⟨CC, 22, by simp [CC], size, fun x => (CC_f x).trans (dec_f x).symm⟩
  · have hD : PEqualNP.MetaComplexity.FanInTwo ⟨gates, o⟩ := by
      intro g h
      refine ⟨?_, (hg g h).2⟩
      rcases (hg g h).1 with e | e | e <;> simp [e]
    obtain ⟨q, u, hq, hu, st⟩ := stepsBridge ⟨gates, o⟩ hD (fun x => (hf x).trans (dec_f x))
    change q ≤ gates.length at hq
    change u ≤ countNot gates at hu
    obtain ⟨gs, out, hm, hlen, eval⟩ := compareShort (by omega) hq (hu.trans (countNotAtMostOne gates one)) st baseFloor signedImpossible
    exact ⟨gs, out, hm, hlen, fun x => (eval x).trans (dec_f x).symm⟩


lemma consFloor {z l} {R : List (ℕ × ℕ)} (h : Imp [] z l) (tail : ∀ e ∈ R, Imp [] e.1 e.2) :
    ∀ e ∈ (z,l)::R, Imp [] e.1 e.2 := by
  intro e he
  rcases List.mem_cons.mp he with rfl | ht
  · exact h
  · exact tail _ ht
lemma consGrade {z l} {R : List (ℕ × ℕ)} (h : HasGrade 1 (z,l)) (tail : ∀ e ∈ R, HasGrade 1 e) :
    ∀ e ∈ (z,l)::R, HasGrade 1 e := by
  intro e he
  rcases List.mem_cons.mp he with rfl | ht
  · exact h
  · exact tail _ ht
def cutsFloor63 : List (ℕ × ℕ) := []
lemma cutsFloorOk63 : ∀ e ∈ cutsFloor63, Imp [] e.1 e.2 := (by simp [cutsFloor63])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt63 : Imp [] 63 1 :=
  imp_okE (e := (63,1)) (Q := cutsFloor63) (Or.inl rfl) (by decide +kernel) cutsFloorOk63

def cutsGrade63 : List (ℕ × ℕ) := []
lemma cutsGradeOk63 : ∀ e ∈ cutsGrade63, HasGrade 1 e := (by simp [cutsGrade63])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt63 : HasGrade 1 (63,1) :=
  checkedGrade (before := cutsGrade63) (e := (63,1)) floorAt63
    (fun e he => by simpa [gradedRow] using cutsGradeOk63 e he) (by decide +kernel)

def cutsFloor95 : List (ℕ × ℕ) := []
lemma cutsFloorOk95 : ∀ e ∈ cutsFloor95, Imp [] e.1 e.2 := (by simp [cutsFloor95])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt95 : Imp [] 95 1 :=
  imp_okE (e := (95,1)) (Q := cutsFloor95) (Or.inl rfl) (by decide +kernel) cutsFloorOk95

def cutsGrade95 : List (ℕ × ℕ) := []
lemma cutsGradeOk95 : ∀ e ∈ cutsGrade95, HasGrade 1 e := (by simp [cutsGrade95])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt95 : HasGrade 1 (95,1) :=
  checkedGrade (before := cutsGrade95) (e := (95,1)) floorAt95
    (fun e he => by simpa [gradedRow] using cutsGradeOk95 e he) (by decide +kernel)

def cutsFloor111 : List (ℕ × ℕ) := []
lemma cutsFloorOk111 : ∀ e ∈ cutsFloor111, Imp [] e.1 e.2 := (by simp [cutsFloor111])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt111 : Imp [] 111 1 :=
  imp_okE (e := (111,1)) (Q := cutsFloor111) (Or.inl rfl) (by decide +kernel) cutsFloorOk111

def cutsGrade111 : List (ℕ × ℕ) := []
lemma cutsGradeOk111 : ∀ e ∈ cutsGrade111, HasGrade 1 e := (by simp [cutsGrade111])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt111 : HasGrade 1 (111,1) :=
  checkedGrade (before := cutsGrade111) (e := (111,1)) floorAt111
    (fun e he => by simpa [gradedRow] using cutsGradeOk111 e he) (by decide +kernel)

def cutsFloor119 : List (ℕ × ℕ) := []
lemma cutsFloorOk119 : ∀ e ∈ cutsFloor119, Imp [] e.1 e.2 := (by simp [cutsFloor119])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt119 : Imp [] 119 1 :=
  imp_okE (e := (119,1)) (Q := cutsFloor119) (Or.inl rfl) (by decide +kernel) cutsFloorOk119

def cutsGrade119 : List (ℕ × ℕ) := []
lemma cutsGradeOk119 : ∀ e ∈ cutsGrade119, HasGrade 1 e := (by simp [cutsGrade119])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt119 : HasGrade 1 (119,1) :=
  checkedGrade (before := cutsGrade119) (e := (119,1)) floorAt119
    (fun e he => by simpa [gradedRow] using cutsGradeOk119 e he) (by decide +kernel)

def cutsFloor123 : List (ℕ × ℕ) := []
lemma cutsFloorOk123 : ∀ e ∈ cutsFloor123, Imp [] e.1 e.2 := (by simp [cutsFloor123])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt123 : Imp [] 123 1 :=
  imp_okE (e := (123,1)) (Q := cutsFloor123) (Or.inl rfl) (by decide +kernel) cutsFloorOk123

def cutsGrade123 : List (ℕ × ℕ) := []
lemma cutsGradeOk123 : ∀ e ∈ cutsGrade123, HasGrade 1 e := (by simp [cutsGrade123])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt123 : HasGrade 1 (123,1) :=
  checkedGrade (before := cutsGrade123) (e := (123,1)) floorAt123
    (fun e he => by simpa [gradedRow] using cutsGradeOk123 e he) (by decide +kernel)

def cutsFloor125 : List (ℕ × ℕ) := []
lemma cutsFloorOk125 : ∀ e ∈ cutsFloor125, Imp [] e.1 e.2 := (by simp [cutsFloor125])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt125 : Imp [] 125 1 :=
  imp_okE (e := (125,1)) (Q := cutsFloor125) (Or.inl rfl) (by decide +kernel) cutsFloorOk125

def cutsGrade125 : List (ℕ × ℕ) := []
lemma cutsGradeOk125 : ∀ e ∈ cutsGrade125, HasGrade 1 e := (by simp [cutsGrade125])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt125 : HasGrade 1 (125,1) :=
  checkedGrade (before := cutsGrade125) (e := (125,1)) floorAt125
    (fun e he => by simpa [gradedRow] using cutsGradeOk125 e he) (by decide +kernel)

def cutsFloor126 : List (ℕ × ℕ) := []
lemma cutsFloorOk126 : ∀ e ∈ cutsFloor126, Imp [] e.1 e.2 := (by simp [cutsFloor126])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt126 : Imp [] 126 1 :=
  imp_okE (e := (126,1)) (Q := cutsFloor126) (Or.inl rfl) (by decide +kernel) cutsFloorOk126

def cutsGrade126 : List (ℕ × ℕ) := []
lemma cutsGradeOk126 : ∀ e ∈ cutsGrade126, HasGrade 1 e := (by simp [cutsGrade126])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt126 : HasGrade 1 (126,1) :=
  checkedGrade (before := cutsGrade126) (e := (126,1)) floorAt126
    (fun e he => by simpa [gradedRow] using cutsGradeOk126 e he) (by decide +kernel)

def cutsFloor159 : List (ℕ × ℕ) := []
lemma cutsFloorOk159 : ∀ e ∈ cutsFloor159, Imp [] e.1 e.2 := (by simp [cutsFloor159])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt159 : Imp [] 159 1 :=
  imp_okE (e := (159,1)) (Q := cutsFloor159) (Or.inl rfl) (by decide +kernel) cutsFloorOk159

def cutsGrade159 : List (ℕ × ℕ) := []
lemma cutsGradeOk159 : ∀ e ∈ cutsGrade159, HasGrade 1 e := (by simp [cutsGrade159])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt159 : HasGrade 1 (159,1) :=
  checkedGrade (before := cutsGrade159) (e := (159,1)) floorAt159
    (fun e he => by simpa [gradedRow] using cutsGradeOk159 e he) (by decide +kernel)

def cutsFloor175 : List (ℕ × ℕ) := []
lemma cutsFloorOk175 : ∀ e ∈ cutsFloor175, Imp [] e.1 e.2 := (by simp [cutsFloor175])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt175 : Imp [] 175 1 :=
  imp_okE (e := (175,1)) (Q := cutsFloor175) (Or.inl rfl) (by decide +kernel) cutsFloorOk175

def cutsGrade175 : List (ℕ × ℕ) := []
lemma cutsGradeOk175 : ∀ e ∈ cutsGrade175, HasGrade 1 e := (by simp [cutsGrade175])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt175 : HasGrade 1 (175,1) :=
  checkedGrade (before := cutsGrade175) (e := (175,1)) floorAt175
    (fun e he => by simpa [gradedRow] using cutsGradeOk175 e he) (by decide +kernel)

def cutsFloor183 : List (ℕ × ℕ) := []
lemma cutsFloorOk183 : ∀ e ∈ cutsFloor183, Imp [] e.1 e.2 := (by simp [cutsFloor183])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt183 : Imp [] 183 1 :=
  imp_okE (e := (183,1)) (Q := cutsFloor183) (Or.inl rfl) (by decide +kernel) cutsFloorOk183

def cutsGrade183 : List (ℕ × ℕ) := []
lemma cutsGradeOk183 : ∀ e ∈ cutsGrade183, HasGrade 1 e := (by simp [cutsGrade183])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt183 : HasGrade 1 (183,1) :=
  checkedGrade (before := cutsGrade183) (e := (183,1)) floorAt183
    (fun e he => by simpa [gradedRow] using cutsGradeOk183 e he) (by decide +kernel)

def cutsFloor187 : List (ℕ × ℕ) := []
lemma cutsFloorOk187 : ∀ e ∈ cutsFloor187, Imp [] e.1 e.2 := (by simp [cutsFloor187])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt187 : Imp [] 187 1 :=
  imp_okE (e := (187,1)) (Q := cutsFloor187) (Or.inl rfl) (by decide +kernel) cutsFloorOk187

def cutsGrade187 : List (ℕ × ℕ) := []
lemma cutsGradeOk187 : ∀ e ∈ cutsGrade187, HasGrade 1 e := (by simp [cutsGrade187])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt187 : HasGrade 1 (187,1) :=
  checkedGrade (before := cutsGrade187) (e := (187,1)) floorAt187
    (fun e he => by simpa [gradedRow] using cutsGradeOk187 e he) (by decide +kernel)

def cutsFloor190 : List (ℕ × ℕ) := []
lemma cutsFloorOk190 : ∀ e ∈ cutsFloor190, Imp [] e.1 e.2 := (by simp [cutsFloor190])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt190 : Imp [] 190 1 :=
  imp_okE (e := (190,1)) (Q := cutsFloor190) (Or.inl rfl) (by decide +kernel) cutsFloorOk190

def cutsGrade190 : List (ℕ × ℕ) := []
lemma cutsGradeOk190 : ∀ e ∈ cutsGrade190, HasGrade 1 e := (by simp [cutsGrade190])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt190 : HasGrade 1 (190,1) :=
  checkedGrade (before := cutsGrade190) (e := (190,1)) floorAt190
    (fun e he => by simpa [gradedRow] using cutsGradeOk190 e he) (by decide +kernel)

def cutsFloor207 : List (ℕ × ℕ) := []
lemma cutsFloorOk207 : ∀ e ∈ cutsFloor207, Imp [] e.1 e.2 := (by simp [cutsFloor207])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt207 : Imp [] 207 1 :=
  imp_okE (e := (207,1)) (Q := cutsFloor207) (Or.inl rfl) (by decide +kernel) cutsFloorOk207

def cutsGrade207 : List (ℕ × ℕ) := []
lemma cutsGradeOk207 : ∀ e ∈ cutsGrade207, HasGrade 1 e := (by simp [cutsGrade207])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt207 : HasGrade 1 (207,1) :=
  checkedGrade (before := cutsGrade207) (e := (207,1)) floorAt207
    (fun e he => by simpa [gradedRow] using cutsGradeOk207 e he) (by decide +kernel)

def cutsFloor215 : List (ℕ × ℕ) := []
lemma cutsFloorOk215 : ∀ e ∈ cutsFloor215, Imp [] e.1 e.2 := (by simp [cutsFloor215])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt215 : Imp [] 215 1 :=
  imp_okE (e := (215,1)) (Q := cutsFloor215) (Or.inl rfl) (by decide +kernel) cutsFloorOk215

def cutsGrade215 : List (ℕ × ℕ) := []
lemma cutsGradeOk215 : ∀ e ∈ cutsGrade215, HasGrade 1 e := (by simp [cutsGrade215])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt215 : HasGrade 1 (215,1) :=
  checkedGrade (before := cutsGrade215) (e := (215,1)) floorAt215
    (fun e he => by simpa [gradedRow] using cutsGradeOk215 e he) (by decide +kernel)

def cutsFloor219 : List (ℕ × ℕ) := []
lemma cutsFloorOk219 : ∀ e ∈ cutsFloor219, Imp [] e.1 e.2 := (by simp [cutsFloor219])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt219 : Imp [] 219 1 :=
  imp_okE (e := (219,1)) (Q := cutsFloor219) (Or.inl rfl) (by decide +kernel) cutsFloorOk219

def cutsGrade219 : List (ℕ × ℕ) := []
lemma cutsGradeOk219 : ∀ e ∈ cutsGrade219, HasGrade 1 e := (by simp [cutsGrade219])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt219 : HasGrade 1 (219,1) :=
  checkedGrade (before := cutsGrade219) (e := (219,1)) floorAt219
    (fun e he => by simpa [gradedRow] using cutsGradeOk219 e he) (by decide +kernel)

def cutsFloor222 : List (ℕ × ℕ) := []
lemma cutsFloorOk222 : ∀ e ∈ cutsFloor222, Imp [] e.1 e.2 := (by simp [cutsFloor222])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt222 : Imp [] 222 1 :=
  imp_okE (e := (222,1)) (Q := cutsFloor222) (Or.inl rfl) (by decide +kernel) cutsFloorOk222

def cutsGrade222 : List (ℕ × ℕ) := []
lemma cutsGradeOk222 : ∀ e ∈ cutsGrade222, HasGrade 1 e := (by simp [cutsGrade222])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt222 : HasGrade 1 (222,1) :=
  checkedGrade (before := cutsGrade222) (e := (222,1)) floorAt222
    (fun e he => by simpa [gradedRow] using cutsGradeOk222 e he) (by decide +kernel)

def cutsFloor231 : List (ℕ × ℕ) := []
lemma cutsFloorOk231 : ∀ e ∈ cutsFloor231, Imp [] e.1 e.2 := (by simp [cutsFloor231])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt231 : Imp [] 231 1 :=
  imp_okE (e := (231,1)) (Q := cutsFloor231) (Or.inl rfl) (by decide +kernel) cutsFloorOk231

def cutsGrade231 : List (ℕ × ℕ) := []
lemma cutsGradeOk231 : ∀ e ∈ cutsGrade231, HasGrade 1 e := (by simp [cutsGrade231])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt231 : HasGrade 1 (231,1) :=
  checkedGrade (before := cutsGrade231) (e := (231,1)) floorAt231
    (fun e he => by simpa [gradedRow] using cutsGradeOk231 e he) (by decide +kernel)

def cutsFloor237 : List (ℕ × ℕ) := []
lemma cutsFloorOk237 : ∀ e ∈ cutsFloor237, Imp [] e.1 e.2 := (by simp [cutsFloor237])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt237 : Imp [] 237 1 :=
  imp_okE (e := (237,1)) (Q := cutsFloor237) (Or.inl rfl) (by decide +kernel) cutsFloorOk237

def cutsGrade237 : List (ℕ × ℕ) := []
lemma cutsGradeOk237 : ∀ e ∈ cutsGrade237, HasGrade 1 e := (by simp [cutsGrade237])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt237 : HasGrade 1 (237,1) :=
  checkedGrade (before := cutsGrade237) (e := (237,1)) floorAt237
    (fun e he => by simpa [gradedRow] using cutsGradeOk237 e he) (by decide +kernel)

def cutsFloor238 : List (ℕ × ℕ) := []
lemma cutsFloorOk238 : ∀ e ∈ cutsFloor238, Imp [] e.1 e.2 := (by simp [cutsFloor238])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt238 : Imp [] 238 1 :=
  imp_okE (e := (238,1)) (Q := cutsFloor238) (Or.inl rfl) (by decide +kernel) cutsFloorOk238

def cutsGrade238 : List (ℕ × ℕ) := []
lemma cutsGradeOk238 : ∀ e ∈ cutsGrade238, HasGrade 1 e := (by simp [cutsGrade238])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt238 : HasGrade 1 (238,1) :=
  checkedGrade (before := cutsGrade238) (e := (238,1)) floorAt238
    (fun e he => by simpa [gradedRow] using cutsGradeOk238 e he) (by decide +kernel)

def cutsFloor245 : List (ℕ × ℕ) := []
lemma cutsFloorOk245 : ∀ e ∈ cutsFloor245, Imp [] e.1 e.2 := (by simp [cutsFloor245])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt245 : Imp [] 245 1 :=
  imp_okE (e := (245,1)) (Q := cutsFloor245) (Or.inl rfl) (by decide +kernel) cutsFloorOk245

def cutsGrade245 : List (ℕ × ℕ) := []
lemma cutsGradeOk245 : ∀ e ∈ cutsGrade245, HasGrade 1 e := (by simp [cutsGrade245])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt245 : HasGrade 1 (245,1) :=
  checkedGrade (before := cutsGrade245) (e := (245,1)) floorAt245
    (fun e he => by simpa [gradedRow] using cutsGradeOk245 e he) (by decide +kernel)

def cutsFloor246 : List (ℕ × ℕ) := []
lemma cutsFloorOk246 : ∀ e ∈ cutsFloor246, Imp [] e.1 e.2 := (by simp [cutsFloor246])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt246 : Imp [] 246 1 :=
  imp_okE (e := (246,1)) (Q := cutsFloor246) (Or.inl rfl) (by decide +kernel) cutsFloorOk246

def cutsGrade246 : List (ℕ × ℕ) := []
lemma cutsGradeOk246 : ∀ e ∈ cutsGrade246, HasGrade 1 e := (by simp [cutsGrade246])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt246 : HasGrade 1 (246,1) :=
  checkedGrade (before := cutsGrade246) (e := (246,1)) floorAt246
    (fun e he => by simpa [gradedRow] using cutsGradeOk246 e he) (by decide +kernel)

def cutsFloor31 : List (ℕ × ℕ) := []
lemma cutsFloorOk31 : ∀ e ∈ cutsFloor31, Imp [] e.1 e.2 := (by simp [cutsFloor31])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt31 : Imp [] 31 4 :=
  imp_okE (e := (31,4)) (Q := cutsFloor31) (Or.inl rfl) (by decide +kernel) cutsFloorOk31

def cutsGrade31 : List (ℕ × ℕ) := []
lemma cutsGradeOk31 : ∀ e ∈ cutsGrade31, HasGrade 1 e := (by simp [cutsGrade31])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt31 : HasGrade 1 (31,4) :=
  checkedGrade (before := cutsGrade31) (e := (31,4)) floorAt31
    (fun e he => by simpa [gradedRow] using cutsGradeOk31 e he) (by decide +kernel)

def cutsFloor47 : List (ℕ × ℕ) := []
lemma cutsFloorOk47 : ∀ e ∈ cutsFloor47, Imp [] e.1 e.2 := (by simp [cutsFloor47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt47 : Imp [] 47 4 :=
  imp_okE (e := (47,4)) (Q := cutsFloor47) (Or.inl rfl) (by decide +kernel) cutsFloorOk47

def cutsGrade47 : List (ℕ × ℕ) := []
lemma cutsGradeOk47 : ∀ e ∈ cutsGrade47, HasGrade 1 e := (by simp [cutsGrade47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt47 : HasGrade 1 (47,4) :=
  checkedGrade (before := cutsGrade47) (e := (47,4)) floorAt47
    (fun e he => by simpa [gradedRow] using cutsGradeOk47 e he) (by decide +kernel)

def cutsFloor55 : List (ℕ × ℕ) := []
lemma cutsFloorOk55 : ∀ e ∈ cutsFloor55, Imp [] e.1 e.2 := (by simp [cutsFloor55])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt55 : Imp [] 55 4 :=
  imp_okE (e := (55,4)) (Q := cutsFloor55) (Or.inl rfl) (by decide +kernel) cutsFloorOk55

def cutsGrade55 : List (ℕ × ℕ) := []
lemma cutsGradeOk55 : ∀ e ∈ cutsGrade55, HasGrade 1 e := (by simp [cutsGrade55])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt55 : HasGrade 1 (55,4) :=
  checkedGrade (before := cutsGrade55) (e := (55,4)) floorAt55
    (fun e he => by simpa [gradedRow] using cutsGradeOk55 e he) (by decide +kernel)

def cutsFloor59 : List (ℕ × ℕ) := []
lemma cutsFloorOk59 : ∀ e ∈ cutsFloor59, Imp [] e.1 e.2 := (by simp [cutsFloor59])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt59 : Imp [] 59 4 :=
  imp_okE (e := (59,4)) (Q := cutsFloor59) (Or.inl rfl) (by decide +kernel) cutsFloorOk59

def cutsGrade59 : List (ℕ × ℕ) := []
lemma cutsGradeOk59 : ∀ e ∈ cutsGrade59, HasGrade 1 e := (by simp [cutsGrade59])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt59 : HasGrade 1 (59,4) :=
  checkedGrade (before := cutsGrade59) (e := (59,4)) floorAt59
    (fun e he => by simpa [gradedRow] using cutsGradeOk59 e he) (by decide +kernel)

def cutsFloor61 : List (ℕ × ℕ) := []
lemma cutsFloorOk61 : ∀ e ∈ cutsFloor61, Imp [] e.1 e.2 := (by simp [cutsFloor61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt61 : Imp [] 61 2 :=
  imp_okE (e := (61,2)) (Q := cutsFloor61) (Or.inl rfl) (by decide +kernel) cutsFloorOk61

def cutsGrade61 : List (ℕ × ℕ) := []
lemma cutsGradeOk61 : ∀ e ∈ cutsGrade61, HasGrade 1 e := (by simp [cutsGrade61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt61 : HasGrade 1 (61,2) :=
  checkedGrade (before := cutsGrade61) (e := (61,2)) floorAt61
    (fun e he => by simpa [gradedRow] using cutsGradeOk61 e he) (by decide +kernel)

def cutsFloor62 : List (ℕ × ℕ) := []
lemma cutsFloorOk62 : ∀ e ∈ cutsFloor62, Imp [] e.1 e.2 := (by simp [cutsFloor62])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt62 : Imp [] 62 4 :=
  imp_okE (e := (62,4)) (Q := cutsFloor62) (Or.inl rfl) (by decide +kernel) cutsFloorOk62

def cutsGrade62 : List (ℕ × ℕ) := []
lemma cutsGradeOk62 : ∀ e ∈ cutsGrade62, HasGrade 1 e := (by simp [cutsGrade62])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt62 : HasGrade 1 (62,4) :=
  checkedGrade (before := cutsGrade62) (e := (62,4)) floorAt62
    (fun e he => by simpa [gradedRow] using cutsGradeOk62 e he) (by decide +kernel)

def cutsFloor79 : List (ℕ × ℕ) := []
lemma cutsFloorOk79 : ∀ e ∈ cutsFloor79, Imp [] e.1 e.2 := (by simp [cutsFloor79])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt79 : Imp [] 79 4 :=
  imp_okE (e := (79,4)) (Q := cutsFloor79) (Or.inl rfl) (by decide +kernel) cutsFloorOk79

def cutsGrade79 : List (ℕ × ℕ) := []
lemma cutsGradeOk79 : ∀ e ∈ cutsGrade79, HasGrade 1 e := (by simp [cutsGrade79])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt79 : HasGrade 1 (79,4) :=
  checkedGrade (before := cutsGrade79) (e := (79,4)) floorAt79
    (fun e he => by simpa [gradedRow] using cutsGradeOk79 e he) (by decide +kernel)

def cutsFloor87 : List (ℕ × ℕ) := []
lemma cutsFloorOk87 : ∀ e ∈ cutsFloor87, Imp [] e.1 e.2 := (by simp [cutsFloor87])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt87 : Imp [] 87 4 :=
  imp_okE (e := (87,4)) (Q := cutsFloor87) (Or.inl rfl) (by decide +kernel) cutsFloorOk87

def cutsGrade87 : List (ℕ × ℕ) := []
lemma cutsGradeOk87 : ∀ e ∈ cutsGrade87, HasGrade 1 e := (by simp [cutsGrade87])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt87 : HasGrade 1 (87,4) :=
  checkedGrade (before := cutsGrade87) (e := (87,4)) floorAt87
    (fun e he => by simpa [gradedRow] using cutsGradeOk87 e he) (by decide +kernel)

def cutsFloor91 : List (ℕ × ℕ) := []
lemma cutsFloorOk91 : ∀ e ∈ cutsFloor91, Imp [] e.1 e.2 := (by simp [cutsFloor91])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt91 : Imp [] 91 4 :=
  imp_okE (e := (91,4)) (Q := cutsFloor91) (Or.inl rfl) (by decide +kernel) cutsFloorOk91

def cutsGrade91 : List (ℕ × ℕ) := []
lemma cutsGradeOk91 : ∀ e ∈ cutsGrade91, HasGrade 1 e := (by simp [cutsGrade91])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt91 : HasGrade 1 (91,4) :=
  checkedGrade (before := cutsGrade91) (e := (91,4)) floorAt91
    (fun e he => by simpa [gradedRow] using cutsGradeOk91 e he) (by decide +kernel)

def cutsFloor93 : List (ℕ × ℕ) := []
lemma cutsFloorOk93 : ∀ e ∈ cutsFloor93, Imp [] e.1 e.2 := (by simp [cutsFloor93])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt93 : Imp [] 93 2 :=
  imp_okE (e := (93,2)) (Q := cutsFloor93) (Or.inl rfl) (by decide +kernel) cutsFloorOk93

def cutsGrade93 : List (ℕ × ℕ) := []
lemma cutsGradeOk93 : ∀ e ∈ cutsGrade93, HasGrade 1 e := (by simp [cutsGrade93])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt93 : HasGrade 1 (93,2) :=
  checkedGrade (before := cutsGrade93) (e := (93,2)) floorAt93
    (fun e he => by simpa [gradedRow] using cutsGradeOk93 e he) (by decide +kernel)

def cutsFloor94 : List (ℕ × ℕ) := []
lemma cutsFloorOk94 : ∀ e ∈ cutsFloor94, Imp [] e.1 e.2 := (by simp [cutsFloor94])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt94 : Imp [] 94 4 :=
  imp_okE (e := (94,4)) (Q := cutsFloor94) (Or.inl rfl) (by decide +kernel) cutsFloorOk94

def cutsGrade94 : List (ℕ × ℕ) := []
lemma cutsGradeOk94 : ∀ e ∈ cutsGrade94, HasGrade 1 e := (by simp [cutsGrade94])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt94 : HasGrade 1 (94,4) :=
  checkedGrade (before := cutsGrade94) (e := (94,4)) floorAt94
    (fun e he => by simpa [gradedRow] using cutsGradeOk94 e he) (by decide +kernel)

def cutsFloor103 : List (ℕ × ℕ) := []
lemma cutsFloorOk103 : ∀ e ∈ cutsFloor103, Imp [] e.1 e.2 := (by simp [cutsFloor103])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt103 : Imp [] 103 4 :=
  imp_okE (e := (103,4)) (Q := cutsFloor103) (Or.inl rfl) (by decide +kernel) cutsFloorOk103

def cutsGrade103 : List (ℕ × ℕ) := []
lemma cutsGradeOk103 : ∀ e ∈ cutsGrade103, HasGrade 1 e := (by simp [cutsGrade103])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt103 : HasGrade 1 (103,4) :=
  checkedGrade (before := cutsGrade103) (e := (103,4)) floorAt103
    (fun e he => by simpa [gradedRow] using cutsGradeOk103 e he) (by decide +kernel)

def cutsFloor107 : List (ℕ × ℕ) := []
lemma cutsFloorOk107 : ∀ e ∈ cutsFloor107, Imp [] e.1 e.2 := (by simp [cutsFloor107])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt107 : Imp [] 107 2 :=
  imp_okE (e := (107,2)) (Q := cutsFloor107) (Or.inl rfl) (by decide +kernel) cutsFloorOk107

def cutsGrade107 : List (ℕ × ℕ) := []
lemma cutsGradeOk107 : ∀ e ∈ cutsGrade107, HasGrade 1 e := (by simp [cutsGrade107])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt107 : HasGrade 1 (107,2) :=
  checkedGrade (before := cutsGrade107) (e := (107,2)) floorAt107
    (fun e he => by simpa [gradedRow] using cutsGradeOk107 e he) (by decide +kernel)

def cutsFloor109 : List (ℕ × ℕ) := []
lemma cutsFloorOk109 : ∀ e ∈ cutsFloor109, Imp [] e.1 e.2 := (by simp [cutsFloor109])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt109 : Imp [] 109 4 :=
  imp_okE (e := (109,4)) (Q := cutsFloor109) (Or.inl rfl) (by decide +kernel) cutsFloorOk109

def cutsGrade109 : List (ℕ × ℕ) := []
lemma cutsGradeOk109 : ∀ e ∈ cutsGrade109, HasGrade 1 e := (by simp [cutsGrade109])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt109 : HasGrade 1 (109,4) :=
  checkedGrade (before := cutsGrade109) (e := (109,4)) floorAt109
    (fun e he => by simpa [gradedRow] using cutsGradeOk109 e he) (by decide +kernel)

def cutsFloor110 : List (ℕ × ℕ) := []
lemma cutsFloorOk110 : ∀ e ∈ cutsFloor110, Imp [] e.1 e.2 := (by simp [cutsFloor110])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt110 : Imp [] 110 4 :=
  imp_okE (e := (110,4)) (Q := cutsFloor110) (Or.inl rfl) (by decide +kernel) cutsFloorOk110

def cutsGrade110 : List (ℕ × ℕ) := []
lemma cutsGradeOk110 : ∀ e ∈ cutsGrade110, HasGrade 1 e := (by simp [cutsGrade110])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt110 : HasGrade 1 (110,4) :=
  checkedGrade (before := cutsGrade110) (e := (110,4)) floorAt110
    (fun e he => by simpa [gradedRow] using cutsGradeOk110 e he) (by decide +kernel)

def cutsFloor115 : List (ℕ × ℕ) := []
lemma cutsFloorOk115 : ∀ e ∈ cutsFloor115, Imp [] e.1 e.2 := (by simp [cutsFloor115])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt115 : Imp [] 115 2 :=
  imp_okE (e := (115,2)) (Q := cutsFloor115) (Or.inl rfl) (by decide +kernel) cutsFloorOk115

def cutsGrade115 : List (ℕ × ℕ) := []
lemma cutsGradeOk115 : ∀ e ∈ cutsGrade115, HasGrade 1 e := (by simp [cutsGrade115])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt115 : HasGrade 1 (115,2) :=
  checkedGrade (before := cutsGrade115) (e := (115,2)) floorAt115
    (fun e he => by simpa [gradedRow] using cutsGradeOk115 e he) (by decide +kernel)

def cutsFloor117 : List (ℕ × ℕ) := []
lemma cutsFloorOk117 : ∀ e ∈ cutsFloor117, Imp [] e.1 e.2 := (by simp [cutsFloor117])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt117 : Imp [] 117 4 :=
  imp_okE (e := (117,4)) (Q := cutsFloor117) (Or.inl rfl) (by decide +kernel) cutsFloorOk117

def cutsGrade117 : List (ℕ × ℕ) := []
lemma cutsGradeOk117 : ∀ e ∈ cutsGrade117, HasGrade 1 e := (by simp [cutsGrade117])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt117 : HasGrade 1 (117,4) :=
  checkedGrade (before := cutsGrade117) (e := (117,4)) floorAt117
    (fun e he => by simpa [gradedRow] using cutsGradeOk117 e he) (by decide +kernel)

def cutsFloor118 : List (ℕ × ℕ) := []
lemma cutsFloorOk118 : ∀ e ∈ cutsFloor118, Imp [] e.1 e.2 := (by simp [cutsFloor118])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt118 : Imp [] 118 4 :=
  imp_okE (e := (118,4)) (Q := cutsFloor118) (Or.inl rfl) (by decide +kernel) cutsFloorOk118

def cutsGrade118 : List (ℕ × ℕ) := []
lemma cutsGradeOk118 : ∀ e ∈ cutsGrade118, HasGrade 1 e := (by simp [cutsGrade118])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt118 : HasGrade 1 (118,4) :=
  checkedGrade (before := cutsGrade118) (e := (118,4)) floorAt118
    (fun e he => by simpa [gradedRow] using cutsGradeOk118 e he) (by decide +kernel)

def cutsFloor121 : List (ℕ × ℕ) := []
lemma cutsFloorOk121 : ∀ e ∈ cutsFloor121, Imp [] e.1 e.2 := (by simp [cutsFloor121])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt121 : Imp [] 121 2 :=
  imp_okE (e := (121,2)) (Q := cutsFloor121) (Or.inl rfl) (by decide +kernel) cutsFloorOk121

def cutsGrade121 : List (ℕ × ℕ) := []
lemma cutsGradeOk121 : ∀ e ∈ cutsGrade121, HasGrade 1 e := (by simp [cutsGrade121])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt121 : HasGrade 1 (121,2) :=
  checkedGrade (before := cutsGrade121) (e := (121,2)) floorAt121
    (fun e he => by simpa [gradedRow] using cutsGradeOk121 e he) (by decide +kernel)

def cutsFloor122 : List (ℕ × ℕ) := []
lemma cutsFloorOk122 : ∀ e ∈ cutsFloor122, Imp [] e.1 e.2 := (by simp [cutsFloor122])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt122 : Imp [] 122 2 :=
  imp_okE (e := (122,2)) (Q := cutsFloor122) (Or.inl rfl) (by decide +kernel) cutsFloorOk122

def cutsGrade122 : List (ℕ × ℕ) := []
lemma cutsGradeOk122 : ∀ e ∈ cutsGrade122, HasGrade 1 e := (by simp [cutsGrade122])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt122 : HasGrade 1 (122,2) :=
  checkedGrade (before := cutsGrade122) (e := (122,2)) floorAt122
    (fun e he => by simpa [gradedRow] using cutsGradeOk122 e he) (by decide +kernel)

def cutsFloor124 : List (ℕ × ℕ) := []
lemma cutsFloorOk124 : ∀ e ∈ cutsFloor124, Imp [] e.1 e.2 := (by simp [cutsFloor124])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt124 : Imp [] 124 2 :=
  imp_okE (e := (124,2)) (Q := cutsFloor124) (Or.inl rfl) (by decide +kernel) cutsFloorOk124

def cutsGrade124 : List (ℕ × ℕ) := []
lemma cutsGradeOk124 : ∀ e ∈ cutsGrade124, HasGrade 1 e := (by simp [cutsGrade124])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt124 : HasGrade 1 (124,2) :=
  checkedGrade (before := cutsGrade124) (e := (124,2)) floorAt124
    (fun e he => by simpa [gradedRow] using cutsGradeOk124 e he) (by decide +kernel)

def cutsFloor143 : List (ℕ × ℕ) := []
lemma cutsFloorOk143 : ∀ e ∈ cutsFloor143, Imp [] e.1 e.2 := (by simp [cutsFloor143])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt143 : Imp [] 143 4 :=
  imp_okE (e := (143,4)) (Q := cutsFloor143) (Or.inl rfl) (by decide +kernel) cutsFloorOk143

def cutsGrade143 : List (ℕ × ℕ) := []
lemma cutsGradeOk143 : ∀ e ∈ cutsGrade143, HasGrade 1 e := (by simp [cutsGrade143])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt143 : HasGrade 1 (143,4) :=
  checkedGrade (before := cutsGrade143) (e := (143,4)) floorAt143
    (fun e he => by simpa [gradedRow] using cutsGradeOk143 e he) (by decide +kernel)

def cutsFloor151 : List (ℕ × ℕ) := []
lemma cutsFloorOk151 : ∀ e ∈ cutsFloor151, Imp [] e.1 e.2 := (by simp [cutsFloor151])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt151 : Imp [] 151 4 :=
  imp_okE (e := (151,4)) (Q := cutsFloor151) (Or.inl rfl) (by decide +kernel) cutsFloorOk151

def cutsGrade151 : List (ℕ × ℕ) := []
lemma cutsGradeOk151 : ∀ e ∈ cutsGrade151, HasGrade 1 e := (by simp [cutsGrade151])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt151 : HasGrade 1 (151,4) :=
  checkedGrade (before := cutsGrade151) (e := (151,4)) floorAt151
    (fun e he => by simpa [gradedRow] using cutsGradeOk151 e he) (by decide +kernel)

def cutsFloor155 : List (ℕ × ℕ) := []
lemma cutsFloorOk155 : ∀ e ∈ cutsFloor155, Imp [] e.1 e.2 := (by simp [cutsFloor155])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt155 : Imp [] 155 4 :=
  imp_okE (e := (155,4)) (Q := cutsFloor155) (Or.inl rfl) (by decide +kernel) cutsFloorOk155

def cutsGrade155 : List (ℕ × ℕ) := []
lemma cutsGradeOk155 : ∀ e ∈ cutsGrade155, HasGrade 1 e := (by simp [cutsGrade155])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt155 : HasGrade 1 (155,4) :=
  checkedGrade (before := cutsGrade155) (e := (155,4)) floorAt155
    (fun e he => by simpa [gradedRow] using cutsGradeOk155 e he) (by decide +kernel)

def cutsFloor158 : List (ℕ × ℕ) := []
lemma cutsFloorOk158 : ∀ e ∈ cutsFloor158, Imp [] e.1 e.2 := (by simp [cutsFloor158])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt158 : Imp [] 158 4 :=
  imp_okE (e := (158,4)) (Q := cutsFloor158) (Or.inl rfl) (by decide +kernel) cutsFloorOk158

def cutsGrade158 : List (ℕ × ℕ) := []
lemma cutsGradeOk158 : ∀ e ∈ cutsGrade158, HasGrade 1 e := (by simp [cutsGrade158])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt158 : HasGrade 1 (158,4) :=
  checkedGrade (before := cutsGrade158) (e := (158,4)) floorAt158
    (fun e he => by simpa [gradedRow] using cutsGradeOk158 e he) (by decide +kernel)

def cutsFloor167 : List (ℕ × ℕ) := []
lemma cutsFloorOk167 : ∀ e ∈ cutsFloor167, Imp [] e.1 e.2 := (by simp [cutsFloor167])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt167 : Imp [] 167 4 :=
  imp_okE (e := (167,4)) (Q := cutsFloor167) (Or.inl rfl) (by decide +kernel) cutsFloorOk167

def cutsGrade167 : List (ℕ × ℕ) := []
lemma cutsGradeOk167 : ∀ e ∈ cutsGrade167, HasGrade 1 e := (by simp [cutsGrade167])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt167 : HasGrade 1 (167,4) :=
  checkedGrade (before := cutsGrade167) (e := (167,4)) floorAt167
    (fun e he => by simpa [gradedRow] using cutsGradeOk167 e he) (by decide +kernel)

def cutsFloor171 : List (ℕ × ℕ) := []
lemma cutsFloorOk171 : ∀ e ∈ cutsFloor171, Imp [] e.1 e.2 := (by simp [cutsFloor171])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt171 : Imp [] 171 2 :=
  imp_okE (e := (171,2)) (Q := cutsFloor171) (Or.inl rfl) (by decide +kernel) cutsFloorOk171

def cutsGrade171 : List (ℕ × ℕ) := []
lemma cutsGradeOk171 : ∀ e ∈ cutsGrade171, HasGrade 1 e := (by simp [cutsGrade171])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt171 : HasGrade 1 (171,2) :=
  checkedGrade (before := cutsGrade171) (e := (171,2)) floorAt171
    (fun e he => by simpa [gradedRow] using cutsGradeOk171 e he) (by decide +kernel)

def cutsFloor173 : List (ℕ × ℕ) := []
lemma cutsFloorOk173 : ∀ e ∈ cutsFloor173, Imp [] e.1 e.2 := (by simp [cutsFloor173])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt173 : Imp [] 173 2 :=
  imp_okE (e := (173,2)) (Q := cutsFloor173) (Or.inl rfl) (by decide +kernel) cutsFloorOk173

def cutsGrade173 : List (ℕ × ℕ) := []
lemma cutsGradeOk173 : ∀ e ∈ cutsGrade173, HasGrade 1 e := (by simp [cutsGrade173])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt173 : HasGrade 1 (173,2) :=
  checkedGrade (before := cutsGrade173) (e := (173,2)) floorAt173
    (fun e he => by simpa [gradedRow] using cutsGradeOk173 e he) (by decide +kernel)

def cutsFloor174 : List (ℕ × ℕ) := []
lemma cutsFloorOk174 : ∀ e ∈ cutsFloor174, Imp [] e.1 e.2 := (by simp [cutsFloor174])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt174 : Imp [] 174 4 :=
  imp_okE (e := (174,4)) (Q := cutsFloor174) (Or.inl rfl) (by decide +kernel) cutsFloorOk174

def cutsGrade174 : List (ℕ × ℕ) := []
lemma cutsGradeOk174 : ∀ e ∈ cutsGrade174, HasGrade 1 e := (by simp [cutsGrade174])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt174 : HasGrade 1 (174,4) :=
  checkedGrade (before := cutsGrade174) (e := (174,4)) floorAt174
    (fun e he => by simpa [gradedRow] using cutsGradeOk174 e he) (by decide +kernel)

def cutsFloor179 : List (ℕ × ℕ) := []
lemma cutsFloorOk179 : ∀ e ∈ cutsFloor179, Imp [] e.1 e.2 := (by simp [cutsFloor179])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt179 : Imp [] 179 2 :=
  imp_okE (e := (179,2)) (Q := cutsFloor179) (Or.inl rfl) (by decide +kernel) cutsFloorOk179

def cutsGrade179 : List (ℕ × ℕ) := []
lemma cutsGradeOk179 : ∀ e ∈ cutsGrade179, HasGrade 1 e := (by simp [cutsGrade179])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt179 : HasGrade 1 (179,2) :=
  checkedGrade (before := cutsGrade179) (e := (179,2)) floorAt179
    (fun e he => by simpa [gradedRow] using cutsGradeOk179 e he) (by decide +kernel)

def cutsFloor181 : List (ℕ × ℕ) := []
lemma cutsFloorOk181 : ∀ e ∈ cutsFloor181, Imp [] e.1 e.2 := (by simp [cutsFloor181])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt181 : Imp [] 181 2 :=
  imp_okE (e := (181,2)) (Q := cutsFloor181) (Or.inl rfl) (by decide +kernel) cutsFloorOk181

def cutsGrade181 : List (ℕ × ℕ) := []
lemma cutsGradeOk181 : ∀ e ∈ cutsGrade181, HasGrade 1 e := (by simp [cutsGrade181])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt181 : HasGrade 1 (181,2) :=
  checkedGrade (before := cutsGrade181) (e := (181,2)) floorAt181
    (fun e he => by simpa [gradedRow] using cutsGradeOk181 e he) (by decide +kernel)

def cutsFloor182 : List (ℕ × ℕ) := []
lemma cutsFloorOk182 : ∀ e ∈ cutsFloor182, Imp [] e.1 e.2 := (by simp [cutsFloor182])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt182 : Imp [] 182 4 :=
  imp_okE (e := (182,4)) (Q := cutsFloor182) (Or.inl rfl) (by decide +kernel) cutsFloorOk182

def cutsGrade182 : List (ℕ × ℕ) := []
lemma cutsGradeOk182 : ∀ e ∈ cutsGrade182, HasGrade 1 e := (by simp [cutsGrade182])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt182 : HasGrade 1 (182,4) :=
  checkedGrade (before := cutsGrade182) (e := (182,4)) floorAt182
    (fun e he => by simpa [gradedRow] using cutsGradeOk182 e he) (by decide +kernel)

def cutsFloor186 : List (ℕ × ℕ) := []
lemma cutsFloorOk186 : ∀ e ∈ cutsFloor186, Imp [] e.1 e.2 := (by simp [cutsFloor186])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt186 : Imp [] 186 2 :=
  imp_okE (e := (186,2)) (Q := cutsFloor186) (Or.inl rfl) (by decide +kernel) cutsFloorOk186

def cutsGrade186 : List (ℕ × ℕ) := []
lemma cutsGradeOk186 : ∀ e ∈ cutsGrade186, HasGrade 1 e := (by simp [cutsGrade186])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt186 : HasGrade 1 (186,2) :=
  checkedGrade (before := cutsGrade186) (e := (186,2)) floorAt186
    (fun e he => by simpa [gradedRow] using cutsGradeOk186 e he) (by decide +kernel)

def cutsFloor199 : List (ℕ × ℕ) := []
lemma cutsFloorOk199 : ∀ e ∈ cutsFloor199, Imp [] e.1 e.2 := (by simp [cutsFloor199])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt199 : Imp [] 199 4 :=
  imp_okE (e := (199,4)) (Q := cutsFloor199) (Or.inl rfl) (by decide +kernel) cutsFloorOk199

def cutsGrade199 : List (ℕ × ℕ) := []
lemma cutsGradeOk199 : ∀ e ∈ cutsGrade199, HasGrade 1 e := (by simp [cutsGrade199])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt199 : HasGrade 1 (199,4) :=
  checkedGrade (before := cutsGrade199) (e := (199,4)) floorAt199
    (fun e he => by simpa [gradedRow] using cutsGradeOk199 e he) (by decide +kernel)

def cutsFloor203 : List (ℕ × ℕ) := []
lemma cutsFloorOk203 : ∀ e ∈ cutsFloor203, Imp [] e.1 e.2 := (by simp [cutsFloor203])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt203 : Imp [] 203 2 :=
  imp_okE (e := (203,2)) (Q := cutsFloor203) (Or.inl rfl) (by decide +kernel) cutsFloorOk203

def cutsGrade203 : List (ℕ × ℕ) := []
lemma cutsGradeOk203 : ∀ e ∈ cutsGrade203, HasGrade 1 e := (by simp [cutsGrade203])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt203 : HasGrade 1 (203,2) :=
  checkedGrade (before := cutsGrade203) (e := (203,2)) floorAt203
    (fun e he => by simpa [gradedRow] using cutsGradeOk203 e he) (by decide +kernel)

def cutsFloor205 : List (ℕ × ℕ) := []
lemma cutsFloorOk205 : ∀ e ∈ cutsFloor205, Imp [] e.1 e.2 := (by simp [cutsFloor205])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt205 : Imp [] 205 2 :=
  imp_okE (e := (205,2)) (Q := cutsFloor205) (Or.inl rfl) (by decide +kernel) cutsFloorOk205

def cutsGrade205 : List (ℕ × ℕ) := []
lemma cutsGradeOk205 : ∀ e ∈ cutsGrade205, HasGrade 1 e := (by simp [cutsGrade205])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt205 : HasGrade 1 (205,2) :=
  checkedGrade (before := cutsGrade205) (e := (205,2)) floorAt205
    (fun e he => by simpa [gradedRow] using cutsGradeOk205 e he) (by decide +kernel)

def cutsFloor206 : List (ℕ × ℕ) := []
lemma cutsFloorOk206 : ∀ e ∈ cutsFloor206, Imp [] e.1 e.2 := (by simp [cutsFloor206])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt206 : Imp [] 206 4 :=
  imp_okE (e := (206,4)) (Q := cutsFloor206) (Or.inl rfl) (by decide +kernel) cutsFloorOk206

def cutsGrade206 : List (ℕ × ℕ) := []
lemma cutsGradeOk206 : ∀ e ∈ cutsGrade206, HasGrade 1 e := (by simp [cutsGrade206])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt206 : HasGrade 1 (206,4) :=
  checkedGrade (before := cutsGrade206) (e := (206,4)) floorAt206
    (fun e he => by simpa [gradedRow] using cutsGradeOk206 e he) (by decide +kernel)

def cutsFloor211 : List (ℕ × ℕ) := []
lemma cutsFloorOk211 : ∀ e ∈ cutsFloor211, Imp [] e.1 e.2 := (by simp [cutsFloor211])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt211 : Imp [] 211 2 :=
  imp_okE (e := (211,2)) (Q := cutsFloor211) (Or.inl rfl) (by decide +kernel) cutsFloorOk211

def cutsGrade211 : List (ℕ × ℕ) := []
lemma cutsGradeOk211 : ∀ e ∈ cutsGrade211, HasGrade 1 e := (by simp [cutsGrade211])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt211 : HasGrade 1 (211,2) :=
  checkedGrade (before := cutsGrade211) (e := (211,2)) floorAt211
    (fun e he => by simpa [gradedRow] using cutsGradeOk211 e he) (by decide +kernel)

def cutsFloor213 : List (ℕ × ℕ) := []
lemma cutsFloorOk213 : ∀ e ∈ cutsFloor213, Imp [] e.1 e.2 := (by simp [cutsFloor213])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt213 : Imp [] 213 2 :=
  imp_okE (e := (213,2)) (Q := cutsFloor213) (Or.inl rfl) (by decide +kernel) cutsFloorOk213

def cutsGrade213 : List (ℕ × ℕ) := []
lemma cutsGradeOk213 : ∀ e ∈ cutsGrade213, HasGrade 1 e := (by simp [cutsGrade213])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt213 : HasGrade 1 (213,2) :=
  checkedGrade (before := cutsGrade213) (e := (213,2)) floorAt213
    (fun e he => by simpa [gradedRow] using cutsGradeOk213 e he) (by decide +kernel)

def cutsFloor214 : List (ℕ × ℕ) := []
lemma cutsFloorOk214 : ∀ e ∈ cutsFloor214, Imp [] e.1 e.2 := (by simp [cutsFloor214])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt214 : Imp [] 214 4 :=
  imp_okE (e := (214,4)) (Q := cutsFloor214) (Or.inl rfl) (by decide +kernel) cutsFloorOk214

def cutsGrade214 : List (ℕ × ℕ) := []
lemma cutsGradeOk214 : ∀ e ∈ cutsGrade214, HasGrade 1 e := (by simp [cutsGrade214])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt214 : HasGrade 1 (214,4) :=
  checkedGrade (before := cutsGrade214) (e := (214,4)) floorAt214
    (fun e he => by simpa [gradedRow] using cutsGradeOk214 e he) (by decide +kernel)

def cutsFloor218 : List (ℕ × ℕ) := []
lemma cutsFloorOk218 : ∀ e ∈ cutsFloor218, Imp [] e.1 e.2 := (by simp [cutsFloor218])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt218 : Imp [] 218 2 :=
  imp_okE (e := (218,2)) (Q := cutsFloor218) (Or.inl rfl) (by decide +kernel) cutsFloorOk218

def cutsGrade218 : List (ℕ × ℕ) := []
lemma cutsGradeOk218 : ∀ e ∈ cutsGrade218, HasGrade 1 e := (by simp [cutsGrade218])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt218 : HasGrade 1 (218,2) :=
  checkedGrade (before := cutsGrade218) (e := (218,2)) floorAt218
    (fun e he => by simpa [gradedRow] using cutsGradeOk218 e he) (by decide +kernel)

def cutsFloor229 : List (ℕ × ℕ) := []
lemma cutsFloorOk229 : ∀ e ∈ cutsFloor229, Imp [] e.1 e.2 := (by simp [cutsFloor229])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt229 : Imp [] 229 4 :=
  imp_okE (e := (229,4)) (Q := cutsFloor229) (Or.inl rfl) (by decide +kernel) cutsFloorOk229

def cutsGrade229 : List (ℕ × ℕ) := []
lemma cutsGradeOk229 : ∀ e ∈ cutsGrade229, HasGrade 1 e := (by simp [cutsGrade229])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt229 : HasGrade 1 (229,4) :=
  checkedGrade (before := cutsGrade229) (e := (229,4)) floorAt229
    (fun e he => by simpa [gradedRow] using cutsGradeOk229 e he) (by decide +kernel)

def cutsFloor230 : List (ℕ × ℕ) := []
lemma cutsFloorOk230 : ∀ e ∈ cutsFloor230, Imp [] e.1 e.2 := (by simp [cutsFloor230])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt230 : Imp [] 230 4 :=
  imp_okE (e := (230,4)) (Q := cutsFloor230) (Or.inl rfl) (by decide +kernel) cutsFloorOk230

def cutsGrade230 : List (ℕ × ℕ) := []
lemma cutsGradeOk230 : ∀ e ∈ cutsGrade230, HasGrade 1 e := (by simp [cutsGrade230])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt230 : HasGrade 1 (230,4) :=
  checkedGrade (before := cutsGrade230) (e := (230,4)) floorAt230
    (fun e he => by simpa [gradedRow] using cutsGradeOk230 e he) (by decide +kernel)

def cutsFloor236 : List (ℕ × ℕ) := []
lemma cutsFloorOk236 : ∀ e ∈ cutsFloor236, Imp [] e.1 e.2 := (by simp [cutsFloor236])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt236 : Imp [] 236 2 :=
  imp_okE (e := (236,2)) (Q := cutsFloor236) (Or.inl rfl) (by decide +kernel) cutsFloorOk236

def cutsGrade236 : List (ℕ × ℕ) := []
lemma cutsGradeOk236 : ∀ e ∈ cutsGrade236, HasGrade 1 e := (by simp [cutsGrade236])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt236 : HasGrade 1 (236,2) :=
  checkedGrade (before := cutsGrade236) (e := (236,2)) floorAt236
    (fun e he => by simpa [gradedRow] using cutsGradeOk236 e he) (by decide +kernel)

def cutsFloor244 : List (ℕ × ℕ) := []
lemma cutsFloorOk244 : ∀ e ∈ cutsFloor244, Imp [] e.1 e.2 := (by simp [cutsFloor244])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt244 : Imp [] 244 2 :=
  imp_okE (e := (244,2)) (Q := cutsFloor244) (Or.inl rfl) (by decide +kernel) cutsFloorOk244

def cutsGrade244 : List (ℕ × ℕ) := []
lemma cutsGradeOk244 : ∀ e ∈ cutsGrade244, HasGrade 1 e := (by simp [cutsGrade244])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt244 : HasGrade 1 (244,2) :=
  checkedGrade (before := cutsGrade244) (e := (244,2)) floorAt244
    (fun e he => by simpa [gradedRow] using cutsGradeOk244 e he) (by decide +kernel)

def cutsFloor15 : List (ℕ × ℕ) := []
lemma cutsFloorOk15 : ∀ e ∈ cutsFloor15, Imp [] e.1 e.2 := (by simp [cutsFloor15])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt15 : Imp [] 15 7 :=
  imp_okE (e := (15,7)) (Q := cutsFloor15) (Or.inl rfl) (by decide +kernel) cutsFloorOk15

def cutsGrade15 : List (ℕ × ℕ) := []
lemma cutsGradeOk15 : ∀ e ∈ cutsGrade15, HasGrade 1 e := (by simp [cutsGrade15])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt15 : HasGrade 1 (15,7) :=
  checkedGrade (before := cutsGrade15) (e := (15,7)) floorAt15
    (fun e he => by simpa [gradedRow] using cutsGradeOk15 e he) (by decide +kernel)

def cutsFloor23 : List (ℕ × ℕ) := []
lemma cutsFloorOk23 : ∀ e ∈ cutsFloor23, Imp [] e.1 e.2 := (by simp [cutsFloor23])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt23 : Imp [] 23 7 :=
  imp_okE (e := (23,7)) (Q := cutsFloor23) (Or.inl rfl) (by decide +kernel) cutsFloorOk23

def cutsGrade23 : List (ℕ × ℕ) := []
lemma cutsGradeOk23 : ∀ e ∈ cutsGrade23, HasGrade 1 e := (by simp [cutsGrade23])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt23 : HasGrade 1 (23,7) :=
  checkedGrade (before := cutsGrade23) (e := (23,7)) floorAt23
    (fun e he => by simpa [gradedRow] using cutsGradeOk23 e he) (by decide +kernel)

def cutsFloor27 : List (ℕ × ℕ) := []
lemma cutsFloorOk27 : ∀ e ∈ cutsFloor27, Imp [] e.1 e.2 := (by simp [cutsFloor27])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt27 : Imp [] 27 7 :=
  imp_okE (e := (27,7)) (Q := cutsFloor27) (Or.inl rfl) (by decide +kernel) cutsFloorOk27

def cutsGrade27 : List (ℕ × ℕ) := []
lemma cutsGradeOk27 : ∀ e ∈ cutsGrade27, HasGrade 1 e := (by simp [cutsGrade27])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt27 : HasGrade 1 (27,7) :=
  checkedGrade (before := cutsGrade27) (e := (27,7)) floorAt27
    (fun e he => by simpa [gradedRow] using cutsGradeOk27 e he) (by decide +kernel)

def cutsFloor29 : List (ℕ × ℕ) := []
lemma cutsFloorOk29 : ∀ e ∈ cutsFloor29, Imp [] e.1 e.2 := (by simp [cutsFloor29])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt29 : Imp [] 29 5 :=
  imp_okE (e := (29,5)) (Q := cutsFloor29) (Or.inl rfl) (by decide +kernel) cutsFloorOk29

def cutsGrade29 : List (ℕ × ℕ) := []
lemma cutsGradeOk29 : ∀ e ∈ cutsGrade29, HasGrade 1 e := (by simp [cutsGrade29])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt29 : HasGrade 1 (29,5) :=
  checkedGrade (before := cutsGrade29) (e := (29,5)) floorAt29
    (fun e he => by simpa [gradedRow] using cutsGradeOk29 e he) (by decide +kernel)

def cutsFloor30 : List (ℕ × ℕ) := []
lemma cutsFloorOk30 : ∀ e ∈ cutsFloor30, Imp [] e.1 e.2 := (by simp [cutsFloor30])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt30 : Imp [] 30 7 :=
  imp_okE (e := (30,7)) (Q := cutsFloor30) (Or.inl rfl) (by decide +kernel) cutsFloorOk30

def cutsGrade30 : List (ℕ × ℕ) := []
lemma cutsGradeOk30 : ∀ e ∈ cutsGrade30, HasGrade 1 e := (by simp [cutsGrade30])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt30 : HasGrade 1 (30,7) :=
  checkedGrade (before := cutsGrade30) (e := (30,7)) floorAt30
    (fun e he => by simpa [gradedRow] using cutsGradeOk30 e he) (by decide +kernel)

def cutsFloor39 : List (ℕ × ℕ) := []
lemma cutsFloorOk39 : ∀ e ∈ cutsFloor39, Imp [] e.1 e.2 := (by simp [cutsFloor39])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt39 : Imp [] 39 7 :=
  imp_okE (e := (39,7)) (Q := cutsFloor39) (Or.inl rfl) (by decide +kernel) cutsFloorOk39

def cutsGrade39 : List (ℕ × ℕ) := []
lemma cutsGradeOk39 : ∀ e ∈ cutsGrade39, HasGrade 1 e := (by simp [cutsGrade39])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt39 : HasGrade 1 (39,7) :=
  checkedGrade (before := cutsGrade39) (e := (39,7)) floorAt39
    (fun e he => by simpa [gradedRow] using cutsGradeOk39 e he) (by decide +kernel)

def cutsFloor43 : List (ℕ × ℕ) := []
lemma cutsFloorOk43 : ∀ e ∈ cutsFloor43, Imp [] e.1 e.2 := (by simp [cutsFloor43])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt43 : Imp [] 43 5 :=
  imp_okE (e := (43,5)) (Q := cutsFloor43) (Or.inl rfl) (by decide +kernel) cutsFloorOk43

def cutsGrade43 : List (ℕ × ℕ) := []
lemma cutsGradeOk43 : ∀ e ∈ cutsGrade43, HasGrade 1 e := (by simp [cutsGrade43])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt43 : HasGrade 1 (43,5) :=
  checkedGrade (before := cutsGrade43) (e := (43,5)) floorAt43
    (fun e he => by simpa [gradedRow] using cutsGradeOk43 e he) (by decide +kernel)

def cutsFloor45 : List (ℕ × ℕ) := []
lemma cutsFloorOk45 : ∀ e ∈ cutsFloor45, Imp [] e.1 e.2 := (by simp [cutsFloor45])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt45 : Imp [] 45 5 :=
  imp_okE (e := (45,5)) (Q := cutsFloor45) (Or.inl rfl) (by decide +kernel) cutsFloorOk45

def cutsGrade45 : List (ℕ × ℕ) := []
lemma cutsGradeOk45 : ∀ e ∈ cutsGrade45, HasGrade 1 e := (by simp [cutsGrade45])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt45 : HasGrade 1 (45,5) :=
  checkedGrade (before := cutsGrade45) (e := (45,5)) floorAt45
    (fun e he => by simpa [gradedRow] using cutsGradeOk45 e he) (by decide +kernel)

def cutsFloor46 : List (ℕ × ℕ) := []
lemma cutsFloorOk46 : ∀ e ∈ cutsFloor46, Imp [] e.1 e.2 := (by simp [cutsFloor46])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt46 : Imp [] 46 7 :=
  imp_okE (e := (46,7)) (Q := cutsFloor46) (Or.inl rfl) (by decide +kernel) cutsFloorOk46

def cutsGrade46 : List (ℕ × ℕ) := []
lemma cutsGradeOk46 : ∀ e ∈ cutsGrade46, HasGrade 1 e := (by simp [cutsGrade46])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt46 : HasGrade 1 (46,7) :=
  checkedGrade (before := cutsGrade46) (e := (46,7)) floorAt46
    (fun e he => by simpa [gradedRow] using cutsGradeOk46 e he) (by decide +kernel)

def cutsFloor51 : List (ℕ × ℕ) := []
lemma cutsFloorOk51 : ∀ e ∈ cutsFloor51, Imp [] e.1 e.2 := (by simp [cutsFloor51])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt51 : Imp [] 51 5 :=
  imp_okE (e := (51,5)) (Q := cutsFloor51) (Or.inl rfl) (by decide +kernel) cutsFloorOk51

def cutsGrade51 : List (ℕ × ℕ) := []
lemma cutsGradeOk51 : ∀ e ∈ cutsGrade51, HasGrade 1 e := (by simp [cutsGrade51])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt51 : HasGrade 1 (51,5) :=
  checkedGrade (before := cutsGrade51) (e := (51,5)) floorAt51
    (fun e he => by simpa [gradedRow] using cutsGradeOk51 e he) (by decide +kernel)

def cutsFloor53 : List (ℕ × ℕ) := []
lemma cutsFloorOk53 : ∀ e ∈ cutsFloor53, Imp [] e.1 e.2 := (by simp [cutsFloor53])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt53 : Imp [] 53 5 :=
  imp_okE (e := (53,5)) (Q := cutsFloor53) (Or.inl rfl) (by decide +kernel) cutsFloorOk53

def cutsGrade53 : List (ℕ × ℕ) := []
lemma cutsGradeOk53 : ∀ e ∈ cutsGrade53, HasGrade 1 e := (by simp [cutsGrade53])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt53 : HasGrade 1 (53,5) :=
  checkedGrade (before := cutsGrade53) (e := (53,5)) floorAt53
    (fun e he => by simpa [gradedRow] using cutsGradeOk53 e he) (by decide +kernel)

def cutsFloor54 : List (ℕ × ℕ) := []
lemma cutsFloorOk54 : ∀ e ∈ cutsFloor54, Imp [] e.1 e.2 := (by simp [cutsFloor54])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt54 : Imp [] 54 7 :=
  imp_okE (e := (54,7)) (Q := cutsFloor54) (Or.inl rfl) (by decide +kernel) cutsFloorOk54

def cutsGrade54 : List (ℕ × ℕ) := []
lemma cutsGradeOk54 : ∀ e ∈ cutsGrade54, HasGrade 1 e := (by simp [cutsGrade54])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt54 : HasGrade 1 (54,7) :=
  checkedGrade (before := cutsGrade54) (e := (54,7)) floorAt54
    (fun e he => by simpa [gradedRow] using cutsGradeOk54 e he) (by decide +kernel)

def cutsFloor57 : List (ℕ × ℕ) := []
lemma cutsFloorOk57 : ∀ e ∈ cutsFloor57, Imp [] e.1 e.2 := (by simp [cutsFloor57])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt57 : Imp [] 57 5 :=
  imp_okE (e := (57,5)) (Q := cutsFloor57) (Or.inl rfl) (by decide +kernel) cutsFloorOk57

def cutsGrade57 : List (ℕ × ℕ) := []
lemma cutsGradeOk57 : ∀ e ∈ cutsGrade57, HasGrade 1 e := (by simp [cutsGrade57])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt57 : HasGrade 1 (57,5) :=
  checkedGrade (before := cutsGrade57) (e := (57,5)) floorAt57
    (fun e he => by simpa [gradedRow] using cutsGradeOk57 e he) (by decide +kernel)

def cutsFloor58 : List (ℕ × ℕ) := []
lemma cutsFloorOk58 : ∀ e ∈ cutsFloor58, Imp [] e.1 e.2 := (by simp [cutsFloor58])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt58 : Imp [] 58 5 :=
  imp_okE (e := (58,5)) (Q := cutsFloor58) (Or.inl rfl) (by decide +kernel) cutsFloorOk58

def cutsGrade58 : List (ℕ × ℕ) := []
lemma cutsGradeOk58 : ∀ e ∈ cutsGrade58, HasGrade 1 e := (by simp [cutsGrade58])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt58 : HasGrade 1 (58,5) :=
  checkedGrade (before := cutsGrade58) (e := (58,5)) floorAt58
    (fun e he => by simpa [gradedRow] using cutsGradeOk58 e he) (by decide +kernel)

def cutsFloor60 : List (ℕ × ℕ) := []
lemma cutsFloorOk60 : ∀ e ∈ cutsFloor60, Imp [] e.1 e.2 := (by simp [cutsFloor60])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt60 : Imp [] 60 5 :=
  imp_okE (e := (60,5)) (Q := cutsFloor60) (Or.inl rfl) (by decide +kernel) cutsFloorOk60

def cutsGrade60 : List (ℕ × ℕ) := []
lemma cutsGradeOk60 : ∀ e ∈ cutsGrade60, HasGrade 1 e := (by simp [cutsGrade60])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt60 : HasGrade 1 (60,5) :=
  checkedGrade (before := cutsGrade60) (e := (60,5)) floorAt60
    (fun e he => by simpa [gradedRow] using cutsGradeOk60 e he) (by decide +kernel)

def cutsFloor71 : List (ℕ × ℕ) := []
lemma cutsFloorOk71 : ∀ e ∈ cutsFloor71, Imp [] e.1 e.2 := (by simp [cutsFloor71])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt71 : Imp [] 71 7 :=
  imp_okE (e := (71,7)) (Q := cutsFloor71) (Or.inl rfl) (by decide +kernel) cutsFloorOk71

def cutsGrade71 : List (ℕ × ℕ) := []
lemma cutsGradeOk71 : ∀ e ∈ cutsGrade71, HasGrade 1 e := (by simp [cutsGrade71])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt71 : HasGrade 1 (71,7) :=
  checkedGrade (before := cutsGrade71) (e := (71,7)) floorAt71
    (fun e he => by simpa [gradedRow] using cutsGradeOk71 e he) (by decide +kernel)

def cutsFloor75 : List (ℕ × ℕ) := []
lemma cutsFloorOk75 : ∀ e ∈ cutsFloor75, Imp [] e.1 e.2 := (by simp [cutsFloor75])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt75 : Imp [] 75 5 :=
  imp_okE (e := (75,5)) (Q := cutsFloor75) (Or.inl rfl) (by decide +kernel) cutsFloorOk75

def cutsGrade75 : List (ℕ × ℕ) := []
lemma cutsGradeOk75 : ∀ e ∈ cutsGrade75, HasGrade 1 e := (by simp [cutsGrade75])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt75 : HasGrade 1 (75,5) :=
  checkedGrade (before := cutsGrade75) (e := (75,5)) floorAt75
    (fun e he => by simpa [gradedRow] using cutsGradeOk75 e he) (by decide +kernel)

def cutsFloor77 : List (ℕ × ℕ) := []
lemma cutsFloorOk77 : ∀ e ∈ cutsFloor77, Imp [] e.1 e.2 := (by simp [cutsFloor77])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt77 : Imp [] 77 5 :=
  imp_okE (e := (77,5)) (Q := cutsFloor77) (Or.inl rfl) (by decide +kernel) cutsFloorOk77

def cutsGrade77 : List (ℕ × ℕ) := []
lemma cutsGradeOk77 : ∀ e ∈ cutsGrade77, HasGrade 1 e := (by simp [cutsGrade77])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt77 : HasGrade 1 (77,5) :=
  checkedGrade (before := cutsGrade77) (e := (77,5)) floorAt77
    (fun e he => by simpa [gradedRow] using cutsGradeOk77 e he) (by decide +kernel)

def cutsFloor78 : List (ℕ × ℕ) := []
lemma cutsFloorOk78 : ∀ e ∈ cutsFloor78, Imp [] e.1 e.2 := (by simp [cutsFloor78])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt78 : Imp [] 78 7 :=
  imp_okE (e := (78,7)) (Q := cutsFloor78) (Or.inl rfl) (by decide +kernel) cutsFloorOk78

def cutsGrade78 : List (ℕ × ℕ) := []
lemma cutsGradeOk78 : ∀ e ∈ cutsGrade78, HasGrade 1 e := (by simp [cutsGrade78])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt78 : HasGrade 1 (78,7) :=
  checkedGrade (before := cutsGrade78) (e := (78,7)) floorAt78
    (fun e he => by simpa [gradedRow] using cutsGradeOk78 e he) (by decide +kernel)

def cutsFloor83 : List (ℕ × ℕ) := []
lemma cutsFloorOk83 : ∀ e ∈ cutsFloor83, Imp [] e.1 e.2 := (by simp [cutsFloor83])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt83 : Imp [] 83 5 :=
  imp_okE (e := (83,5)) (Q := cutsFloor83) (Or.inl rfl) (by decide +kernel) cutsFloorOk83

def cutsGrade83 : List (ℕ × ℕ) := []
lemma cutsGradeOk83 : ∀ e ∈ cutsGrade83, HasGrade 1 e := (by simp [cutsGrade83])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt83 : HasGrade 1 (83,5) :=
  checkedGrade (before := cutsGrade83) (e := (83,5)) floorAt83
    (fun e he => by simpa [gradedRow] using cutsGradeOk83 e he) (by decide +kernel)

def cutsFloor85 : List (ℕ × ℕ) := []
lemma cutsFloorOk85 : ∀ e ∈ cutsFloor85, Imp [] e.1 e.2 := (by simp [cutsFloor85])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt85 : Imp [] 85 5 :=
  imp_okE (e := (85,5)) (Q := cutsFloor85) (Or.inl rfl) (by decide +kernel) cutsFloorOk85

def cutsGrade85 : List (ℕ × ℕ) := []
lemma cutsGradeOk85 : ∀ e ∈ cutsGrade85, HasGrade 1 e := (by simp [cutsGrade85])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt85 : HasGrade 1 (85,5) :=
  checkedGrade (before := cutsGrade85) (e := (85,5)) floorAt85
    (fun e he => by simpa [gradedRow] using cutsGradeOk85 e he) (by decide +kernel)

def cutsFloor86 : List (ℕ × ℕ) := []
lemma cutsFloorOk86 : ∀ e ∈ cutsFloor86, Imp [] e.1 e.2 := (by simp [cutsFloor86])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt86 : Imp [] 86 7 :=
  imp_okE (e := (86,7)) (Q := cutsFloor86) (Or.inl rfl) (by decide +kernel) cutsFloorOk86

def cutsGrade86 : List (ℕ × ℕ) := []
lemma cutsGradeOk86 : ∀ e ∈ cutsGrade86, HasGrade 1 e := (by simp [cutsGrade86])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt86 : HasGrade 1 (86,7) :=
  checkedGrade (before := cutsGrade86) (e := (86,7)) floorAt86
    (fun e he => by simpa [gradedRow] using cutsGradeOk86 e he) (by decide +kernel)

def cutsFloor89 : List (ℕ × ℕ) := []
lemma cutsFloorOk89 : ∀ e ∈ cutsFloor89, Imp [] e.1 e.2 := (by simp [cutsFloor89])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt89 : Imp [] 89 5 :=
  imp_okE (e := (89,5)) (Q := cutsFloor89) (Or.inl rfl) (by decide +kernel) cutsFloorOk89

def cutsGrade89 : List (ℕ × ℕ) := []
lemma cutsGradeOk89 : ∀ e ∈ cutsGrade89, HasGrade 1 e := (by simp [cutsGrade89])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt89 : HasGrade 1 (89,5) :=
  checkedGrade (before := cutsGrade89) (e := (89,5)) floorAt89
    (fun e he => by simpa [gradedRow] using cutsGradeOk89 e he) (by decide +kernel)

def cutsFloor90 : List (ℕ × ℕ) := []
lemma cutsFloorOk90 : ∀ e ∈ cutsFloor90, Imp [] e.1 e.2 := (by simp [cutsFloor90])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt90 : Imp [] 90 5 :=
  imp_okE (e := (90,5)) (Q := cutsFloor90) (Or.inl rfl) (by decide +kernel) cutsFloorOk90

def cutsGrade90 : List (ℕ × ℕ) := []
lemma cutsGradeOk90 : ∀ e ∈ cutsGrade90, HasGrade 1 e := (by simp [cutsGrade90])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt90 : HasGrade 1 (90,5) :=
  checkedGrade (before := cutsGrade90) (e := (90,5)) floorAt90
    (fun e he => by simpa [gradedRow] using cutsGradeOk90 e he) (by decide +kernel)

def cutsFloor92 : List (ℕ × ℕ) := []
lemma cutsFloorOk92 : ∀ e ∈ cutsFloor92, Imp [] e.1 e.2 := (by simp [cutsFloor92])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt92 : Imp [] 92 5 :=
  imp_okE (e := (92,5)) (Q := cutsFloor92) (Or.inl rfl) (by decide +kernel) cutsFloorOk92

def cutsGrade92 : List (ℕ × ℕ) := []
lemma cutsGradeOk92 : ∀ e ∈ cutsGrade92, HasGrade 1 e := (by simp [cutsGrade92])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt92 : HasGrade 1 (92,5) :=
  checkedGrade (before := cutsGrade92) (e := (92,5)) floorAt92
    (fun e he => by simpa [gradedRow] using cutsGradeOk92 e he) (by decide +kernel)

def cutsFloor99 : List (ℕ × ℕ) := []
lemma cutsFloorOk99 : ∀ e ∈ cutsFloor99, Imp [] e.1 e.2 := (by simp [cutsFloor99])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt99 : Imp [] 99 5 :=
  imp_okE (e := (99,5)) (Q := cutsFloor99) (Or.inl rfl) (by decide +kernel) cutsFloorOk99

def cutsGrade99 : List (ℕ × ℕ) := []
lemma cutsGradeOk99 : ∀ e ∈ cutsGrade99, HasGrade 1 e := (by simp [cutsGrade99])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt99 : HasGrade 1 (99,5) :=
  checkedGrade (before := cutsGrade99) (e := (99,5)) floorAt99
    (fun e he => by simpa [gradedRow] using cutsGradeOk99 e he) (by decide +kernel)

def cutsFloor101 : List (ℕ × ℕ) := []
lemma cutsFloorOk101 : ∀ e ∈ cutsFloor101, Imp [] e.1 e.2 := (by simp [cutsFloor101])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt101 : Imp [] 101 7 :=
  imp_okE (e := (101,7)) (Q := cutsFloor101) (Or.inl rfl) (by decide +kernel) cutsFloorOk101

def cutsGrade101 : List (ℕ × ℕ) := []
lemma cutsGradeOk101 : ∀ e ∈ cutsGrade101, HasGrade 1 e := (by simp [cutsGrade101])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt101 : HasGrade 1 (101,7) :=
  checkedGrade (before := cutsGrade101) (e := (101,7)) floorAt101
    (fun e he => by simpa [gradedRow] using cutsGradeOk101 e he) (by decide +kernel)

def cutsFloor102 : List (ℕ × ℕ) := []
lemma cutsFloorOk102 : ∀ e ∈ cutsFloor102, Imp [] e.1 e.2 := (by simp [cutsFloor102])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt102 : Imp [] 102 7 :=
  imp_okE (e := (102,7)) (Q := cutsFloor102) (Or.inl rfl) (by decide +kernel) cutsFloorOk102

def cutsGrade102 : List (ℕ × ℕ) := []
lemma cutsGradeOk102 : ∀ e ∈ cutsGrade102, HasGrade 1 e := (by simp [cutsGrade102])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt102 : HasGrade 1 (102,7) :=
  checkedGrade (before := cutsGrade102) (e := (102,7)) floorAt102
    (fun e he => by simpa [gradedRow] using cutsGradeOk102 e he) (by decide +kernel)

def cutsFloor105 : List (ℕ × ℕ) := []
lemma cutsFloorOk105 : ∀ e ∈ cutsFloor105, Imp [] e.1 e.2 := (by simp [cutsFloor105])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt105 : Imp [] 105 5 :=
  imp_okE (e := (105,5)) (Q := cutsFloor105) (Or.inl rfl) (by decide +kernel) cutsFloorOk105

def cutsGrade105 : List (ℕ × ℕ) := []
lemma cutsGradeOk105 : ∀ e ∈ cutsGrade105, HasGrade 1 e := (by simp [cutsGrade105])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt105 : HasGrade 1 (105,5) :=
  checkedGrade (before := cutsGrade105) (e := (105,5)) floorAt105
    (fun e he => by simpa [gradedRow] using cutsGradeOk105 e he) (by decide +kernel)

def cutsFloor106 : List (ℕ × ℕ) := []
lemma cutsFloorOk106 : ∀ e ∈ cutsFloor106, Imp [] e.1 e.2 := (by simp [cutsFloor106])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt106 : Imp [] 106 5 :=
  imp_okE (e := (106,5)) (Q := cutsFloor106) (Or.inl rfl) (by decide +kernel) cutsFloorOk106

def cutsGrade106 : List (ℕ × ℕ) := []
lemma cutsGradeOk106 : ∀ e ∈ cutsGrade106, HasGrade 1 e := (by simp [cutsGrade106])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt106 : HasGrade 1 (106,5) :=
  checkedGrade (before := cutsGrade106) (e := (106,5)) floorAt106
    (fun e he => by simpa [gradedRow] using cutsGradeOk106 e he) (by decide +kernel)

def cutsFloor108 : List (ℕ × ℕ) := []
lemma cutsFloorOk108 : ∀ e ∈ cutsFloor108, Imp [] e.1 e.2 := (by simp [cutsFloor108])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt108 : Imp [] 108 5 :=
  imp_okE (e := (108,5)) (Q := cutsFloor108) (Or.inl rfl) (by decide +kernel) cutsFloorOk108

def cutsGrade108 : List (ℕ × ℕ) := []
lemma cutsGradeOk108 : ∀ e ∈ cutsGrade108, HasGrade 1 e := (by simp [cutsGrade108])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt108 : HasGrade 1 (108,5) :=
  checkedGrade (before := cutsGrade108) (e := (108,5)) floorAt108
    (fun e he => by simpa [gradedRow] using cutsGradeOk108 e he) (by decide +kernel)

def cutsFloor113 : List (ℕ × ℕ) := []
lemma cutsFloorOk113 : ∀ e ∈ cutsFloor113, Imp [] e.1 e.2 := (by simp [cutsFloor113])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt113 : Imp [] 113 5 :=
  imp_okE (e := (113,5)) (Q := cutsFloor113) (Or.inl rfl) (by decide +kernel) cutsFloorOk113

def cutsGrade113 : List (ℕ × ℕ) := []
lemma cutsGradeOk113 : ∀ e ∈ cutsGrade113, HasGrade 1 e := (by simp [cutsGrade113])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt113 : HasGrade 1 (113,5) :=
  checkedGrade (before := cutsGrade113) (e := (113,5)) floorAt113
    (fun e he => by simpa [gradedRow] using cutsGradeOk113 e he) (by decide +kernel)

def cutsFloor114 : List (ℕ × ℕ) := []
lemma cutsFloorOk114 : ∀ e ∈ cutsFloor114, Imp [] e.1 e.2 := (by simp [cutsFloor114])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt114 : Imp [] 114 5 :=
  imp_okE (e := (114,5)) (Q := cutsFloor114) (Or.inl rfl) (by decide +kernel) cutsFloorOk114

def cutsGrade114 : List (ℕ × ℕ) := []
lemma cutsGradeOk114 : ∀ e ∈ cutsGrade114, HasGrade 1 e := (by simp [cutsGrade114])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt114 : HasGrade 1 (114,5) :=
  checkedGrade (before := cutsGrade114) (e := (114,5)) floorAt114
    (fun e he => by simpa [gradedRow] using cutsGradeOk114 e he) (by decide +kernel)

def cutsFloor116 : List (ℕ × ℕ) := []
lemma cutsFloorOk116 : ∀ e ∈ cutsFloor116, Imp [] e.1 e.2 := (by simp [cutsFloor116])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt116 : Imp [] 116 5 :=
  imp_okE (e := (116,5)) (Q := cutsFloor116) (Or.inl rfl) (by decide +kernel) cutsFloorOk116

def cutsGrade116 : List (ℕ × ℕ) := []
lemma cutsGradeOk116 : ∀ e ∈ cutsGrade116, HasGrade 1 e := (by simp [cutsGrade116])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt116 : HasGrade 1 (116,5) :=
  checkedGrade (before := cutsGrade116) (e := (116,5)) floorAt116
    (fun e he => by simpa [gradedRow] using cutsGradeOk116 e he) (by decide +kernel)

def cutsFloor120 : List (ℕ × ℕ) := []
lemma cutsFloorOk120 : ∀ e ∈ cutsFloor120, Imp [] e.1 e.2 := (by simp [cutsFloor120])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt120 : Imp [] 120 3 :=
  imp_okE (e := (120,3)) (Q := cutsFloor120) (Or.inl rfl) (by decide +kernel) cutsFloorOk120

def cutsGrade120 : List (ℕ × ℕ) := []
lemma cutsGradeOk120 : ∀ e ∈ cutsGrade120, HasGrade 1 e := (by simp [cutsGrade120])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt120 : HasGrade 1 (120,3) :=
  checkedGrade (before := cutsGrade120) (e := (120,3)) floorAt120
    (fun e he => by simpa [gradedRow] using cutsGradeOk120 e he) (by decide +kernel)

def cutsFloor135 : List (ℕ × ℕ) := []
lemma cutsFloorOk135 : ∀ e ∈ cutsFloor135, Imp [] e.1 e.2 := (by simp [cutsFloor135])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt135 : Imp [] 135 7 :=
  imp_okE (e := (135,7)) (Q := cutsFloor135) (Or.inl rfl) (by decide +kernel) cutsFloorOk135

def cutsGrade135 : List (ℕ × ℕ) := []
lemma cutsGradeOk135 : ∀ e ∈ cutsGrade135, HasGrade 1 e := (by simp [cutsGrade135])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt135 : HasGrade 1 (135,7) :=
  checkedGrade (before := cutsGrade135) (e := (135,7)) floorAt135
    (fun e he => by simpa [gradedRow] using cutsGradeOk135 e he) (by decide +kernel)

def cutsFloor139 : List (ℕ × ℕ) := []
lemma cutsFloorOk139 : ∀ e ∈ cutsFloor139, Imp [] e.1 e.2 := (by simp [cutsFloor139])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt139 : Imp [] 139 5 :=
  imp_okE (e := (139,5)) (Q := cutsFloor139) (Or.inl rfl) (by decide +kernel) cutsFloorOk139

def cutsGrade139 : List (ℕ × ℕ) := []
lemma cutsGradeOk139 : ∀ e ∈ cutsGrade139, HasGrade 1 e := (by simp [cutsGrade139])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt139 : HasGrade 1 (139,5) :=
  checkedGrade (before := cutsGrade139) (e := (139,5)) floorAt139
    (fun e he => by simpa [gradedRow] using cutsGradeOk139 e he) (by decide +kernel)

def cutsFloor141 : List (ℕ × ℕ) := []
lemma cutsFloorOk141 : ∀ e ∈ cutsFloor141, Imp [] e.1 e.2 := (by simp [cutsFloor141])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt141 : Imp [] 141 5 :=
  imp_okE (e := (141,5)) (Q := cutsFloor141) (Or.inl rfl) (by decide +kernel) cutsFloorOk141

def cutsGrade141 : List (ℕ × ℕ) := []
lemma cutsGradeOk141 : ∀ e ∈ cutsGrade141, HasGrade 1 e := (by simp [cutsGrade141])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt141 : HasGrade 1 (141,5) :=
  checkedGrade (before := cutsGrade141) (e := (141,5)) floorAt141
    (fun e he => by simpa [gradedRow] using cutsGradeOk141 e he) (by decide +kernel)

def cutsFloor142 : List (ℕ × ℕ) := []
lemma cutsFloorOk142 : ∀ e ∈ cutsFloor142, Imp [] e.1 e.2 := (by simp [cutsFloor142])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt142 : Imp [] 142 7 :=
  imp_okE (e := (142,7)) (Q := cutsFloor142) (Or.inl rfl) (by decide +kernel) cutsFloorOk142

def cutsGrade142 : List (ℕ × ℕ) := []
lemma cutsGradeOk142 : ∀ e ∈ cutsGrade142, HasGrade 1 e := (by simp [cutsGrade142])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt142 : HasGrade 1 (142,7) :=
  checkedGrade (before := cutsGrade142) (e := (142,7)) floorAt142
    (fun e he => by simpa [gradedRow] using cutsGradeOk142 e he) (by decide +kernel)

def cutsFloor147 : List (ℕ × ℕ) := []
lemma cutsFloorOk147 : ∀ e ∈ cutsFloor147, Imp [] e.1 e.2 := (by simp [cutsFloor147])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt147 : Imp [] 147 5 :=
  imp_okE (e := (147,5)) (Q := cutsFloor147) (Or.inl rfl) (by decide +kernel) cutsFloorOk147

def cutsGrade147 : List (ℕ × ℕ) := []
lemma cutsGradeOk147 : ∀ e ∈ cutsGrade147, HasGrade 1 e := (by simp [cutsGrade147])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt147 : HasGrade 1 (147,5) :=
  checkedGrade (before := cutsGrade147) (e := (147,5)) floorAt147
    (fun e he => by simpa [gradedRow] using cutsGradeOk147 e he) (by decide +kernel)

def cutsFloor149 : List (ℕ × ℕ) := []
lemma cutsFloorOk149 : ∀ e ∈ cutsFloor149, Imp [] e.1 e.2 := (by simp [cutsFloor149])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt149 : Imp [] 149 5 :=
  imp_okE (e := (149,5)) (Q := cutsFloor149) (Or.inl rfl) (by decide +kernel) cutsFloorOk149

def cutsGrade149 : List (ℕ × ℕ) := []
lemma cutsGradeOk149 : ∀ e ∈ cutsGrade149, HasGrade 1 e := (by simp [cutsGrade149])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt149 : HasGrade 1 (149,5) :=
  checkedGrade (before := cutsGrade149) (e := (149,5)) floorAt149
    (fun e he => by simpa [gradedRow] using cutsGradeOk149 e he) (by decide +kernel)

def cutsFloor150 : List (ℕ × ℕ) := []
lemma cutsFloorOk150 : ∀ e ∈ cutsFloor150, Imp [] e.1 e.2 := (by simp [cutsFloor150])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt150 : Imp [] 150 7 :=
  imp_okE (e := (150,7)) (Q := cutsFloor150) (Or.inl rfl) (by decide +kernel) cutsFloorOk150

def cutsGrade150 : List (ℕ × ℕ) := []
lemma cutsGradeOk150 : ∀ e ∈ cutsGrade150, HasGrade 1 e := (by simp [cutsGrade150])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt150 : HasGrade 1 (150,7) :=
  checkedGrade (before := cutsGrade150) (e := (150,7)) floorAt150
    (fun e he => by simpa [gradedRow] using cutsGradeOk150 e he) (by decide +kernel)

def cutsFloor154 : List (ℕ × ℕ) := []
lemma cutsFloorOk154 : ∀ e ∈ cutsFloor154, Imp [] e.1 e.2 := (by simp [cutsFloor154])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt154 : Imp [] 154 5 :=
  imp_okE (e := (154,5)) (Q := cutsFloor154) (Or.inl rfl) (by decide +kernel) cutsFloorOk154

def cutsGrade154 : List (ℕ × ℕ) := []
lemma cutsGradeOk154 : ∀ e ∈ cutsGrade154, HasGrade 1 e := (by simp [cutsGrade154])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt154 : HasGrade 1 (154,5) :=
  checkedGrade (before := cutsGrade154) (e := (154,5)) floorAt154
    (fun e he => by simpa [gradedRow] using cutsGradeOk154 e he) (by decide +kernel)

def cutsFloor163 : List (ℕ × ℕ) := []
lemma cutsFloorOk163 : ∀ e ∈ cutsFloor163, Imp [] e.1 e.2 := (by simp [cutsFloor163])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt163 : Imp [] 163 5 :=
  imp_okE (e := (163,5)) (Q := cutsFloor163) (Or.inl rfl) (by decide +kernel) cutsFloorOk163

def cutsGrade163 : List (ℕ × ℕ) := []
lemma cutsGradeOk163 : ∀ e ∈ cutsGrade163, HasGrade 1 e := (by simp [cutsGrade163])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt163 : HasGrade 1 (163,5) :=
  checkedGrade (before := cutsGrade163) (e := (163,5)) floorAt163
    (fun e he => by simpa [gradedRow] using cutsGradeOk163 e he) (by decide +kernel)

def cutsFloor165 : List (ℕ × ℕ) := []
lemma cutsFloorOk165 : ∀ e ∈ cutsFloor165, Imp [] e.1 e.2 := (by simp [cutsFloor165])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt165 : Imp [] 165 5 :=
  imp_okE (e := (165,5)) (Q := cutsFloor165) (Or.inl rfl) (by decide +kernel) cutsFloorOk165

def cutsGrade165 : List (ℕ × ℕ) := []
lemma cutsGradeOk165 : ∀ e ∈ cutsGrade165, HasGrade 1 e := (by simp [cutsGrade165])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt165 : HasGrade 1 (165,5) :=
  checkedGrade (before := cutsGrade165) (e := (165,5)) floorAt165
    (fun e he => by simpa [gradedRow] using cutsGradeOk165 e he) (by decide +kernel)

def cutsFloor166 : List (ℕ × ℕ) := []
lemma cutsFloorOk166 : ∀ e ∈ cutsFloor166, Imp [] e.1 e.2 := (by simp [cutsFloor166])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt166 : Imp [] 166 7 :=
  imp_okE (e := (166,7)) (Q := cutsFloor166) (Or.inl rfl) (by decide +kernel) cutsFloorOk166

def cutsGrade166 : List (ℕ × ℕ) := []
lemma cutsGradeOk166 : ∀ e ∈ cutsGrade166, HasGrade 1 e := (by simp [cutsGrade166])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt166 : HasGrade 1 (166,7) :=
  checkedGrade (before := cutsGrade166) (e := (166,7)) floorAt166
    (fun e he => by simpa [gradedRow] using cutsGradeOk166 e he) (by decide +kernel)

def cutsFloor169 : List (ℕ × ℕ) := []
lemma cutsFloorOk169 : ∀ e ∈ cutsFloor169, Imp [] e.1 e.2 := (by simp [cutsFloor169])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt169 : Imp [] 169 4 :=
  imp_okE (e := (169,4)) (Q := cutsFloor169) (Or.inl rfl) (by decide +kernel) cutsFloorOk169

def cutsGrade169 : List (ℕ × ℕ) := []
lemma cutsGradeOk169 : ∀ e ∈ cutsGrade169, HasGrade 1 e := (by simp [cutsGrade169])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt169 : HasGrade 1 (169,4) :=
  checkedGrade (before := cutsGrade169) (e := (169,4)) floorAt169
    (fun e he => by simpa [gradedRow] using cutsGradeOk169 e he) (by decide +kernel)

def cutsFloor170 : List (ℕ × ℕ) := []
lemma cutsFloorOk170 : ∀ e ∈ cutsFloor170, Imp [] e.1 e.2 := (by simp [cutsFloor170])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt170 : Imp [] 170 5 :=
  imp_okE (e := (170,5)) (Q := cutsFloor170) (Or.inl rfl) (by decide +kernel) cutsFloorOk170

def cutsGrade170 : List (ℕ × ℕ) := []
lemma cutsGradeOk170 : ∀ e ∈ cutsGrade170, HasGrade 1 e := (by simp [cutsGrade170])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt170 : HasGrade 1 (170,5) :=
  checkedGrade (before := cutsGrade170) (e := (170,5)) floorAt170
    (fun e he => by simpa [gradedRow] using cutsGradeOk170 e he) (by decide +kernel)

def cutsFloor172 : List (ℕ × ℕ) := []
lemma cutsFloorOk172 : ∀ e ∈ cutsFloor172, Imp [] e.1 e.2 := (by simp [cutsFloor172])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt172 : Imp [] 172 5 :=
  imp_okE (e := (172,5)) (Q := cutsFloor172) (Or.inl rfl) (by decide +kernel) cutsFloorOk172

def cutsGrade172 : List (ℕ × ℕ) := []
lemma cutsGradeOk172 : ∀ e ∈ cutsGrade172, HasGrade 1 e := (by simp [cutsGrade172])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt172 : HasGrade 1 (172,5) :=
  checkedGrade (before := cutsGrade172) (e := (172,5)) floorAt172
    (fun e he => by simpa [gradedRow] using cutsGradeOk172 e he) (by decide +kernel)

def cutsFloor177 : List (ℕ × ℕ) := []
lemma cutsFloorOk177 : ∀ e ∈ cutsFloor177, Imp [] e.1 e.2 := (by simp [cutsFloor177])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt177 : Imp [] 177 4 :=
  imp_okE (e := (177,4)) (Q := cutsFloor177) (Or.inl rfl) (by decide +kernel) cutsFloorOk177

def cutsGrade177 : List (ℕ × ℕ) := []
lemma cutsGradeOk177 : ∀ e ∈ cutsGrade177, HasGrade 1 e := (by simp [cutsGrade177])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt177 : HasGrade 1 (177,4) :=
  checkedGrade (before := cutsGrade177) (e := (177,4)) floorAt177
    (fun e he => by simpa [gradedRow] using cutsGradeOk177 e he) (by decide +kernel)

def cutsFloor178 : List (ℕ × ℕ) := []
lemma cutsFloorOk178 : ∀ e ∈ cutsFloor178, Imp [] e.1 e.2 := (by simp [cutsFloor178])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt178 : Imp [] 178 5 :=
  imp_okE (e := (178,5)) (Q := cutsFloor178) (Or.inl rfl) (by decide +kernel) cutsFloorOk178

def cutsGrade178 : List (ℕ × ℕ) := []
lemma cutsGradeOk178 : ∀ e ∈ cutsGrade178, HasGrade 1 e := (by simp [cutsGrade178])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt178 : HasGrade 1 (178,5) :=
  checkedGrade (before := cutsGrade178) (e := (178,5)) floorAt178
    (fun e he => by simpa [gradedRow] using cutsGradeOk178 e he) (by decide +kernel)

def cutsFloor180 : List (ℕ × ℕ) := []
lemma cutsFloorOk180 : ∀ e ∈ cutsFloor180, Imp [] e.1 e.2 := (by simp [cutsFloor180])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt180 : Imp [] 180 5 :=
  imp_okE (e := (180,5)) (Q := cutsFloor180) (Or.inl rfl) (by decide +kernel) cutsFloorOk180

def cutsGrade180 : List (ℕ × ℕ) := []
lemma cutsGradeOk180 : ∀ e ∈ cutsGrade180, HasGrade 1 e := (by simp [cutsGrade180])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt180 : HasGrade 1 (180,5) :=
  checkedGrade (before := cutsGrade180) (e := (180,5)) floorAt180
    (fun e he => by simpa [gradedRow] using cutsGradeOk180 e he) (by decide +kernel)

def cutsFloor195 : List (ℕ × ℕ) := []
lemma cutsFloorOk195 : ∀ e ∈ cutsFloor195, Imp [] e.1 e.2 := (by simp [cutsFloor195])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt195 : Imp [] 195 5 :=
  imp_okE (e := (195,5)) (Q := cutsFloor195) (Or.inl rfl) (by decide +kernel) cutsFloorOk195

def cutsGrade195 : List (ℕ × ℕ) := []
lemma cutsGradeOk195 : ∀ e ∈ cutsGrade195, HasGrade 1 e := (by simp [cutsGrade195])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt195 : HasGrade 1 (195,5) :=
  checkedGrade (before := cutsGrade195) (e := (195,5)) floorAt195
    (fun e he => by simpa [gradedRow] using cutsGradeOk195 e he) (by decide +kernel)

def cutsFloor197 : List (ℕ × ℕ) := []
lemma cutsFloorOk197 : ∀ e ∈ cutsFloor197, Imp [] e.1 e.2 := (by simp [cutsFloor197])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt197 : Imp [] 197 5 :=
  imp_okE (e := (197,5)) (Q := cutsFloor197) (Or.inl rfl) (by decide +kernel) cutsFloorOk197

def cutsGrade197 : List (ℕ × ℕ) := []
lemma cutsGradeOk197 : ∀ e ∈ cutsGrade197, HasGrade 1 e := (by simp [cutsGrade197])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt197 : HasGrade 1 (197,5) :=
  checkedGrade (before := cutsGrade197) (e := (197,5)) floorAt197
    (fun e he => by simpa [gradedRow] using cutsGradeOk197 e he) (by decide +kernel)

def cutsFloor198 : List (ℕ × ℕ) := []
lemma cutsFloorOk198 : ∀ e ∈ cutsFloor198, Imp [] e.1 e.2 := (by simp [cutsFloor198])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt198 : Imp [] 198 7 :=
  imp_okE (e := (198,7)) (Q := cutsFloor198) (Or.inl rfl) (by decide +kernel) cutsFloorOk198

def cutsGrade198 : List (ℕ × ℕ) := []
lemma cutsGradeOk198 : ∀ e ∈ cutsGrade198, HasGrade 1 e := (by simp [cutsGrade198])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt198 : HasGrade 1 (198,7) :=
  checkedGrade (before := cutsGrade198) (e := (198,7)) floorAt198
    (fun e he => by simpa [gradedRow] using cutsGradeOk198 e he) (by decide +kernel)

def cutsFloor201 : List (ℕ × ℕ) := []
lemma cutsFloorOk201 : ∀ e ∈ cutsFloor201, Imp [] e.1 e.2 := (by simp [cutsFloor201])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt201 : Imp [] 201 4 :=
  imp_okE (e := (201,4)) (Q := cutsFloor201) (Or.inl rfl) (by decide +kernel) cutsFloorOk201

def cutsGrade201 : List (ℕ × ℕ) := []
lemma cutsGradeOk201 : ∀ e ∈ cutsGrade201, HasGrade 1 e := (by simp [cutsGrade201])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt201 : HasGrade 1 (201,4) :=
  checkedGrade (before := cutsGrade201) (e := (201,4)) floorAt201
    (fun e he => by simpa [gradedRow] using cutsGradeOk201 e he) (by decide +kernel)

def cutsFloor202 : List (ℕ × ℕ) := []
lemma cutsFloorOk202 : ∀ e ∈ cutsFloor202, Imp [] e.1 e.2 := (by simp [cutsFloor202])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt202 : Imp [] 202 5 :=
  imp_okE (e := (202,5)) (Q := cutsFloor202) (Or.inl rfl) (by decide +kernel) cutsFloorOk202

def cutsGrade202 : List (ℕ × ℕ) := []
lemma cutsGradeOk202 : ∀ e ∈ cutsGrade202, HasGrade 1 e := (by simp [cutsGrade202])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt202 : HasGrade 1 (202,5) :=
  checkedGrade (before := cutsGrade202) (e := (202,5)) floorAt202
    (fun e he => by simpa [gradedRow] using cutsGradeOk202 e he) (by decide +kernel)

def cutsFloor204 : List (ℕ × ℕ) := []
lemma cutsFloorOk204 : ∀ e ∈ cutsFloor204, Imp [] e.1 e.2 := (by simp [cutsFloor204])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt204 : Imp [] 204 5 :=
  imp_okE (e := (204,5)) (Q := cutsFloor204) (Or.inl rfl) (by decide +kernel) cutsFloorOk204

def cutsGrade204 : List (ℕ × ℕ) := []
lemma cutsGradeOk204 : ∀ e ∈ cutsGrade204, HasGrade 1 e := (by simp [cutsGrade204])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt204 : HasGrade 1 (204,5) :=
  checkedGrade (before := cutsGrade204) (e := (204,5)) floorAt204
    (fun e he => by simpa [gradedRow] using cutsGradeOk204 e he) (by decide +kernel)

def cutsFloor209 : List (ℕ × ℕ) := []
lemma cutsFloorOk209 : ∀ e ∈ cutsFloor209, Imp [] e.1 e.2 := (by simp [cutsFloor209])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt209 : Imp [] 209 4 :=
  imp_okE (e := (209,4)) (Q := cutsFloor209) (Or.inl rfl) (by decide +kernel) cutsFloorOk209

def cutsGrade209 : List (ℕ × ℕ) := []
lemma cutsGradeOk209 : ∀ e ∈ cutsGrade209, HasGrade 1 e := (by simp [cutsGrade209])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt209 : HasGrade 1 (209,4) :=
  checkedGrade (before := cutsGrade209) (e := (209,4)) floorAt209
    (fun e he => by simpa [gradedRow] using cutsGradeOk209 e he) (by decide +kernel)

def cutsFloor210 : List (ℕ × ℕ) := []
lemma cutsFloorOk210 : ∀ e ∈ cutsFloor210, Imp [] e.1 e.2 := (by simp [cutsFloor210])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt210 : Imp [] 210 5 :=
  imp_okE (e := (210,5)) (Q := cutsFloor210) (Or.inl rfl) (by decide +kernel) cutsFloorOk210

def cutsGrade210 : List (ℕ × ℕ) := []
lemma cutsGradeOk210 : ∀ e ∈ cutsGrade210, HasGrade 1 e := (by simp [cutsGrade210])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt210 : HasGrade 1 (210,5) :=
  checkedGrade (before := cutsGrade210) (e := (210,5)) floorAt210
    (fun e he => by simpa [gradedRow] using cutsGradeOk210 e he) (by decide +kernel)

def cutsFloor212 : List (ℕ × ℕ) := []
lemma cutsFloorOk212 : ∀ e ∈ cutsFloor212, Imp [] e.1 e.2 := (by simp [cutsFloor212])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt212 : Imp [] 212 5 :=
  imp_okE (e := (212,5)) (Q := cutsFloor212) (Or.inl rfl) (by decide +kernel) cutsFloorOk212

def cutsGrade212 : List (ℕ × ℕ) := []
lemma cutsGradeOk212 : ∀ e ∈ cutsGrade212, HasGrade 1 e := (by simp [cutsGrade212])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt212 : HasGrade 1 (212,5) :=
  checkedGrade (before := cutsGrade212) (e := (212,5)) floorAt212
    (fun e he => by simpa [gradedRow] using cutsGradeOk212 e he) (by decide +kernel)

def cutsFloor228 : List (ℕ × ℕ) := []
lemma cutsFloorOk228 : ∀ e ∈ cutsFloor228, Imp [] e.1 e.2 := (by simp [cutsFloor228])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt228 : Imp [] 228 5 :=
  imp_okE (e := (228,5)) (Q := cutsFloor228) (Or.inl rfl) (by decide +kernel) cutsFloorOk228

def cutsGrade228 : List (ℕ × ℕ) := []
lemma cutsGradeOk228 : ∀ e ∈ cutsGrade228, HasGrade 1 e := (by simp [cutsGrade228])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt228 : HasGrade 1 (228,5) :=
  checkedGrade (before := cutsGrade228) (e := (228,5)) floorAt228
    (fun e he => by simpa [gradedRow] using cutsGradeOk228 e he) (by decide +kernel)

def cutsFloor7 : List (ℕ × ℕ) := [(135, 7), (71, 7), (39, 7), (23, 7), (15, 7)]
lemma cutsFloorOk7 : ∀ e ∈ cutsFloor7, Imp [] e.1 e.2 := (consFloor floorAt135 (consFloor floorAt71 (consFloor floorAt39 (consFloor floorAt23 (consFloor floorAt15 (by simp))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt7 : Imp [] 7 10 :=
  imp_okE (e := (7,10)) (Q := cutsFloor7) (Or.inl rfl) (by decide +kernel) cutsFloorOk7
lemma gradeAt7 : HasGrade 1 (7,9) := gradeWeak (t := 1) floorAt7

def cutsFloor11 : List (ℕ × ℕ) := []
lemma cutsFloorOk11 : ∀ e ∈ cutsFloor11, Imp [] e.1 e.2 := (by simp [cutsFloor11])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt11 : Imp [] 11 8 :=
  imp_okE (e := (11,8)) (Q := cutsFloor11) (Or.inl rfl) (by decide +kernel) cutsFloorOk11

def cutsGrade11 : List (ℕ × ℕ) := []
lemma cutsGradeOk11 : ∀ e ∈ cutsGrade11, HasGrade 1 e := (by simp [cutsGrade11])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt11 : HasGrade 1 (11,8) :=
  checkedGrade (before := cutsGrade11) (e := (11,8)) floorAt11
    (fun e he => by simpa [gradedRow] using cutsGradeOk11 e he) (by decide +kernel)

def cutsFloor13 : List (ℕ × ℕ) := []
lemma cutsFloorOk13 : ∀ e ∈ cutsFloor13, Imp [] e.1 e.2 := (by simp [cutsFloor13])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt13 : Imp [] 13 8 :=
  imp_okE (e := (13,8)) (Q := cutsFloor13) (Or.inl rfl) (by decide +kernel) cutsFloorOk13

def cutsGrade13 : List (ℕ × ℕ) := []
lemma cutsGradeOk13 : ∀ e ∈ cutsGrade13, HasGrade 1 e := (by simp [cutsGrade13])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt13 : HasGrade 1 (13,8) :=
  checkedGrade (before := cutsGrade13) (e := (13,8)) floorAt13
    (fun e he => by simpa [gradedRow] using cutsGradeOk13 e he) (by decide +kernel)

def cutsFloor14 : List (ℕ × ℕ) := [(142, 7), (78, 7), (46, 7), (30, 7), (15, 7)]
lemma cutsFloorOk14 : ∀ e ∈ cutsFloor14, Imp [] e.1 e.2 := (consFloor floorAt142 (consFloor floorAt78 (consFloor floorAt46 (consFloor floorAt30 (consFloor floorAt15 (by simp))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt14 : Imp [] 14 10 :=
  imp_okE (e := (14,10)) (Q := cutsFloor14) (Or.inl rfl) (by decide +kernel) cutsFloorOk14
lemma gradeAt14 : HasGrade 1 (14,9) := gradeWeak (t := 1) floorAt14

def cutsFloor19 : List (ℕ × ℕ) := []
lemma cutsFloorOk19 : ∀ e ∈ cutsFloor19, Imp [] e.1 e.2 := (by simp [cutsFloor19])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt19 : Imp [] 19 8 :=
  imp_okE (e := (19,8)) (Q := cutsFloor19) (Or.inl rfl) (by decide +kernel) cutsFloorOk19

def cutsGrade19 : List (ℕ × ℕ) := []
lemma cutsGradeOk19 : ∀ e ∈ cutsGrade19, HasGrade 1 e := (by simp [cutsGrade19])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt19 : HasGrade 1 (19,8) :=
  checkedGrade (before := cutsGrade19) (e := (19,8)) floorAt19
    (fun e he => by simpa [gradedRow] using cutsGradeOk19 e he) (by decide +kernel)

def cutsFloor21 : List (ℕ × ℕ) := []
lemma cutsFloorOk21 : ∀ e ∈ cutsFloor21, Imp [] e.1 e.2 := (by simp [cutsFloor21])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt21 : Imp [] 21 8 :=
  imp_okE (e := (21,8)) (Q := cutsFloor21) (Or.inl rfl) (by decide +kernel) cutsFloorOk21

def cutsGrade21 : List (ℕ × ℕ) := []
lemma cutsGradeOk21 : ∀ e ∈ cutsGrade21, HasGrade 1 e := (by simp [cutsGrade21])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt21 : HasGrade 1 (21,8) :=
  checkedGrade (before := cutsGrade21) (e := (21,8)) floorAt21
    (fun e he => by simpa [gradedRow] using cutsGradeOk21 e he) (by decide +kernel)

def cutsFloor22 : List (ℕ × ℕ) := [(150, 7), (86, 7), (54, 7), (30, 7), (23, 7)]
lemma cutsFloorOk22 : ∀ e ∈ cutsFloor22, Imp [] e.1 e.2 := (consFloor floorAt150 (consFloor floorAt86 (consFloor floorAt54 (consFloor floorAt30 (consFloor floorAt23 (by simp))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt22 : Imp [] 22 10 :=
  imp_okE (e := (22,10)) (Q := cutsFloor22) (Or.inl rfl) (by decide +kernel) cutsFloorOk22
lemma gradeAt22 : HasGrade 1 (22,9) := gradeWeak (t := 1) floorAt22

def cutsFloor25 : List (ℕ × ℕ) := []
lemma cutsFloorOk25 : ∀ e ∈ cutsFloor25, Imp [] e.1 e.2 := (by simp [cutsFloor25])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt25 : Imp [] 25 8 :=
  imp_okE (e := (25,8)) (Q := cutsFloor25) (Or.inl rfl) (by decide +kernel) cutsFloorOk25

def cutsGrade25 : List (ℕ × ℕ) := []
lemma cutsGradeOk25 : ∀ e ∈ cutsGrade25, HasGrade 1 e := (by simp [cutsGrade25])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt25 : HasGrade 1 (25,8) :=
  checkedGrade (before := cutsGrade25) (e := (25,8)) floorAt25
    (fun e he => by simpa [gradedRow] using cutsGradeOk25 e he) (by decide +kernel)

def cutsFloor26 : List (ℕ × ℕ) := []
lemma cutsFloorOk26 : ∀ e ∈ cutsFloor26, Imp [] e.1 e.2 := (by simp [cutsFloor26])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt26 : Imp [] 26 8 :=
  imp_okE (e := (26,8)) (Q := cutsFloor26) (Or.inl rfl) (by decide +kernel) cutsFloorOk26

def cutsGrade26 : List (ℕ × ℕ) := []
lemma cutsGradeOk26 : ∀ e ∈ cutsGrade26, HasGrade 1 e := (by simp [cutsGrade26])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt26 : HasGrade 1 (26,8) :=
  checkedGrade (before := cutsGrade26) (e := (26,8)) floorAt26
    (fun e he => by simpa [gradedRow] using cutsGradeOk26 e he) (by decide +kernel)

def cutsFloor28 : List (ℕ × ℕ) := []
lemma cutsFloorOk28 : ∀ e ∈ cutsFloor28, Imp [] e.1 e.2 := (by simp [cutsFloor28])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt28 : Imp [] 28 8 :=
  imp_okE (e := (28,8)) (Q := cutsFloor28) (Or.inl rfl) (by decide +kernel) cutsFloorOk28

def cutsGrade28 : List (ℕ × ℕ) := []
lemma cutsGradeOk28 : ∀ e ∈ cutsGrade28, HasGrade 1 e := (by simp [cutsGrade28])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt28 : HasGrade 1 (28,8) :=
  checkedGrade (before := cutsGrade28) (e := (28,8)) floorAt28
    (fun e he => by simpa [gradedRow] using cutsGradeOk28 e he) (by decide +kernel)

def cutsFloor35 : List (ℕ × ℕ) := []
lemma cutsFloorOk35 : ∀ e ∈ cutsFloor35, Imp [] e.1 e.2 := (by simp [cutsFloor35])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt35 : Imp [] 35 8 :=
  imp_okE (e := (35,8)) (Q := cutsFloor35) (Or.inl rfl) (by decide +kernel) cutsFloorOk35

def cutsGrade35 : List (ℕ × ℕ) := []
lemma cutsGradeOk35 : ∀ e ∈ cutsGrade35, HasGrade 1 e := (by simp [cutsGrade35])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt35 : HasGrade 1 (35,8) :=
  checkedGrade (before := cutsGrade35) (e := (35,8)) floorAt35
    (fun e he => by simpa [gradedRow] using cutsGradeOk35 e he) (by decide +kernel)

def cutsFloor37 : List (ℕ × ℕ) := []
lemma cutsFloorOk37 : ∀ e ∈ cutsFloor37, Imp [] e.1 e.2 := (by simp [cutsFloor37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt37 : Imp [] 37 8 :=
  imp_okE (e := (37,8)) (Q := cutsFloor37) (Or.inl rfl) (by decide +kernel) cutsFloorOk37

def cutsGrade37 : List (ℕ × ℕ) := []
lemma cutsGradeOk37 : ∀ e ∈ cutsGrade37, HasGrade 1 e := (by simp [cutsGrade37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt37 : HasGrade 1 (37,8) :=
  checkedGrade (before := cutsGrade37) (e := (37,8)) floorAt37
    (fun e he => by simpa [gradedRow] using cutsGradeOk37 e he) (by decide +kernel)

def cutsFloor38 : List (ℕ × ℕ) := [(166, 7), (102, 7), (54, 7), (46, 7), (39, 7)]
lemma cutsFloorOk38 : ∀ e ∈ cutsFloor38, Imp [] e.1 e.2 := (consFloor floorAt166 (consFloor floorAt102 (consFloor floorAt54 (consFloor floorAt46 (consFloor floorAt39 (by simp))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt38 : Imp [] 38 10 :=
  imp_okE (e := (38,10)) (Q := cutsFloor38) (Or.inl rfl) (by decide +kernel) cutsFloorOk38
lemma gradeAt38 : HasGrade 1 (38,9) := gradeWeak (t := 1) floorAt38

def cutsFloor41 : List (ℕ × ℕ) := []
lemma cutsFloorOk41 : ∀ e ∈ cutsFloor41, Imp [] e.1 e.2 := (by simp [cutsFloor41])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt41 : Imp [] 41 7 :=
  imp_okE (e := (41,7)) (Q := cutsFloor41) (Or.inl rfl) (by decide +kernel) cutsFloorOk41

def cutsGrade41 : List (ℕ × ℕ) := []
lemma cutsGradeOk41 : ∀ e ∈ cutsGrade41, HasGrade 1 e := (by simp [cutsGrade41])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt41 : HasGrade 1 (41,7) :=
  checkedGrade (before := cutsGrade41) (e := (41,7)) floorAt41
    (fun e he => by simpa [gradedRow] using cutsGradeOk41 e he) (by decide +kernel)

def cutsFloor42 : List (ℕ × ℕ) := []
lemma cutsFloorOk42 : ∀ e ∈ cutsFloor42, Imp [] e.1 e.2 := (by simp [cutsFloor42])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt42 : Imp [] 42 8 :=
  imp_okE (e := (42,8)) (Q := cutsFloor42) (Or.inl rfl) (by decide +kernel) cutsFloorOk42

def cutsGrade42 : List (ℕ × ℕ) := []
lemma cutsGradeOk42 : ∀ e ∈ cutsGrade42, HasGrade 1 e := (by simp [cutsGrade42])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt42 : HasGrade 1 (42,8) :=
  checkedGrade (before := cutsGrade42) (e := (42,8)) floorAt42
    (fun e he => by simpa [gradedRow] using cutsGradeOk42 e he) (by decide +kernel)

def cutsFloor44 : List (ℕ × ℕ) := []
lemma cutsFloorOk44 : ∀ e ∈ cutsFloor44, Imp [] e.1 e.2 := (by simp [cutsFloor44])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt44 : Imp [] 44 8 :=
  imp_okE (e := (44,8)) (Q := cutsFloor44) (Or.inl rfl) (by decide +kernel) cutsFloorOk44

def cutsGrade44 : List (ℕ × ℕ) := []
lemma cutsGradeOk44 : ∀ e ∈ cutsGrade44, HasGrade 1 e := (by simp [cutsGrade44])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt44 : HasGrade 1 (44,8) :=
  checkedGrade (before := cutsGrade44) (e := (44,8)) floorAt44
    (fun e he => by simpa [gradedRow] using cutsGradeOk44 e he) (by decide +kernel)

def cutsFloor49 : List (ℕ × ℕ) := []
lemma cutsFloorOk49 : ∀ e ∈ cutsFloor49, Imp [] e.1 e.2 := (by simp [cutsFloor49])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt49 : Imp [] 49 7 :=
  imp_okE (e := (49,7)) (Q := cutsFloor49) (Or.inl rfl) (by decide +kernel) cutsFloorOk49

def cutsGrade49 : List (ℕ × ℕ) := []
lemma cutsGradeOk49 : ∀ e ∈ cutsGrade49, HasGrade 1 e := (by simp [cutsGrade49])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt49 : HasGrade 1 (49,7) :=
  checkedGrade (before := cutsGrade49) (e := (49,7)) floorAt49
    (fun e he => by simpa [gradedRow] using cutsGradeOk49 e he) (by decide +kernel)

def cutsFloor50 : List (ℕ × ℕ) := []
lemma cutsFloorOk50 : ∀ e ∈ cutsFloor50, Imp [] e.1 e.2 := (by simp [cutsFloor50])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt50 : Imp [] 50 8 :=
  imp_okE (e := (50,8)) (Q := cutsFloor50) (Or.inl rfl) (by decide +kernel) cutsFloorOk50

def cutsGrade50 : List (ℕ × ℕ) := []
lemma cutsGradeOk50 : ∀ e ∈ cutsGrade50, HasGrade 1 e := (by simp [cutsGrade50])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt50 : HasGrade 1 (50,8) :=
  checkedGrade (before := cutsGrade50) (e := (50,8)) floorAt50
    (fun e he => by simpa [gradedRow] using cutsGradeOk50 e he) (by decide +kernel)

def cutsFloor52 : List (ℕ × ℕ) := []
lemma cutsFloorOk52 : ∀ e ∈ cutsFloor52, Imp [] e.1 e.2 := (by simp [cutsFloor52])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt52 : Imp [] 52 8 :=
  imp_okE (e := (52,8)) (Q := cutsFloor52) (Or.inl rfl) (by decide +kernel) cutsFloorOk52

def cutsGrade52 : List (ℕ × ℕ) := []
lemma cutsGradeOk52 : ∀ e ∈ cutsGrade52, HasGrade 1 e := (by simp [cutsGrade52])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt52 : HasGrade 1 (52,8) :=
  checkedGrade (before := cutsGrade52) (e := (52,8)) floorAt52
    (fun e he => by simpa [gradedRow] using cutsGradeOk52 e he) (by decide +kernel)

def cutsFloor56 : List (ℕ × ℕ) := []
lemma cutsFloorOk56 : ∀ e ∈ cutsFloor56, Imp [] e.1 e.2 := (by simp [cutsFloor56])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt56 : Imp [] 56 6 :=
  imp_okE (e := (56,6)) (Q := cutsFloor56) (Or.inl rfl) (by decide +kernel) cutsFloorOk56

def cutsGrade56 : List (ℕ × ℕ) := []
lemma cutsGradeOk56 : ∀ e ∈ cutsGrade56, HasGrade 1 e := (by simp [cutsGrade56])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt56 : HasGrade 1 (56,6) :=
  checkedGrade (before := cutsGrade56) (e := (56,6)) floorAt56
    (fun e he => by simpa [gradedRow] using cutsGradeOk56 e he) (by decide +kernel)

def cutsFloor67 : List (ℕ × ℕ) := []
lemma cutsFloorOk67 : ∀ e ∈ cutsFloor67, Imp [] e.1 e.2 := (by simp [cutsFloor67])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt67 : Imp [] 67 8 :=
  imp_okE (e := (67,8)) (Q := cutsFloor67) (Or.inl rfl) (by decide +kernel) cutsFloorOk67

def cutsGrade67 : List (ℕ × ℕ) := []
lemma cutsGradeOk67 : ∀ e ∈ cutsGrade67, HasGrade 1 e := (by simp [cutsGrade67])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt67 : HasGrade 1 (67,8) :=
  checkedGrade (before := cutsGrade67) (e := (67,8)) floorAt67
    (fun e he => by simpa [gradedRow] using cutsGradeOk67 e he) (by decide +kernel)

def cutsFloor69 : List (ℕ × ℕ) := []
lemma cutsFloorOk69 : ∀ e ∈ cutsFloor69, Imp [] e.1 e.2 := (by simp [cutsFloor69])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt69 : Imp [] 69 8 :=
  imp_okE (e := (69,8)) (Q := cutsFloor69) (Or.inl rfl) (by decide +kernel) cutsFloorOk69

def cutsGrade69 : List (ℕ × ℕ) := []
lemma cutsGradeOk69 : ∀ e ∈ cutsGrade69, HasGrade 1 e := (by simp [cutsGrade69])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt69 : HasGrade 1 (69,8) :=
  checkedGrade (before := cutsGrade69) (e := (69,8)) floorAt69
    (fun e he => by simpa [gradedRow] using cutsGradeOk69 e he) (by decide +kernel)

def cutsFloor70 : List (ℕ × ℕ) := [(198, 7), (102, 7), (86, 7), (78, 7), (71, 7)]
lemma cutsFloorOk70 : ∀ e ∈ cutsFloor70, Imp [] e.1 e.2 := (consFloor floorAt198 (consFloor floorAt102 (consFloor floorAt86 (consFloor floorAt78 (consFloor floorAt71 (by simp))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt70 : Imp [] 70 10 :=
  imp_okE (e := (70,10)) (Q := cutsFloor70) (Or.inl rfl) (by decide +kernel) cutsFloorOk70
lemma gradeAt70 : HasGrade 1 (70,9) := gradeWeak (t := 1) floorAt70

def cutsFloor73 : List (ℕ × ℕ) := []
lemma cutsFloorOk73 : ∀ e ∈ cutsFloor73, Imp [] e.1 e.2 := (by simp [cutsFloor73])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt73 : Imp [] 73 7 :=
  imp_okE (e := (73,7)) (Q := cutsFloor73) (Or.inl rfl) (by decide +kernel) cutsFloorOk73

def cutsGrade73 : List (ℕ × ℕ) := []
lemma cutsGradeOk73 : ∀ e ∈ cutsGrade73, HasGrade 1 e := (by simp [cutsGrade73])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt73 : HasGrade 1 (73,7) :=
  checkedGrade (before := cutsGrade73) (e := (73,7)) floorAt73
    (fun e he => by simpa [gradedRow] using cutsGradeOk73 e he) (by decide +kernel)

def cutsFloor74 : List (ℕ × ℕ) := []
lemma cutsFloorOk74 : ∀ e ∈ cutsFloor74, Imp [] e.1 e.2 := (by simp [cutsFloor74])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt74 : Imp [] 74 8 :=
  imp_okE (e := (74,8)) (Q := cutsFloor74) (Or.inl rfl) (by decide +kernel) cutsFloorOk74

def cutsGrade74 : List (ℕ × ℕ) := []
lemma cutsGradeOk74 : ∀ e ∈ cutsGrade74, HasGrade 1 e := (by simp [cutsGrade74])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt74 : HasGrade 1 (74,8) :=
  checkedGrade (before := cutsGrade74) (e := (74,8)) floorAt74
    (fun e he => by simpa [gradedRow] using cutsGradeOk74 e he) (by decide +kernel)

def cutsFloor76 : List (ℕ × ℕ) := []
lemma cutsFloorOk76 : ∀ e ∈ cutsFloor76, Imp [] e.1 e.2 := (by simp [cutsFloor76])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt76 : Imp [] 76 8 :=
  imp_okE (e := (76,8)) (Q := cutsFloor76) (Or.inl rfl) (by decide +kernel) cutsFloorOk76

def cutsGrade76 : List (ℕ × ℕ) := []
lemma cutsGradeOk76 : ∀ e ∈ cutsGrade76, HasGrade 1 e := (by simp [cutsGrade76])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt76 : HasGrade 1 (76,8) :=
  checkedGrade (before := cutsGrade76) (e := (76,8)) floorAt76
    (fun e he => by simpa [gradedRow] using cutsGradeOk76 e he) (by decide +kernel)

def cutsFloor81 : List (ℕ × ℕ) := []
lemma cutsFloorOk81 : ∀ e ∈ cutsFloor81, Imp [] e.1 e.2 := (by simp [cutsFloor81])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt81 : Imp [] 81 7 :=
  imp_okE (e := (81,7)) (Q := cutsFloor81) (Or.inl rfl) (by decide +kernel) cutsFloorOk81

def cutsGrade81 : List (ℕ × ℕ) := []
lemma cutsGradeOk81 : ∀ e ∈ cutsGrade81, HasGrade 1 e := (by simp [cutsGrade81])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt81 : HasGrade 1 (81,7) :=
  checkedGrade (before := cutsGrade81) (e := (81,7)) floorAt81
    (fun e he => by simpa [gradedRow] using cutsGradeOk81 e he) (by decide +kernel)

def cutsFloor82 : List (ℕ × ℕ) := []
lemma cutsFloorOk82 : ∀ e ∈ cutsFloor82, Imp [] e.1 e.2 := (by simp [cutsFloor82])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt82 : Imp [] 82 8 :=
  imp_okE (e := (82,8)) (Q := cutsFloor82) (Or.inl rfl) (by decide +kernel) cutsFloorOk82

def cutsGrade82 : List (ℕ × ℕ) := []
lemma cutsGradeOk82 : ∀ e ∈ cutsGrade82, HasGrade 1 e := (by simp [cutsGrade82])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt82 : HasGrade 1 (82,8) :=
  checkedGrade (before := cutsGrade82) (e := (82,8)) floorAt82
    (fun e he => by simpa [gradedRow] using cutsGradeOk82 e he) (by decide +kernel)

def cutsFloor84 : List (ℕ × ℕ) := []
lemma cutsFloorOk84 : ∀ e ∈ cutsFloor84, Imp [] e.1 e.2 := (by simp [cutsFloor84])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt84 : Imp [] 84 8 :=
  imp_okE (e := (84,8)) (Q := cutsFloor84) (Or.inl rfl) (by decide +kernel) cutsFloorOk84

def cutsGrade84 : List (ℕ × ℕ) := []
lemma cutsGradeOk84 : ∀ e ∈ cutsGrade84, HasGrade 1 e := (by simp [cutsGrade84])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt84 : HasGrade 1 (84,8) :=
  checkedGrade (before := cutsGrade84) (e := (84,8)) floorAt84
    (fun e he => by simpa [gradedRow] using cutsGradeOk84 e he) (by decide +kernel)

def cutsFloor88 : List (ℕ × ℕ) := []
lemma cutsFloorOk88 : ∀ e ∈ cutsFloor88, Imp [] e.1 e.2 := (by simp [cutsFloor88])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt88 : Imp [] 88 6 :=
  imp_okE (e := (88,6)) (Q := cutsFloor88) (Or.inl rfl) (by decide +kernel) cutsFloorOk88

def cutsGrade88 : List (ℕ × ℕ) := []
lemma cutsGradeOk88 : ∀ e ∈ cutsGrade88, HasGrade 1 e := (by simp [cutsGrade88])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt88 : HasGrade 1 (88,6) :=
  checkedGrade (before := cutsGrade88) (e := (88,6)) floorAt88
    (fun e he => by simpa [gradedRow] using cutsGradeOk88 e he) (by decide +kernel)

def cutsFloor97 : List (ℕ × ℕ) := []
lemma cutsFloorOk97 : ∀ e ∈ cutsFloor97, Imp [] e.1 e.2 := (by simp [cutsFloor97])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt97 : Imp [] 97 8 :=
  imp_okE (e := (97,8)) (Q := cutsFloor97) (Or.inl rfl) (by decide +kernel) cutsFloorOk97

def cutsGrade97 : List (ℕ × ℕ) := []
lemma cutsGradeOk97 : ∀ e ∈ cutsGrade97, HasGrade 1 e := (by simp [cutsGrade97])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt97 : HasGrade 1 (97,8) :=
  checkedGrade (before := cutsGrade97) (e := (97,8)) floorAt97
    (fun e he => by simpa [gradedRow] using cutsGradeOk97 e he) (by decide +kernel)

def cutsFloor98 : List (ℕ × ℕ) := []
lemma cutsFloorOk98 : ∀ e ∈ cutsFloor98, Imp [] e.1 e.2 := (by simp [cutsFloor98])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt98 : Imp [] 98 8 :=
  imp_okE (e := (98,8)) (Q := cutsFloor98) (Or.inl rfl) (by decide +kernel) cutsFloorOk98

def cutsGrade98 : List (ℕ × ℕ) := []
lemma cutsGradeOk98 : ∀ e ∈ cutsGrade98, HasGrade 1 e := (by simp [cutsGrade98])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt98 : HasGrade 1 (98,8) :=
  checkedGrade (before := cutsGrade98) (e := (98,8)) floorAt98
    (fun e he => by simpa [gradedRow] using cutsGradeOk98 e he) (by decide +kernel)

def cutsFloor100 : List (ℕ × ℕ) := []
lemma cutsFloorOk100 : ∀ e ∈ cutsFloor100, Imp [] e.1 e.2 := (by simp [cutsFloor100])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt100 : Imp [] 100 8 :=
  imp_okE (e := (100,8)) (Q := cutsFloor100) (Or.inl rfl) (by decide +kernel) cutsFloorOk100

def cutsGrade100 : List (ℕ × ℕ) := []
lemma cutsGradeOk100 : ∀ e ∈ cutsGrade100, HasGrade 1 e := (by simp [cutsGrade100])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt100 : HasGrade 1 (100,8) :=
  checkedGrade (before := cutsGrade100) (e := (100,8)) floorAt100
    (fun e he => by simpa [gradedRow] using cutsGradeOk100 e he) (by decide +kernel)

def cutsFloor104 : List (ℕ × ℕ) := []
lemma cutsFloorOk104 : ∀ e ∈ cutsFloor104, Imp [] e.1 e.2 := (by simp [cutsFloor104])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt104 : Imp [] 104 6 :=
  imp_okE (e := (104,6)) (Q := cutsFloor104) (Or.inl rfl) (by decide +kernel) cutsFloorOk104

def cutsGrade104 : List (ℕ × ℕ) := []
lemma cutsGradeOk104 : ∀ e ∈ cutsGrade104, HasGrade 1 e := (by simp [cutsGrade104])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt104 : HasGrade 1 (104,6) :=
  checkedGrade (before := cutsGrade104) (e := (104,6)) floorAt104
    (fun e he => by simpa [gradedRow] using cutsGradeOk104 e he) (by decide +kernel)

def cutsFloor112 : List (ℕ × ℕ) := []
lemma cutsFloorOk112 : ∀ e ∈ cutsFloor112, Imp [] e.1 e.2 := (by simp [cutsFloor112])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt112 : Imp [] 112 6 :=
  imp_okE (e := (112,6)) (Q := cutsFloor112) (Or.inl rfl) (by decide +kernel) cutsFloorOk112

def cutsGrade112 : List (ℕ × ℕ) := []
lemma cutsGradeOk112 : ∀ e ∈ cutsGrade112, HasGrade 1 e := (by simp [cutsGrade112])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt112 : HasGrade 1 (112,6) :=
  checkedGrade (before := cutsGrade112) (e := (112,6)) floorAt112
    (fun e he => by simpa [gradedRow] using cutsGradeOk112 e he) (by decide +kernel)

def cutsFloor131 : List (ℕ × ℕ) := []
lemma cutsFloorOk131 : ∀ e ∈ cutsFloor131, Imp [] e.1 e.2 := (by simp [cutsFloor131])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt131 : Imp [] 131 8 :=
  imp_okE (e := (131,8)) (Q := cutsFloor131) (Or.inl rfl) (by decide +kernel) cutsFloorOk131

def cutsGrade131 : List (ℕ × ℕ) := []
lemma cutsGradeOk131 : ∀ e ∈ cutsGrade131, HasGrade 1 e := (by simp [cutsGrade131])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt131 : HasGrade 1 (131,8) :=
  checkedGrade (before := cutsGrade131) (e := (131,8)) floorAt131
    (fun e he => by simpa [gradedRow] using cutsGradeOk131 e he) (by decide +kernel)

def cutsFloor133 : List (ℕ × ℕ) := []
lemma cutsFloorOk133 : ∀ e ∈ cutsFloor133, Imp [] e.1 e.2 := (by simp [cutsFloor133])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt133 : Imp [] 133 8 :=
  imp_okE (e := (133,8)) (Q := cutsFloor133) (Or.inl rfl) (by decide +kernel) cutsFloorOk133

def cutsGrade133 : List (ℕ × ℕ) := []
lemma cutsGradeOk133 : ∀ e ∈ cutsGrade133, HasGrade 1 e := (by simp [cutsGrade133])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt133 : HasGrade 1 (133,8) :=
  checkedGrade (before := cutsGrade133) (e := (133,8)) floorAt133
    (fun e he => by simpa [gradedRow] using cutsGradeOk133 e he) (by decide +kernel)

def cutsFloor134 : List (ℕ × ℕ) := [(198, 7), (166, 7), (150, 7), (142, 7), (135, 7)]
lemma cutsFloorOk134 : ∀ e ∈ cutsFloor134, Imp [] e.1 e.2 := (consFloor floorAt198 (consFloor floorAt166 (consFloor floorAt150 (consFloor floorAt142 (consFloor floorAt135 (by simp))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt134 : Imp [] 134 10 :=
  imp_okE (e := (134,10)) (Q := cutsFloor134) (Or.inl rfl) (by decide +kernel) cutsFloorOk134
lemma gradeAt134 : HasGrade 1 (134,9) := gradeWeak (t := 1) floorAt134

def cutsFloor137 : List (ℕ × ℕ) := []
lemma cutsFloorOk137 : ∀ e ∈ cutsFloor137, Imp [] e.1 e.2 := (by simp [cutsFloor137])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt137 : Imp [] 137 7 :=
  imp_okE (e := (137,7)) (Q := cutsFloor137) (Or.inl rfl) (by decide +kernel) cutsFloorOk137

def cutsGrade137 : List (ℕ × ℕ) := []
lemma cutsGradeOk137 : ∀ e ∈ cutsGrade137, HasGrade 1 e := (by simp [cutsGrade137])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt137 : HasGrade 1 (137,7) :=
  checkedGrade (before := cutsGrade137) (e := (137,7)) floorAt137
    (fun e he => by simpa [gradedRow] using cutsGradeOk137 e he) (by decide +kernel)

def cutsFloor138 : List (ℕ × ℕ) := []
lemma cutsFloorOk138 : ∀ e ∈ cutsFloor138, Imp [] e.1 e.2 := (by simp [cutsFloor138])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt138 : Imp [] 138 8 :=
  imp_okE (e := (138,8)) (Q := cutsFloor138) (Or.inl rfl) (by decide +kernel) cutsFloorOk138

def cutsGrade138 : List (ℕ × ℕ) := []
lemma cutsGradeOk138 : ∀ e ∈ cutsGrade138, HasGrade 1 e := (by simp [cutsGrade138])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt138 : HasGrade 1 (138,8) :=
  checkedGrade (before := cutsGrade138) (e := (138,8)) floorAt138
    (fun e he => by simpa [gradedRow] using cutsGradeOk138 e he) (by decide +kernel)

def cutsFloor140 : List (ℕ × ℕ) := []
lemma cutsFloorOk140 : ∀ e ∈ cutsFloor140, Imp [] e.1 e.2 := (by simp [cutsFloor140])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt140 : Imp [] 140 8 :=
  imp_okE (e := (140,8)) (Q := cutsFloor140) (Or.inl rfl) (by decide +kernel) cutsFloorOk140

def cutsGrade140 : List (ℕ × ℕ) := []
lemma cutsGradeOk140 : ∀ e ∈ cutsGrade140, HasGrade 1 e := (by simp [cutsGrade140])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt140 : HasGrade 1 (140,8) :=
  checkedGrade (before := cutsGrade140) (e := (140,8)) floorAt140
    (fun e he => by simpa [gradedRow] using cutsGradeOk140 e he) (by decide +kernel)

def cutsFloor145 : List (ℕ × ℕ) := []
lemma cutsFloorOk145 : ∀ e ∈ cutsFloor145, Imp [] e.1 e.2 := (by simp [cutsFloor145])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt145 : Imp [] 145 7 :=
  imp_okE (e := (145,7)) (Q := cutsFloor145) (Or.inl rfl) (by decide +kernel) cutsFloorOk145

def cutsGrade145 : List (ℕ × ℕ) := []
lemma cutsGradeOk145 : ∀ e ∈ cutsGrade145, HasGrade 1 e := (by simp [cutsGrade145])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt145 : HasGrade 1 (145,7) :=
  checkedGrade (before := cutsGrade145) (e := (145,7)) floorAt145
    (fun e he => by simpa [gradedRow] using cutsGradeOk145 e he) (by decide +kernel)

def cutsFloor146 : List (ℕ × ℕ) := []
lemma cutsFloorOk146 : ∀ e ∈ cutsFloor146, Imp [] e.1 e.2 := (by simp [cutsFloor146])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt146 : Imp [] 146 8 :=
  imp_okE (e := (146,8)) (Q := cutsFloor146) (Or.inl rfl) (by decide +kernel) cutsFloorOk146

def cutsGrade146 : List (ℕ × ℕ) := []
lemma cutsGradeOk146 : ∀ e ∈ cutsGrade146, HasGrade 1 e := (by simp [cutsGrade146])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt146 : HasGrade 1 (146,8) :=
  checkedGrade (before := cutsGrade146) (e := (146,8)) floorAt146
    (fun e he => by simpa [gradedRow] using cutsGradeOk146 e he) (by decide +kernel)

def cutsFloor148 : List (ℕ × ℕ) := []
lemma cutsFloorOk148 : ∀ e ∈ cutsFloor148, Imp [] e.1 e.2 := (by simp [cutsFloor148])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt148 : Imp [] 148 8 :=
  imp_okE (e := (148,8)) (Q := cutsFloor148) (Or.inl rfl) (by decide +kernel) cutsFloorOk148

def cutsGrade148 : List (ℕ × ℕ) := []
lemma cutsGradeOk148 : ∀ e ∈ cutsGrade148, HasGrade 1 e := (by simp [cutsGrade148])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt148 : HasGrade 1 (148,8) :=
  checkedGrade (before := cutsGrade148) (e := (148,8)) floorAt148
    (fun e he => by simpa [gradedRow] using cutsGradeOk148 e he) (by decide +kernel)

def cutsFloor161 : List (ℕ × ℕ) := []
lemma cutsFloorOk161 : ∀ e ∈ cutsFloor161, Imp [] e.1 e.2 := (by simp [cutsFloor161])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt161 : Imp [] 161 7 :=
  imp_okE (e := (161,7)) (Q := cutsFloor161) (Or.inl rfl) (by decide +kernel) cutsFloorOk161

def cutsGrade161 : List (ℕ × ℕ) := []
lemma cutsGradeOk161 : ∀ e ∈ cutsGrade161, HasGrade 1 e := (by simp [cutsGrade161])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt161 : HasGrade 1 (161,7) :=
  checkedGrade (before := cutsGrade161) (e := (161,7)) floorAt161
    (fun e he => by simpa [gradedRow] using cutsGradeOk161 e he) (by decide +kernel)

def cutsFloor162 : List (ℕ × ℕ) := []
lemma cutsFloorOk162 : ∀ e ∈ cutsFloor162, Imp [] e.1 e.2 := (by simp [cutsFloor162])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt162 : Imp [] 162 8 :=
  imp_okE (e := (162,8)) (Q := cutsFloor162) (Or.inl rfl) (by decide +kernel) cutsFloorOk162

def cutsGrade162 : List (ℕ × ℕ) := []
lemma cutsGradeOk162 : ∀ e ∈ cutsGrade162, HasGrade 1 e := (by simp [cutsGrade162])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt162 : HasGrade 1 (162,8) :=
  checkedGrade (before := cutsGrade162) (e := (162,8)) floorAt162
    (fun e he => by simpa [gradedRow] using cutsGradeOk162 e he) (by decide +kernel)

def cutsFloor164 : List (ℕ × ℕ) := []
lemma cutsFloorOk164 : ∀ e ∈ cutsFloor164, Imp [] e.1 e.2 := (by simp [cutsFloor164])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt164 : Imp [] 164 8 :=
  imp_okE (e := (164,8)) (Q := cutsFloor164) (Or.inl rfl) (by decide +kernel) cutsFloorOk164

def cutsGrade164 : List (ℕ × ℕ) := []
lemma cutsGradeOk164 : ∀ e ∈ cutsGrade164, HasGrade 1 e := (by simp [cutsGrade164])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt164 : HasGrade 1 (164,8) :=
  checkedGrade (before := cutsGrade164) (e := (164,8)) floorAt164
    (fun e he => by simpa [gradedRow] using cutsGradeOk164 e he) (by decide +kernel)

def cutsFloor168 : List (ℕ × ℕ) := []
lemma cutsFloorOk168 : ∀ e ∈ cutsFloor168, Imp [] e.1 e.2 := (by simp [cutsFloor168])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt168 : Imp [] 168 6 :=
  imp_okE (e := (168,6)) (Q := cutsFloor168) (Or.inl rfl) (by decide +kernel) cutsFloorOk168

def cutsGrade168 : List (ℕ × ℕ) := []
lemma cutsGradeOk168 : ∀ e ∈ cutsGrade168, HasGrade 1 e := (by simp [cutsGrade168])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt168 : HasGrade 1 (168,6) :=
  checkedGrade (before := cutsGrade168) (e := (168,6)) floorAt168
    (fun e he => by simpa [gradedRow] using cutsGradeOk168 e he) (by decide +kernel)

def cutsFloor176 : List (ℕ × ℕ) := []
lemma cutsFloorOk176 : ∀ e ∈ cutsFloor176, Imp [] e.1 e.2 := (by simp [cutsFloor176])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt176 : Imp [] 176 6 :=
  imp_okE (e := (176,6)) (Q := cutsFloor176) (Or.inl rfl) (by decide +kernel) cutsFloorOk176

def cutsGrade176 : List (ℕ × ℕ) := []
lemma cutsGradeOk176 : ∀ e ∈ cutsGrade176, HasGrade 1 e := (by simp [cutsGrade176])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt176 : HasGrade 1 (176,6) :=
  checkedGrade (before := cutsGrade176) (e := (176,6)) floorAt176
    (fun e he => by simpa [gradedRow] using cutsGradeOk176 e he) (by decide +kernel)

def cutsFloor193 : List (ℕ × ℕ) := []
lemma cutsFloorOk193 : ∀ e ∈ cutsFloor193, Imp [] e.1 e.2 := (by simp [cutsFloor193])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt193 : Imp [] 193 7 :=
  imp_okE (e := (193,7)) (Q := cutsFloor193) (Or.inl rfl) (by decide +kernel) cutsFloorOk193

def cutsGrade193 : List (ℕ × ℕ) := []
lemma cutsGradeOk193 : ∀ e ∈ cutsGrade193, HasGrade 1 e := (by simp [cutsGrade193])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt193 : HasGrade 1 (193,7) :=
  checkedGrade (before := cutsGrade193) (e := (193,7)) floorAt193
    (fun e he => by simpa [gradedRow] using cutsGradeOk193 e he) (by decide +kernel)

def cutsFloor194 : List (ℕ × ℕ) := []
lemma cutsFloorOk194 : ∀ e ∈ cutsFloor194, Imp [] e.1 e.2 := (by simp [cutsFloor194])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt194 : Imp [] 194 8 :=
  imp_okE (e := (194,8)) (Q := cutsFloor194) (Or.inl rfl) (by decide +kernel) cutsFloorOk194

def cutsGrade194 : List (ℕ × ℕ) := []
lemma cutsGradeOk194 : ∀ e ∈ cutsGrade194, HasGrade 1 e := (by simp [cutsGrade194])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt194 : HasGrade 1 (194,8) :=
  checkedGrade (before := cutsGrade194) (e := (194,8)) floorAt194
    (fun e he => by simpa [gradedRow] using cutsGradeOk194 e he) (by decide +kernel)

def cutsFloor196 : List (ℕ × ℕ) := []
lemma cutsFloorOk196 : ∀ e ∈ cutsFloor196, Imp [] e.1 e.2 := (by simp [cutsFloor196])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt196 : Imp [] 196 8 :=
  imp_okE (e := (196,8)) (Q := cutsFloor196) (Or.inl rfl) (by decide +kernel) cutsFloorOk196

def cutsGrade196 : List (ℕ × ℕ) := []
lemma cutsGradeOk196 : ∀ e ∈ cutsGrade196, HasGrade 1 e := (by simp [cutsGrade196])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt196 : HasGrade 1 (196,8) :=
  checkedGrade (before := cutsGrade196) (e := (196,8)) floorAt196
    (fun e he => by simpa [gradedRow] using cutsGradeOk196 e he) (by decide +kernel)

def cutsFloor200 : List (ℕ × ℕ) := []
lemma cutsFloorOk200 : ∀ e ∈ cutsFloor200, Imp [] e.1 e.2 := (by simp [cutsFloor200])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt200 : Imp [] 200 6 :=
  imp_okE (e := (200,6)) (Q := cutsFloor200) (Or.inl rfl) (by decide +kernel) cutsFloorOk200

def cutsGrade200 : List (ℕ × ℕ) := []
lemma cutsGradeOk200 : ∀ e ∈ cutsGrade200, HasGrade 1 e := (by simp [cutsGrade200])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt200 : HasGrade 1 (200,6) :=
  checkedGrade (before := cutsGrade200) (e := (200,6)) floorAt200
    (fun e he => by simpa [gradedRow] using cutsGradeOk200 e he) (by decide +kernel)

def cutsFloor208 : List (ℕ × ℕ) := []
lemma cutsFloorOk208 : ∀ e ∈ cutsFloor208, Imp [] e.1 e.2 := (by simp [cutsFloor208])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt208 : Imp [] 208 6 :=
  imp_okE (e := (208,6)) (Q := cutsFloor208) (Or.inl rfl) (by decide +kernel) cutsFloorOk208

def cutsGrade208 : List (ℕ × ℕ) := []
lemma cutsGradeOk208 : ∀ e ∈ cutsGrade208, HasGrade 1 e := (by simp [cutsGrade208])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt208 : HasGrade 1 (208,6) :=
  checkedGrade (before := cutsGrade208) (e := (208,6)) floorAt208
    (fun e he => by simpa [gradedRow] using cutsGradeOk208 e he) (by decide +kernel)

def cutsFloor3 : List (ℕ × ℕ) := [(7, 10)]
lemma cutsFloorOk3 : ∀ e ∈ cutsFloor3, Imp [] e.1 e.2 := (consFloor floorAt7 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt3 : Imp [] 3 11 :=
  imp_okE (e := (3,11)) (Q := cutsFloor3) (Or.inl rfl) (by decide +kernel) cutsFloorOk3
lemma gradeAt3 : HasGrade 1 (3,10) := gradeWeak (t := 1) floorAt3

def cutsFloor5 : List (ℕ × ℕ) := [(7, 10)]
lemma cutsFloorOk5 : ∀ e ∈ cutsFloor5, Imp [] e.1 e.2 := (consFloor floorAt7 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt5 : Imp [] 5 11 :=
  imp_okE (e := (5,11)) (Q := cutsFloor5) (Or.inl rfl) (by decide +kernel) cutsFloorOk5
lemma gradeAt5 : HasGrade 1 (5,10) := gradeWeak (t := 1) floorAt5

def cutsFloor6 : List (ℕ × ℕ) := [(70, 10), (38, 10), (22, 10), (14, 10), (7, 10)]
lemma cutsFloorOk6 : ∀ e ∈ cutsFloor6, Imp [] e.1 e.2 := (consFloor floorAt70 (consFloor floorAt38 (consFloor floorAt22 (consFloor floorAt14 (consFloor floorAt7 (by simp))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt6 : Imp [] 6 12 :=
  imp_okE (e := (6,12)) (Q := cutsFloor6) (Or.inl rfl) (by decide +kernel) cutsFloorOk6
lemma gradeAt6 : HasGrade 1 (6,11) := gradeWeak (t := 1) floorAt6

def cutsFloor9 : List (ℕ × ℕ) := []
lemma cutsFloorOk9 : ∀ e ∈ cutsFloor9, Imp [] e.1 e.2 := (by simp [cutsFloor9])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt9 : Imp [] 9 10 :=
  imp_okE (e := (9,10)) (Q := cutsFloor9) (Or.inl rfl) (by decide +kernel) cutsFloorOk9

def cutsGrade9 : List (ℕ × ℕ) := [(137, 7), (73, 7), (41, 7), (25, 8), (13, 8), (11, 8)]
lemma cutsGradeOk9 : ∀ e ∈ cutsGrade9, HasGrade 1 e := (consGrade gradeAt137 (consGrade gradeAt73 (consGrade gradeAt41 (consGrade gradeAt25 (consGrade gradeAt13 (consGrade gradeAt11 (by simp)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt9 : HasGrade 1 (9,10) :=
  checkedGrade (before := cutsGrade9) (e := (9,10)) floorAt9
    (fun e he => by simpa [gradedRow] using cutsGradeOk9 e he) (by decide +kernel)

def cutsFloor10 : List (ℕ × ℕ) := [(14, 10)]
lemma cutsFloorOk10 : ∀ e ∈ cutsFloor10, Imp [] e.1 e.2 := (consFloor floorAt14 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt10 : Imp [] 10 11 :=
  imp_okE (e := (10,11)) (Q := cutsFloor10) (Or.inl rfl) (by decide +kernel) cutsFloorOk10
lemma gradeAt10 : HasGrade 1 (10,10) := gradeWeak (t := 1) floorAt10

def cutsFloor12 : List (ℕ × ℕ) := [(14, 10)]
lemma cutsFloorOk12 : ∀ e ∈ cutsFloor12, Imp [] e.1 e.2 := (consFloor floorAt14 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt12 : Imp [] 12 11 :=
  imp_okE (e := (12,11)) (Q := cutsFloor12) (Or.inl rfl) (by decide +kernel) cutsFloorOk12
lemma gradeAt12 : HasGrade 1 (12,10) := gradeWeak (t := 1) floorAt12

def cutsFloor17 : List (ℕ × ℕ) := []
lemma cutsFloorOk17 : ∀ e ∈ cutsFloor17, Imp [] e.1 e.2 := (by simp [cutsFloor17])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt17 : Imp [] 17 10 :=
  imp_okE (e := (17,10)) (Q := cutsFloor17) (Or.inl rfl) (by decide +kernel) cutsFloorOk17

def cutsGrade17 : List (ℕ × ℕ) := [(145, 7), (81, 7), (49, 7), (25, 8), (21, 8), (19, 8)]
lemma cutsGradeOk17 : ∀ e ∈ cutsGrade17, HasGrade 1 e := (consGrade gradeAt145 (consGrade gradeAt81 (consGrade gradeAt49 (consGrade gradeAt25 (consGrade gradeAt21 (consGrade gradeAt19 (by simp)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt17 : HasGrade 1 (17,10) :=
  checkedGrade (before := cutsGrade17) (e := (17,10)) floorAt17
    (fun e he => by simpa [gradedRow] using cutsGradeOk17 e he) (by decide +kernel)

def cutsFloor18 : List (ℕ × ℕ) := [(22, 10)]
lemma cutsFloorOk18 : ∀ e ∈ cutsFloor18, Imp [] e.1 e.2 := (consFloor floorAt22 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt18 : Imp [] 18 11 :=
  imp_okE (e := (18,11)) (Q := cutsFloor18) (Or.inl rfl) (by decide +kernel) cutsFloorOk18
lemma gradeAt18 : HasGrade 1 (18,10) := gradeWeak (t := 1) floorAt18

def cutsFloor20 : List (ℕ × ℕ) := [(22, 10)]
lemma cutsFloorOk20 : ∀ e ∈ cutsFloor20, Imp [] e.1 e.2 := (consFloor floorAt22 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt20 : Imp [] 20 11 :=
  imp_okE (e := (20,11)) (Q := cutsFloor20) (Or.inl rfl) (by decide +kernel) cutsFloorOk20
lemma gradeAt20 : HasGrade 1 (20,10) := gradeWeak (t := 1) floorAt20

def cutsFloor24 : List (ℕ × ℕ) := []
lemma cutsFloorOk24 : ∀ e ∈ cutsFloor24, Imp [] e.1 e.2 := (by simp [cutsFloor24])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt24 : Imp [] 24 9 :=
  imp_okE (e := (24,9)) (Q := cutsFloor24) (Or.inl rfl) (by decide +kernel) cutsFloorOk24

def cutsGrade24 : List (ℕ × ℕ) := []
lemma cutsGradeOk24 : ∀ e ∈ cutsGrade24, HasGrade 1 e := (by simp [cutsGrade24])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt24 : HasGrade 1 (24,9) :=
  checkedGrade (before := cutsGrade24) (e := (24,9)) floorAt24
    (fun e he => by simpa [gradedRow] using cutsGradeOk24 e he) (by decide +kernel)

def cutsFloor33 : List (ℕ × ℕ) := []
lemma cutsFloorOk33 : ∀ e ∈ cutsFloor33, Imp [] e.1 e.2 := (by simp [cutsFloor33])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt33 : Imp [] 33 10 :=
  imp_okE (e := (33,10)) (Q := cutsFloor33) (Or.inl rfl) (by decide +kernel) cutsFloorOk33

def cutsGrade33 : List (ℕ × ℕ) := [(161, 7), (97, 8), (49, 7), (41, 7), (37, 8), (35, 8)]
lemma cutsGradeOk33 : ∀ e ∈ cutsGrade33, HasGrade 1 e := (consGrade gradeAt161 (consGrade gradeAt97 (consGrade gradeAt49 (consGrade gradeAt41 (consGrade gradeAt37 (consGrade gradeAt35 (by simp)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt33 : HasGrade 1 (33,10) :=
  checkedGrade (before := cutsGrade33) (e := (33,10)) floorAt33
    (fun e he => by simpa [gradedRow] using cutsGradeOk33 e he) (by decide +kernel)

def cutsFloor34 : List (ℕ × ℕ) := [(38, 10)]
lemma cutsFloorOk34 : ∀ e ∈ cutsFloor34, Imp [] e.1 e.2 := (consFloor floorAt38 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt34 : Imp [] 34 11 :=
  imp_okE (e := (34,11)) (Q := cutsFloor34) (Or.inl rfl) (by decide +kernel) cutsFloorOk34
lemma gradeAt34 : HasGrade 1 (34,10) := gradeWeak (t := 1) floorAt34

def cutsFloor36 : List (ℕ × ℕ) := [(38, 10)]
lemma cutsFloorOk36 : ∀ e ∈ cutsFloor36, Imp [] e.1 e.2 := (consFloor floorAt38 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt36 : Imp [] 36 11 :=
  imp_okE (e := (36,11)) (Q := cutsFloor36) (Or.inl rfl) (by decide +kernel) cutsFloorOk36
lemma gradeAt36 : HasGrade 1 (36,10) := gradeWeak (t := 1) floorAt36

def cutsFloor40 : List (ℕ × ℕ) := []
lemma cutsFloorOk40 : ∀ e ∈ cutsFloor40, Imp [] e.1 e.2 := (by simp [cutsFloor40])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt40 : Imp [] 40 9 :=
  imp_okE (e := (40,9)) (Q := cutsFloor40) (Or.inl rfl) (by decide +kernel) cutsFloorOk40

def cutsGrade40 : List (ℕ × ℕ) := []
lemma cutsGradeOk40 : ∀ e ∈ cutsGrade40, HasGrade 1 e := (by simp [cutsGrade40])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt40 : HasGrade 1 (40,9) :=
  checkedGrade (before := cutsGrade40) (e := (40,9)) floorAt40
    (fun e he => by simpa [gradedRow] using cutsGradeOk40 e he) (by decide +kernel)

def cutsFloor48 : List (ℕ × ℕ) := []
lemma cutsFloorOk48 : ∀ e ∈ cutsFloor48, Imp [] e.1 e.2 := (by simp [cutsFloor48])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt48 : Imp [] 48 9 :=
  imp_okE (e := (48,9)) (Q := cutsFloor48) (Or.inl rfl) (by decide +kernel) cutsFloorOk48

def cutsGrade48 : List (ℕ × ℕ) := []
lemma cutsGradeOk48 : ∀ e ∈ cutsGrade48, HasGrade 1 e := (by simp [cutsGrade48])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt48 : HasGrade 1 (48,9) :=
  checkedGrade (before := cutsGrade48) (e := (48,9)) floorAt48
    (fun e he => by simpa [gradedRow] using cutsGradeOk48 e he) (by decide +kernel)

def cutsFloor65 : List (ℕ × ℕ) := []
lemma cutsFloorOk65 : ∀ e ∈ cutsFloor65, Imp [] e.1 e.2 := (by simp [cutsFloor65])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt65 : Imp [] 65 10 :=
  imp_okE (e := (65,10)) (Q := cutsFloor65) (Or.inl rfl) (by decide +kernel) cutsFloorOk65

def cutsGrade65 : List (ℕ × ℕ) := [(193, 7), (97, 8), (81, 7), (73, 7), (69, 8), (67, 8)]
lemma cutsGradeOk65 : ∀ e ∈ cutsGrade65, HasGrade 1 e := (consGrade gradeAt193 (consGrade gradeAt97 (consGrade gradeAt81 (consGrade gradeAt73 (consGrade gradeAt69 (consGrade gradeAt67 (by simp)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt65 : HasGrade 1 (65,10) :=
  checkedGrade (before := cutsGrade65) (e := (65,10)) floorAt65
    (fun e he => by simpa [gradedRow] using cutsGradeOk65 e he) (by decide +kernel)

def cutsFloor66 : List (ℕ × ℕ) := [(70, 10)]
lemma cutsFloorOk66 : ∀ e ∈ cutsFloor66, Imp [] e.1 e.2 := (consFloor floorAt70 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt66 : Imp [] 66 11 :=
  imp_okE (e := (66,11)) (Q := cutsFloor66) (Or.inl rfl) (by decide +kernel) cutsFloorOk66
lemma gradeAt66 : HasGrade 1 (66,10) := gradeWeak (t := 1) floorAt66

def cutsFloor68 : List (ℕ × ℕ) := [(70, 10)]
lemma cutsFloorOk68 : ∀ e ∈ cutsFloor68, Imp [] e.1 e.2 := (consFloor floorAt70 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt68 : Imp [] 68 11 :=
  imp_okE (e := (68,11)) (Q := cutsFloor68) (Or.inl rfl) (by decide +kernel) cutsFloorOk68
lemma gradeAt68 : HasGrade 1 (68,10) := gradeWeak (t := 1) floorAt68

def cutsFloor72 : List (ℕ × ℕ) := []
lemma cutsFloorOk72 : ∀ e ∈ cutsFloor72, Imp [] e.1 e.2 := (by simp [cutsFloor72])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt72 : Imp [] 72 9 :=
  imp_okE (e := (72,9)) (Q := cutsFloor72) (Or.inl rfl) (by decide +kernel) cutsFloorOk72

def cutsGrade72 : List (ℕ × ℕ) := []
lemma cutsGradeOk72 : ∀ e ∈ cutsGrade72, HasGrade 1 e := (by simp [cutsGrade72])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt72 : HasGrade 1 (72,9) :=
  checkedGrade (before := cutsGrade72) (e := (72,9)) floorAt72
    (fun e he => by simpa [gradedRow] using cutsGradeOk72 e he) (by decide +kernel)

def cutsFloor80 : List (ℕ × ℕ) := []
lemma cutsFloorOk80 : ∀ e ∈ cutsFloor80, Imp [] e.1 e.2 := (by simp [cutsFloor80])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt80 : Imp [] 80 9 :=
  imp_okE (e := (80,9)) (Q := cutsFloor80) (Or.inl rfl) (by decide +kernel) cutsFloorOk80

def cutsGrade80 : List (ℕ × ℕ) := []
lemma cutsGradeOk80 : ∀ e ∈ cutsGrade80, HasGrade 1 e := (by simp [cutsGrade80])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt80 : HasGrade 1 (80,9) :=
  checkedGrade (before := cutsGrade80) (e := (80,9)) floorAt80
    (fun e he => by simpa [gradedRow] using cutsGradeOk80 e he) (by decide +kernel)

def cutsFloor96 : List (ℕ × ℕ) := []
lemma cutsFloorOk96 : ∀ e ∈ cutsFloor96, Imp [] e.1 e.2 := (by simp [cutsFloor96])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt96 : Imp [] 96 9 :=
  imp_okE (e := (96,9)) (Q := cutsFloor96) (Or.inl rfl) (by decide +kernel) cutsFloorOk96

def cutsGrade96 : List (ℕ × ℕ) := []
lemma cutsGradeOk96 : ∀ e ∈ cutsGrade96, HasGrade 1 e := (by simp [cutsGrade96])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt96 : HasGrade 1 (96,9) :=
  checkedGrade (before := cutsGrade96) (e := (96,9)) floorAt96
    (fun e he => by simpa [gradedRow] using cutsGradeOk96 e he) (by decide +kernel)

def cutsFloor129 : List (ℕ × ℕ) := []
lemma cutsFloorOk129 : ∀ e ∈ cutsFloor129, Imp [] e.1 e.2 := (by simp [cutsFloor129])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt129 : Imp [] 129 10 :=
  imp_okE (e := (129,10)) (Q := cutsFloor129) (Or.inl rfl) (by decide +kernel) cutsFloorOk129

def cutsGrade129 : List (ℕ × ℕ) := [(193, 7), (161, 7), (145, 7), (137, 7), (133, 8), (131, 8)]
lemma cutsGradeOk129 : ∀ e ∈ cutsGrade129, HasGrade 1 e := (consGrade gradeAt193 (consGrade gradeAt161 (consGrade gradeAt145 (consGrade gradeAt137 (consGrade gradeAt133 (consGrade gradeAt131 (by simp)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt129 : HasGrade 1 (129,10) :=
  checkedGrade (before := cutsGrade129) (e := (129,10)) floorAt129
    (fun e he => by simpa [gradedRow] using cutsGradeOk129 e he) (by decide +kernel)

def cutsFloor130 : List (ℕ × ℕ) := [(134, 10)]
lemma cutsFloorOk130 : ∀ e ∈ cutsFloor130, Imp [] e.1 e.2 := (consFloor floorAt134 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt130 : Imp [] 130 11 :=
  imp_okE (e := (130,11)) (Q := cutsFloor130) (Or.inl rfl) (by decide +kernel) cutsFloorOk130
lemma gradeAt130 : HasGrade 1 (130,10) := gradeWeak (t := 1) floorAt130

def cutsFloor132 : List (ℕ × ℕ) := [(134, 10)]
lemma cutsFloorOk132 : ∀ e ∈ cutsFloor132, Imp [] e.1 e.2 := (consFloor floorAt134 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt132 : Imp [] 132 11 :=
  imp_okE (e := (132,11)) (Q := cutsFloor132) (Or.inl rfl) (by decide +kernel) cutsFloorOk132
lemma gradeAt132 : HasGrade 1 (132,10) := gradeWeak (t := 1) floorAt132

def cutsFloor136 : List (ℕ × ℕ) := []
lemma cutsFloorOk136 : ∀ e ∈ cutsFloor136, Imp [] e.1 e.2 := (by simp [cutsFloor136])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt136 : Imp [] 136 9 :=
  imp_okE (e := (136,9)) (Q := cutsFloor136) (Or.inl rfl) (by decide +kernel) cutsFloorOk136

def cutsGrade136 : List (ℕ × ℕ) := []
lemma cutsGradeOk136 : ∀ e ∈ cutsGrade136, HasGrade 1 e := (by simp [cutsGrade136])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt136 : HasGrade 1 (136,9) :=
  checkedGrade (before := cutsGrade136) (e := (136,9)) floorAt136
    (fun e he => by simpa [gradedRow] using cutsGradeOk136 e he) (by decide +kernel)

def cutsFloor144 : List (ℕ × ℕ) := []
lemma cutsFloorOk144 : ∀ e ∈ cutsFloor144, Imp [] e.1 e.2 := (by simp [cutsFloor144])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt144 : Imp [] 144 9 :=
  imp_okE (e := (144,9)) (Q := cutsFloor144) (Or.inl rfl) (by decide +kernel) cutsFloorOk144

def cutsGrade144 : List (ℕ × ℕ) := []
lemma cutsGradeOk144 : ∀ e ∈ cutsGrade144, HasGrade 1 e := (by simp [cutsGrade144])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt144 : HasGrade 1 (144,9) :=
  checkedGrade (before := cutsGrade144) (e := (144,9)) floorAt144
    (fun e he => by simpa [gradedRow] using cutsGradeOk144 e he) (by decide +kernel)

def cutsFloor160 : List (ℕ × ℕ) := []
lemma cutsFloorOk160 : ∀ e ∈ cutsFloor160, Imp [] e.1 e.2 := (by simp [cutsFloor160])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt160 : Imp [] 160 9 :=
  imp_okE (e := (160,9)) (Q := cutsFloor160) (Or.inl rfl) (by decide +kernel) cutsFloorOk160

def cutsGrade160 : List (ℕ × ℕ) := []
lemma cutsGradeOk160 : ∀ e ∈ cutsGrade160, HasGrade 1 e := (by simp [cutsGrade160])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt160 : HasGrade 1 (160,9) :=
  checkedGrade (before := cutsGrade160) (e := (160,9)) floorAt160
    (fun e he => by simpa [gradedRow] using cutsGradeOk160 e he) (by decide +kernel)

def cutsFloor192 : List (ℕ × ℕ) := []
lemma cutsFloorOk192 : ∀ e ∈ cutsFloor192, Imp [] e.1 e.2 := (by simp [cutsFloor192])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt192 : Imp [] 192 9 :=
  imp_okE (e := (192,9)) (Q := cutsFloor192) (Or.inl rfl) (by decide +kernel) cutsFloorOk192

def cutsGrade192 : List (ℕ × ℕ) := []
lemma cutsGradeOk192 : ∀ e ∈ cutsGrade192, HasGrade 1 e := (by simp [cutsGrade192])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt192 : HasGrade 1 (192,9) :=
  checkedGrade (before := cutsGrade192) (e := (192,9)) floorAt192
    (fun e he => by simpa [gradedRow] using cutsGradeOk192 e he) (by decide +kernel)

def cutsFloor1 : List (ℕ × ℕ) := [(3, 11)]
lemma cutsFloorOk1 : ∀ e ∈ cutsFloor1, Imp [] e.1 e.2 := (consFloor floorAt3 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt1 : Imp [] 1 12 :=
  imp_okE (e := (1,12)) (Q := cutsFloor1) (Or.inl rfl) (by decide +kernel) cutsFloorOk1

def cutsGrade1 : List (ℕ × ℕ) := [(65, 10), (33, 10), (17, 10), (9, 10), (5, 10), (3, 10)]
lemma cutsGradeOk1 : ∀ e ∈ cutsGrade1, HasGrade 1 e := (consGrade gradeAt65 (consGrade gradeAt33 (consGrade gradeAt17 (consGrade gradeAt9 (consGrade gradeAt5 (consGrade gradeAt3 (by simp)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeAt1 : HasGrade 1 (1,12) :=
  checkedGrade (before := cutsGrade1) (e := (1,12)) floorAt1
    (fun e he => by simpa [gradedRow] using cutsGradeOk1 e he) (by decide +kernel)

def cutsFloor2 : List (ℕ × ℕ) := [(6, 12)]
lemma cutsFloorOk2 : ∀ e ∈ cutsFloor2, Imp [] e.1 e.2 := (consFloor floorAt6 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt2 : Imp [] 2 13 :=
  imp_okE (e := (2,13)) (Q := cutsFloor2) (Or.inl rfl) (by decide +kernel) cutsFloorOk2
lemma gradeAt2 : HasGrade 1 (2,12) := gradeWeak (t := 1) floorAt2

def cutsFloor4 : List (ℕ × ℕ) := [(6, 12)]
lemma cutsFloorOk4 : ∀ e ∈ cutsFloor4, Imp [] e.1 e.2 := (consFloor floorAt6 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt4 : Imp [] 4 13 :=
  imp_okE (e := (4,13)) (Q := cutsFloor4) (Or.inl rfl) (by decide +kernel) cutsFloorOk4
lemma gradeAt4 : HasGrade 1 (4,12) := gradeWeak (t := 1) floorAt4

def cutsFloor8 : List (ℕ × ℕ) := [(10, 11)]
lemma cutsFloorOk8 : ∀ e ∈ cutsFloor8, Imp [] e.1 e.2 := (consFloor floorAt10 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt8 : Imp [] 8 12 :=
  imp_okE (e := (8,12)) (Q := cutsFloor8) (Or.inl rfl) (by decide +kernel) cutsFloorOk8
lemma gradeAt8 : HasGrade 1 (8,11) := gradeWeak (t := 1) floorAt8

def cutsFloor16 : List (ℕ × ℕ) := [(18, 11)]
lemma cutsFloorOk16 : ∀ e ∈ cutsFloor16, Imp [] e.1 e.2 := (consFloor floorAt18 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt16 : Imp [] 16 12 :=
  imp_okE (e := (16,12)) (Q := cutsFloor16) (Or.inl rfl) (by decide +kernel) cutsFloorOk16
lemma gradeAt16 : HasGrade 1 (16,11) := gradeWeak (t := 1) floorAt16

def cutsFloor32 : List (ℕ × ℕ) := [(34, 11)]
lemma cutsFloorOk32 : ∀ e ∈ cutsFloor32, Imp [] e.1 e.2 := (consFloor floorAt34 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt32 : Imp [] 32 12 :=
  imp_okE (e := (32,12)) (Q := cutsFloor32) (Or.inl rfl) (by decide +kernel) cutsFloorOk32
lemma gradeAt32 : HasGrade 1 (32,11) := gradeWeak (t := 1) floorAt32

def cutsFloor64 : List (ℕ × ℕ) := [(66, 11)]
lemma cutsFloorOk64 : ∀ e ∈ cutsFloor64, Imp [] e.1 e.2 := (consFloor floorAt66 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt64 : Imp [] 64 12 :=
  imp_okE (e := (64,12)) (Q := cutsFloor64) (Or.inl rfl) (by decide +kernel) cutsFloorOk64
lemma gradeAt64 : HasGrade 1 (64,11) := gradeWeak (t := 1) floorAt64

def cutsFloor128 : List (ℕ × ℕ) := [(130, 11)]
lemma cutsFloorOk128 : ∀ e ∈ cutsFloor128, Imp [] e.1 e.2 := (consFloor floorAt130 (by simp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorAt128 : Imp [] 128 12 :=
  imp_okE (e := (128,12)) (Q := cutsFloor128) (Or.inl rfl) (by decide +kernel) cutsFloorOk128
lemma gradeAt128 : HasGrade 1 (128,11) := gradeWeak (t := 1) floorAt128

def cutsFloor0 : List (ℕ × ℕ) := [(2, 13)]
lemma cutsFloorOk0 : ∀ e ∈ cutsFloor0, Imp [] e.1 e.2 := (consFloor floorAt2 (by simp))

def cutsGrade0 : List (ℕ × ℕ) := [(128, 11), (64, 11), (32, 11), (16, 11), (8, 11), (4, 12), (2, 12), (1, 12), (192, 9), (160, 9), (144, 9), (136, 9), (132, 10), (130, 10), (129, 10), (96, 9), (80, 9), (72, 9), (68, 10), (66, 10), (65, 10), (48, 9), (40, 9), (36, 10), (34, 10), (33, 10), (24, 9), (20, 10), (18, 10), (17, 10), (12, 10), (10, 10), (9, 10), (6, 11), (5, 10), (3, 10), (208, 6), (200, 6), (196, 8), (194, 8), (193, 7), (176, 6), (168, 6), (164, 8), (162, 8), (161, 7), (148, 8), (146, 8), (145, 7), (140, 8), (138, 8), (137, 7), (134, 9), (133, 8), (131, 8), (112, 6), (104, 6), (100, 8), (98, 8), (97, 8), (88, 6), (84, 8), (82, 8), (81, 7), (76, 8), (74, 8), (73, 7), (70, 9), (69, 8), (67, 8), (56, 6), (52, 8), (50, 8), (49, 7), (44, 8), (42, 8), (41, 7), (38, 9), (37, 8), (35, 8), (28, 8), (26, 8), (25, 8), (22, 9), (21, 8), (19, 8), (14, 9), (13, 8), (11, 8), (7, 9), (228, 5), (212, 5), (210, 5), (209, 4), (204, 5), (202, 5), (201, 4), (198, 7), (197, 5), (195, 5), (180, 5), (178, 5), (177, 4), (172, 5), (170, 5), (169, 4), (166, 7), (165, 5), (163, 5), (154, 5), (150, 7), (149, 5), (147, 5), (142, 7), (141, 5), (139, 5), (135, 7), (120, 3), (116, 5), (114, 5), (113, 5), (108, 5), (106, 5), (105, 5), (102, 7), (101, 7), (99, 5), (92, 5), (90, 5), (89, 5), (86, 7), (85, 5), (83, 5), (78, 7), (77, 5), (75, 5), (71, 7), (60, 5), (58, 5), (57, 5), (54, 7), (53, 5), (51, 5), (46, 7), (45, 5), (43, 5), (39, 7), (30, 7), (29, 5), (27, 7), (23, 7), (15, 7), (244, 2), (236, 2), (230, 4), (229, 4), (218, 2), (214, 4), (213, 2), (211, 2), (206, 4), (205, 2), (203, 2), (199, 4), (186, 2), (182, 4), (181, 2), (179, 2), (174, 4), (173, 2), (171, 2), (167, 4), (158, 4), (155, 4), (151, 4), (143, 4), (124, 2), (122, 2), (121, 2), (118, 4), (117, 4), (115, 2), (110, 4), (109, 4), (107, 2), (103, 4), (94, 4), (93, 2), (91, 4), (87, 4), (79, 4), (62, 4), (61, 2), (59, 4), (55, 4), (47, 4), (31, 4), (246, 1), (245, 1), (238, 1), (237, 1), (231, 1), (222, 1), (219, 1), (215, 1), (207, 1), (190, 1), (187, 1), (183, 1), (175, 1), (159, 1), (126, 1), (125, 1), (123, 1), (119, 1), (111, 1), (95, 1), (63, 1)]
lemma cutsGradeOk0 : ∀ e ∈ cutsGrade0, HasGrade 1 e := (consGrade gradeAt128 (consGrade gradeAt64 (consGrade gradeAt32 (consGrade gradeAt16 (consGrade gradeAt8 (consGrade gradeAt4 (consGrade gradeAt2 (consGrade gradeAt1 (consGrade gradeAt192 (consGrade gradeAt160 (consGrade gradeAt144 (consGrade gradeAt136 (consGrade gradeAt132 (consGrade gradeAt130 (consGrade gradeAt129 (consGrade gradeAt96 (consGrade gradeAt80 (consGrade gradeAt72 (consGrade gradeAt68 (consGrade gradeAt66 (consGrade gradeAt65 (consGrade gradeAt48 (consGrade gradeAt40 (consGrade gradeAt36 (consGrade gradeAt34 (consGrade gradeAt33 (consGrade gradeAt24 (consGrade gradeAt20 (consGrade gradeAt18 (consGrade gradeAt17 (consGrade gradeAt12 (consGrade gradeAt10 (consGrade gradeAt9 (consGrade gradeAt6 (consGrade gradeAt5 (consGrade gradeAt3 (consGrade gradeAt208 (consGrade gradeAt200 (consGrade gradeAt196 (consGrade gradeAt194 (consGrade gradeAt193 (consGrade gradeAt176 (consGrade gradeAt168 (consGrade gradeAt164 (consGrade gradeAt162 (consGrade gradeAt161 (consGrade gradeAt148 (consGrade gradeAt146 (consGrade gradeAt145 (consGrade gradeAt140 (consGrade gradeAt138 (consGrade gradeAt137 (consGrade gradeAt134 (consGrade gradeAt133 (consGrade gradeAt131 (consGrade gradeAt112 (consGrade gradeAt104 (consGrade gradeAt100 (consGrade gradeAt98 (consGrade gradeAt97 (consGrade gradeAt88 (consGrade gradeAt84 (consGrade gradeAt82 (consGrade gradeAt81 (consGrade gradeAt76 (consGrade gradeAt74 (consGrade gradeAt73 (consGrade gradeAt70 (consGrade gradeAt69 (consGrade gradeAt67 (consGrade gradeAt56 (consGrade gradeAt52 (consGrade gradeAt50 (consGrade gradeAt49 (consGrade gradeAt44 (consGrade gradeAt42 (consGrade gradeAt41 (consGrade gradeAt38 (consGrade gradeAt37 (consGrade gradeAt35 (consGrade gradeAt28 (consGrade gradeAt26 (consGrade gradeAt25 (consGrade gradeAt22 (consGrade gradeAt21 (consGrade gradeAt19 (consGrade gradeAt14 (consGrade gradeAt13 (consGrade gradeAt11 (consGrade gradeAt7 (consGrade gradeAt228 (consGrade gradeAt212 (consGrade gradeAt210 (consGrade gradeAt209 (consGrade gradeAt204 (consGrade gradeAt202 (consGrade gradeAt201 (consGrade gradeAt198 (consGrade gradeAt197 (consGrade gradeAt195 (consGrade gradeAt180 (consGrade gradeAt178 (consGrade gradeAt177 (consGrade gradeAt172 (consGrade gradeAt170 (consGrade gradeAt169 (consGrade gradeAt166 (consGrade gradeAt165 (consGrade gradeAt163 (consGrade gradeAt154 (consGrade gradeAt150 (consGrade gradeAt149 (consGrade gradeAt147 (consGrade gradeAt142 (consGrade gradeAt141 (consGrade gradeAt139 (consGrade gradeAt135 (consGrade gradeAt120 (consGrade gradeAt116 (consGrade gradeAt114 (consGrade gradeAt113 (consGrade gradeAt108 (consGrade gradeAt106 (consGrade gradeAt105 (consGrade gradeAt102 (consGrade gradeAt101 (consGrade gradeAt99 (consGrade gradeAt92 (consGrade gradeAt90 (consGrade gradeAt89 (consGrade gradeAt86 (consGrade gradeAt85 (consGrade gradeAt83 (consGrade gradeAt78 (consGrade gradeAt77 (consGrade gradeAt75 (consGrade gradeAt71 (consGrade gradeAt60 (consGrade gradeAt58 (consGrade gradeAt57 (consGrade gradeAt54 (consGrade gradeAt53 (consGrade gradeAt51 (consGrade gradeAt46 (consGrade gradeAt45 (consGrade gradeAt43 (consGrade gradeAt39 (consGrade gradeAt30 (consGrade gradeAt29 (consGrade gradeAt27 (consGrade gradeAt23 (consGrade gradeAt15 (consGrade gradeAt244 (consGrade gradeAt236 (consGrade gradeAt230 (consGrade gradeAt229 (consGrade gradeAt218 (consGrade gradeAt214 (consGrade gradeAt213 (consGrade gradeAt211 (consGrade gradeAt206 (consGrade gradeAt205 (consGrade gradeAt203 (consGrade gradeAt199 (consGrade gradeAt186 (consGrade gradeAt182 (consGrade gradeAt181 (consGrade gradeAt179 (consGrade gradeAt174 (consGrade gradeAt173 (consGrade gradeAt171 (consGrade gradeAt167 (consGrade gradeAt158 (consGrade gradeAt155 (consGrade gradeAt151 (consGrade gradeAt143 (consGrade gradeAt124 (consGrade gradeAt122 (consGrade gradeAt121 (consGrade gradeAt118 (consGrade gradeAt117 (consGrade gradeAt115 (consGrade gradeAt110 (consGrade gradeAt109 (consGrade gradeAt107 (consGrade gradeAt103 (consGrade gradeAt94 (consGrade gradeAt93 (consGrade gradeAt91 (consGrade gradeAt87 (consGrade gradeAt79 (consGrade gradeAt62 (consGrade gradeAt61 (consGrade gradeAt59 (consGrade gradeAt55 (consGrade gradeAt47 (consGrade gradeAt31 (consGrade gradeAt246 (consGrade gradeAt245 (consGrade gradeAt238 (consGrade gradeAt237 (consGrade gradeAt231 (consGrade gradeAt222 (consGrade gradeAt219 (consGrade gradeAt215 (consGrade gradeAt207 (consGrade gradeAt190 (consGrade gradeAt187 (consGrade gradeAt183 (consGrade gradeAt175 (consGrade gradeAt159 (consGrade gradeAt126 (consGrade gradeAt125 (consGrade gradeAt123 (consGrade gradeAt119 (consGrade gradeAt111 (consGrade gradeAt95 (consGrade gradeAt63 (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma workBaseFloor : Imp [] 0 14 :=
  imp_okE (e := (0,14)) (Q := cutsFloor0) (Or.inl rfl) (by decide +kernel) cutsFloorOk0


namespace DenseRootParts
noncomputable section Search

def denseRootCuts : List (ℕ × ℕ) := cutsGrade0

def topWith (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (fallback l m g K k t z v y) (Nat.beq ph 1)) true
      (node (next l m g (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)

def startWith (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topWith next fallback l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

def checkWith (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startWith next fallback l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
lemma denseUseWith : BinarySearch.chk [] denseRootCuts 0 14 1 FF 1 =
      checkWith (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v)
        (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y)
        [] denseRootCuts 0 14 1 FF 1 := rfl

def rootWire0 : W := { s := 0x7ffffc0000000000000000000000000000000000000000000000000000000200400801000200402002000800200010008002000800040020010000100400004010000000000000000000000000000000000000000000000000000000000000000007f0001fe0000103fc0000207f8000040ff0000081fe0000208220883f8000bfd7faff5feabfd7fbfc00000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000, a := 0x42108421084210842000000000000000000000000000842108421084210842108421084210000000000000000000000000000000000000000000010842108421084210842108421084210840000000000000000000000000000000000000000000042108421084210842108421000000000000000000000000000421084210000000001, b := 0x0, c := 0x42108421084210842000000000000000000000000000842108421084210842108421084210000000000000000000000000000000000000000000010842108421084210842108421084210840000000000000000000000000000000000000000000042108421084210842108421000000000000000000000000000421084210000000001, r := 0x3 }

def rootWire1 : W := { s := 0x1ffffffdf8000000000000000000000000000000000000000000000098020040080010020101180260098020c0460010004000200100080000802000020080000000000000000000000000000000000000000000000000000000000000000040f80181ff801fa03f00010407e0002080fc0004101f80010411004207c00bfc00000000000000001bfeaffabfeb5ff6ff800000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, a := 0x1084210800000021084210842000000004210842108421084210000000000000000842108421084210000000000000000000108421084210842108421084200000000000000000000008421084210840000000000000000000000000210842108421084210800000000000000000108421000000000000000000010842108000000010000000020, b := 0x0, c := 0x1084210800000021084210842000000004210842108421084210000000000000000842108421084210000000000000000000108421084210842108421084200000000000000000000008421084210840000000000000000000000000210842108421084210800000000000000000108421000000000000000000010842108000000010000000020, r := 0x3 }

def rootWire2 : W := { s := 0x1ffffffc03ffffff80000000000000000001ffffffbe003ee0000000949310620c4a191331919442510944b0a465209842612c3119880c2484c631121318c400000000000000000000000000000000000000000000000000000000000000000200290555028010a0aa500010002a0402000540814211b3e003ee001001480100000000a0017f8018002000800b00060008002002c001800000585ff001617fc00cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, a := 0x21084200842108421084200802108420084210042100420080200842108401080210840108021004000842008420084010040108021004010040100400080010802100421004010002008020080010002100420080200802008001000200802000400004000040100400080010000008000080200800100001000000800000020000000040000000, b := 0x0, c := 0x21084200842108421084200802108420084210042100420080200842108401080210840108021004000842008420084010040108021004010040100400080010802100421004010002008020080010002100420080200802008001000200802000400004000040100400080010000008000080200800100001000000800000020000000040000000, r := 0x3 }

def rootWire3 : W := { s := 0x3ffffffbf00000000000000000000000000000000000000041180200400080100808600100040002001008c0230081810c00400004010000100400000000000000000000000000000000000000000000000000000000000000000208780418078081830ff03f2041f00104083e00208107c0082088021043c00017f800000000000001bfe000000000000002bfeaffad7fdbfe000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, a := 0x20084210802108400000210842008421080000002108421084210000008421084210000000000084210000000421084210842000000000000042108421084200000000001084210842100000000000040000000000000842108421084000000000000084210800000000000210842000000000000000000021084200000008000000200000000400, b := 0x0, c := 0x20084210802108400000210842008421080000002108421084210000008421084210000000000084210000000421084210842000000000000042108421084200000000001084210842100000000000040000000000000842108421084000000000000084210800000000000210842000000000000000000021084200000008000000200000000400, r := 0x3 }

def rootWire4 : W := { s := 0x7ffffff7e000000000000000000000000000000200421802000400804001080c00200010008203000800040020830120300c000080200000000000000000000000000000000000000000000000000000000000000000104470206047040408c0e0818318fc7e20421e01040843c04100441082238000002ff000000000000000aff800000000002bfe00000000000dff5b5ff7fc0000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, a := 0x21004210840108401084000042100421080210840000021084210042100000084210000008421000010042108000004210842000001084210800000001084200000108420000000042100000000210800000021084210000000021084000000008421000000800000001084000002000001000000002108400000200000100000004000000008000, b := 0x0, c := 0x21004210840108401084000042100421080210840000021084210042100000084210000008421000010042108000004210842000001084210800000001084200000108420000000042100000000210800000021084210000000021084000000008421000000800000001084000002000001000000002108400000200000100000004000000008000, r := 0x3 }

def rootWire5 : W := { s := 0x7ffffff00ffffffe01ffffffbefb800000000003807216434a8780e07001c80b2034941e00e202c80d25078038c2a5b02c0b16c0d03400000000000000000000000000000000000000000000000000000000000000000411000806100101020c00212252b0001429518001831923efb800002088000000200400abfc000000008002000b5ff00020008002d7fc000c005b0000016c00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, a := 0x21084010842100421004210842108401084200842008401080010840108021004200802100420084210840108401080210002100420084000802100020004010042008400084000800100420004000842008401080010042000400080010800100020000200002100020004000800000400004200040008000080000040000001000000002000000, b := 0x0, c := 0x21084010842100421004210842108401084200842008401080010840108021004200802100420084210840108401080210002100420084000802100020004010042008400084000800100420004000842008401080010042000400080010800100020000200002100020004000800000400004200040008000080000040000001000000002000000, r := 0x3 }

def rootWire6 : W := { s := 0xffffffefc00000000000000000000010020044180020040200080022018000800400088060002001040c000080204806018000000000000000000000000000000000000000000000000000000000000000008224c101824c202043098404084c308183199efc20422382080220841126000000005fe0000000000000002bfe00000000000aff80000000dff000000016d7fdffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, a := 0x21080210842008420084010800108021084010840108400004210802100421000010042100001000200802108021080000842008420000210800008420000200842000020000210800000001084000000108400004210000108400004000042100001000010000008420000000040000020000010840000400004000002000000080000000100000, b := 0x0, c := 0x21080210842008420084010800108021084010840108400004210802100421000010042100001000200802108021080000842008420000210800008420000200842000020000210800000001084000000108400004210000108400004000042100001000010000008420000000040000020000010840000400004000002000000080000000100000, r := 0x3 }

def rootWire7 : W := { s := 0x1ffffff80f83e0f800000008010020048811020180040010004840420300040012101080c002414040190501006000000000000000000000000000000000000000000000000000000000000000001089402018940804103281008211502010422a0412295680f83e0f80844a000000000008801003fc000000000084006ff800000021001bfe000434007fd0d001ffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, a := 0x21084210042108021080210040108421004210802108021004000842008420084000842008400080000842100421004200800108401080200042008001000010840108001080200040008401000200002108021004000840100020000210040008000080000042008001000200000100000084010002000020000010000000400000000800000000, b := 0x0, c := 0x21084210042108021080210040108421004210802108021004000842008420084000842008400080000842100421004200800108401080200042008001000010840108001080200040008401000200002108021004000840100020000210040008000080000042008001000200000100000084010002000020000010000000400000000800000000, r := 0x3 }

def rootWire8 : W := { s := 0x7ffffff00ffffffefdffffffbefb80000000000380721643ca8780e07001c80b203c941e00e202c80f25078038c2e5b02c0b16c0f03c00000000000000000000000000000000000000000000000000000000000000000c334c181e34c303063c986162d6f3081c39d9efc3873b3befb82208619a6000002005feabfc000000008002bfeb5ff0002000affad7fc000dff5b0000016d7fdfffff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0, a := 0x21080010842000420004010800108001084000840008400000010800100021000000002100000000200800108001080000002000420000000800000020000000042000000000000800000000004000000008400000010000000400000000000100000000000000000020000000000000000000000040000000000000000000000000000000000000, b := 0x0, c := 0x21080010842000420004010800108001084000840008400000010800100021000000002100000000200800108001080000002000420000000800000020000000042000000000000800000000004000000008400000010000000400000000000100000000000000000020000000000000000000000040000000000000000000000000000000000000, r := 0x0 }

def rootWire9 : W := { s := 0x7ffffff7effffffefc000000000000000000000300621c43800600c06001880e2038001800c203880e00060030c3c120380e0480e038000000000000000000000000000000000000000000000000000000000000000018667c307867c6060cf0f8c1c39cff7e38739fefc60c63f861806618c333e000002ff5fe000000000000affabfe00000002bfeaff80000000dff5b5ff7fd6d7fdffffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00, a := 0x21000210840008400084000000100021080010840000000004210002100000000010000000001000000002108000000000842000000000210800000000000200000000020000000000000000000000000000000004210000000000004000000000001000000000000000000000000000000000000000000400000000000000000000000000000000, b := 0x0, c := 0x21000210840008400084000000100021080010840000000004210002100000000010000000001000000002108000000000842000000000210800000000000200000000020000000000000000000000000000000004210000000000004000000000001000000000000000000000000000000000000000000400000000000000000000000000000000, r := 0x0 }

def rootWire10 : W := { s := 0x7ffffff7effffffe01ffffffbefb80000000000380721e434a8780e07001c80f2034941e00e203c80d25078038c3a5b03c0f16c0d034000000000000000000000000000000000000000000000000000000000000000014557028665705050acce0a1a35afc7e346b5f81058b5be3efb84410a2ab8000002ff400abfc00000000affa000b5ff0002bfe8002d7fc000dff5b5ff7fd6c00000fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0, a := 0x21004010840100401004000042100401080200840000001080010040100000004200000000420000010040108000000210002000000084000800000000004000000008400000000000100000000000800000001080010000000000080000000000020000000000000000004000000000000000000000008000000000000000000000000000000000, b := 0x0, c := 0x21004010840100401004000042100401080200840000001080010040100000004200000000420000010040108000000210002000000084000800000000004000000008400000000000100000000000800000001080010000000000080000000000020000000000000000004000000000000000000000008000000000000000000000000000000000, r := 0x0 }

def rootWire11 : W := { s := 0x3ffffffbf000000000ffffffefc000000000000000000000511a02445800a0140a08680122058002801408c8a36081a10d044c000481204816058000000000000000000000000000000000000000000000000000000000000000028a7cc51987cca1a34ff9bf2449fc31858b3f9efca147e38a288a229453e60017f8005fe000000001bfe0002bfe00000002bfeaffad7fdbfedff000000016d7fdffffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00, a := 0x20080210802008400000010800008021080000000108400004210000000421000010000000000000200000000021080000842000000000000000008420000200000000000000210800000000000000000000000000000000108400004000000000000000010000000000000000040000000000000000000000004000000000000000000000000000, b := 0x0, c := 0x20080210802008400000010800008021080000000108400004210000000421000010000000000000200000000021080000842000000000000000008420000200000000000000210800000000000000000000000000000000108400004000000000000000010000000000000000040000000000000000000000004000000000000000000000000000, r := 0x0 }

def rootWire12 : W := { s := 0x3ffffffbf7ffffff7e000000000000000000000000000000611c23806000c0180c087081c0060003001828f0238081c10e0870120701c00018060000000000000000000000000000000000000000000000000000000000000000030c7f061e07f0c1c38ffe3f3871ffc7e60c3fe030c187fc0c308c431863f80017faff000000000001bfeaff800000000002bfeaffad7fdbfedff5b5ff7fc0000000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000, a := 0x20004210800108400000000042000421080000000000021084210000000000084210000000000000010000000000004210842000000000000000000001084200000000000000000042100000000000000000000000000000000021084000000000000000000800000000000000002000000000000000000000000200000000000000000000000000, b := 0x0, c := 0x20004210800108400000000042000421080000000000021084210000000000084210000000000000010000000000004210842000000000000000000001084200000000000000000042100000000000000000000000000000000021084000000000000000000800000000000000002000000000000000000000000200000000000000000000000000, r := 0x0 }

def rootWire13 : W := { s := 0x1ffffffc03ffffffbf000000000000000001ffffffbe003ee0000000949390620c4a191331919642510944b0a465209c42712c3919c80c2484c631121318c400000000000000000000000000000000000000000000000000000000000000002287a945d57a8818b0ff53f2141f2a144283e54289527db3e20bee21143d48017f800000a0017f801bfe2000800b0006002bfeaffad7fdbfe000585ff001617fc00ffffffffccccccccffffffffccccccccffffffffccccccccffffffffcccccccc, a := 0x20084200802108400000200802008420080000002100420080200000008401080210000000000004000000000420084010040000000000000040100400080000000000001004010002000000000000000000000000000802008001000000000000000004000000000000000010000000000000000000000001000000000000000000000000000000, b := 0x0, c := 0x20084200802108400000200802008420080000002100420080200000008401080210000000000004000000000420084010040000000000000040100400080000000000001004010002000000000000000000000000000802008001000000000000000004000000000000000010000000000000000000000001000000000000000000000000000000, r := 0x0 }

def rootWire14 : W := { s := 0x1ffffffdf800000000000000000ffffffefc0000000000000000000099022044498012024121188262299820c846401088460022011048c000882204826098000000000000000000000000000000000000000000000000000000000000000048fa4d91ffa4dfa23f30994447e4c32898fd99efd21fa2392491224a47d26bfc000005fe000000001bfeaffabfeb5ff6ff8000aff80000000dff000000016d7fdffffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00, a := 0x1080210800000020084010800000000004010840108400004210000000000000000042100001000200000000000000000000008420000210800008420000200000000000000000000000001084000000000000000000000000000000000042100001000010000000000000000000000020000000000000000000000002000000000000000000000, b := 0x0, c := 0x1080210800000020084010800000000004010840108400004210000000000000000042100001000200000000000000000000008420000210800008420000200000000000000000000000001084000000000000000000000000000000000042100001000010000000000000000000000020000000000000000000000002000000000000000000000, r := 0x0 }

def rootWire15 : W := { s := 0x1ffffffdf8000000007ffffff7e000000000000000000000000000009a0242580a0014028141190a6c09a020d04682130048002401208b0120b02c000280a0000000000000000000000000000000000000000000000000000000000000000050fc71a1ffc71fa43fc0e18587f8fc7ea0fe1e05141fc3c14511445287e38bfc002ff000000000001bfeaffabfeb5ff6ffabfe00000000000dff5b5ff7fc0000000ffffffffffffffffffff0000ffff0000ffffffffffffffffffff0000ffff0000, a := 0x1004210800000001084000042000000000210840000021084210000000000000000000008421000010000000000000000000000001084210800000001084200000000000000000000000000000210800000000000000000000000000000000008421000000800000000000000000000001000000000000000000000000100000000000000000000, b := 0x0, c := 0x1004210800000001084000042000000000210840000021084210000000000000000000008421000010000000000000000000000001084210800000001084200000000000000000000000000000210800000000000000000000000000000000008421000000800000000000000000000001000000000000000000000000100000000000000000000, r := 0x0 }

def rootWire16 : W := { s := 0x1ffffffdfbffffffbf000000000000000000000000000000000000009c1380600c00180301819e027009c020e047009c0270083811c00c0000c030000300c0000000000000000000000000000000000000000000000000000000000000000060ff81c1fff81fb83fff03f607ff0030c0ffe006181ffc018619806307fc0bfd7f800000000000001bfeaffabfeb5ff6ffabfeaffad7fdbfe000000000000000000ffffffffffffffffffffffff00000000ffffffffffffffffffffffff00000000, a := 0x84210800000000000210842000000000000002108421084210000000000000000000000000084210000000000000000000000000000000042108421084200000000000000000000000000000000040000000000000000000000000000000000000084210800000000000000000000000000000000000000000000000008000000000000000000, b := 0x0, c := 0x84210800000000000210842000000000000002108421084210000000000000000000000000084210000000000000000000000000000000042108421084200000000000000000000000000000000040000000000000000000000000000000000000084210800000000000000000000000000000000000000000000000008000000000000000000, r := 0x0 }

def rootWire17 : W := { s := 0x1ffffffdfbffffff80000000000000000001ffffffbe003ee00000009c9310620c4a191331919c427109c4b0e467209842612c3119880c2484c631121318c4000000000000000000000000000000000000000000000000000000000000000042f82985ff829fb0bfaa510417e02a2482fc0544915f91b3e413ee4217c14bfd00000000a0017f801bfeaffabfeb5ff6ff88002002c001800000585ff001617fc00ffffffffffffffffccccccccccccccccffffffffffffffffcccccccccccccccc, a := 0x1084200800000021084200802000000004210042100420080200000000000000000840108021004000000000000000000000108021004010040100400080000000000000000000000008020080010000000000000000000000000000200802000400004000000000000000000000008000000000000000000000000800000000000000000000000, b := 0x0, c := 0x1084200800000021084200802000000004210042100420080200000000000000000840108021004000000000000000000000108021004010040100400080000000000000000000000008020080010000000000000000000000000000200802000400004000000000000000000000008000000000000000000000000800000000000000000000000, r := 0x0 }

def rootWire18 : W := { s := 0x7ffffc00000000000000000000000000ffffffefc00000000000000000000210420845180220442202080822218010808402088860042021050c00108420484611800000000000000000000000000000000000000000000000000000000000000007f224dfe1824d23fc4309a47f884c348ff3199efdfe4223a28a22a8bf9126bfd7faff5feabfd7fbfc0000002bfe00000000000aff80000000dff000000016d7fdffffffffffffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00, a := 0x42008420084010800000000000000000000000000000802100421000010042100001000200000000000000000000000000000000000000000000000842000020000210800000001084000000000000000000000000000000000000000000000000000008420000000040000020000000000000000000000000000000080000000000000, b := 0x0, c := 0x42008420084010800000000000000000000000000000802100421000010042100001000200000000000000000000000000000000000000000000000842000020000210800000001084000000000000000000000000000000000000000000000000000008420000000040000020000000000000000000000000000000080000000000000, r := 0x0 }

def rootWire19 : W := { s := 0x7ffffc000000000000000007ffffff7e000000000000000000000000000002204429812002404824021088c02200110088223008800440220930121304c0004812000000000000000000000000000000000000000000000000000000000000000007f4471fe6047143fc8c0e287fb18fc7eff421e091fe843c249224c93fa238bfd7faff5feabfd7fbfc000aff800000000002bfe00000000000dff5b5ff7fc0000000ffffffffffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000, a := 0x40108401084000042000000000000000000000000000042100000084210000008421000010000000000000000000000000000000000000000000000000108420000000042100000000210800000000000000000000000000000000000000000000000000001084000002000001000000000000000000000000000000004000000000000, b := 0x0, c := 0x40108401084000042000000000000000000000000000042100000084210000008421000010000000000000000000000000000000000000000000000000108420000000042100000000210800000000000000000000000000000000000000000000000000001084000002000001000000000000000000000000000000004000000000000, r := 0x0 }

def rootWire20 : W := { s := 0x7ffffc000000003ffffffbf00000000000000000000000000000000000000241580a0140028050280a60090024001200900ac02b0085812c014000140500005014000000000000000000000000000000000000000000000000000000000000000007f8781ff8078183ff0ff03f7fc1f0050ff83e00a1ff07c028a2a88a3fc3c0bfd7faff5feabfd7fbfdbfe000000000000002bfeaffad7fdbfe000000000000000000ffffffffffffffffffffffffffffffffffffffff00000000ffffffff00000000, a := 0x2108400000210842000000000000000000000000000000008421084210000000000084210000000000000000000000000000000000000000000000000000001084210842100000000000040000000000000000000000000000000000000000000000000000000210842000000000000000000000000000000000000000200000000000, b := 0x0, c := 0x2108400000210842000000000000000000000000000000008421084210000000000084210000000000000000000000000000000000000000000000000000001084210842100000000000040000000000000000000000000000000000000000000000000000000210842000000000000000000000000000000000000000200000000000, r := 0x0 }

def rootWire21 : W := { s := 0x7ffffdffffffdf80000000000000000000000000000000000000000000000b80600c01800300603013802e00b8021c04e003000c00060030018000180600006018000000000000000000000000000000000000000000000000000000000000000007ff801ffff801fbfff000307ffe00060fffc000c1fff80030c3308c3ffc00bfd7faff5feabfd7fbfdbfeaffabfeb5ff6ff800000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000, a := 0x21084210842000000000000000000000000000000000000000000842108421084210000000000000000000000000000000000000000000000000000000000000000008421084210840000000000000000000000000000000000000000000000000000000000000108421000000000000000000000000000000000010000000000, b := 0x0, c := 0x21084210842000000000000000000000000000000000000000000842108421084210000000000000000000000000000000000000000000000000000000000000000008421084210840000000000000000000000000000000000000000000000000000000000000108421000000000000000000000000000000000010000000000, r := 0x0 }

def rootCase0 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  fallback 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xe 0xe 0x1 0x2d6b5ad6b5ad6b5ad6b5ad6b5ad4a5296a5294b5296a52d4a5ad6a5294a5ad4b5a96a5ad4b5a96a52d694a5494a9495292a5292a5254a4a94a5252a5294a52d2a5254a4a94a4ab4a5694a5255a52b4a5232946528ca5294a3394a72952528ce529ca5494a54a4a519ca5394a729529394a948c6118c6318ca318ca518c6529463194a52842118c631 [rootWire0, rootWire1, rootWire2, rootWire3, rootWire4, rootWire5, rootWire6, rootWire7] 0

def rootCase1 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x2b5adab5ad6b6ad6b6ad6d5adad39d2759ce93ace959ced4a56b59d273a56b3b5a95a56b3b5a95a52b68ca338ca738d2929ce729ce34a4a739d2529ce74a52b29ce34a4a74a4a939d694a52549ceb4a52318c2528c63194a328c67294e528ca319ca5394a53a4a519463394a7294e9394a748c610842318c6318c6518c632946318ca52842108c631 [rootWire0, rootWire1, rootWire2, rootWire3, rootWire4, rootWire8, rootWire6, rootWire7]

def rootCase2 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x294ad694a52b5a52b5a52d5ad6b29ce5494e72a4a959ceb39d2949ce52a56b3ad674a56b3ad674a52b58c61284a738ce7194a529ce339c652952529ce739ce929ce339c654a4a939d273a52549ce939d2318c2318421094a328c6518ca528ca319463294a539ca51946328c67294e7394a738c61084210842318c6318c631946318c6528421084631 [rootWire0, rootWire1, rootWire2, rootWire3, rootWire9, rootWire4, rootWire5, rootWire6, rootWire7]

def rootCase3 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x2b5b56b5ad6d5ad6d5ad6d6b56b3a4e759d273ace96a52b39d6b5a4e73a5ad4ad675a5ad4ad675a52d5946338ca9494e719ce72a52539c6739d252a52939ceb2a52539c674a4ab4a5273a5255a52939d232946318463194a3394a518ce528ce529463394a549ca519ca528c6729527394a938c6118c610846318ca318c65194631946528421184631 [rootWire0, rootWire1, rootWire2, rootWire3, rootWire10, rootWire4, rootWire6, rootWire7]

def rootCase4 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x295a5694a5695a52b6ad6b4a56b394e5494e93ace7494ab39d2949d2739d292ad674a56b3b5a959ce958ca338c65284e7194a529ce34a4a739ce3194a539ce929ce34a4a739c67295273a52549ceb4a4e318c2528c6318c611842518ca528ca319ca538c6329ca519463394a518ca7394a748c610842318c610842318c6328c6318ca32842108c231 [rootWire0, rootWire1, rootWire2, rootWire11, rootWire3, rootWire4, rootWire5, rootWire6, rootWire7]

def rootCase5 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x295ad294a56b4a52d5ad6b5ad2939ca5495273ace759ce9295294a4e739d6b3a5254a5ad4ad6759ceb4946338c6738ca5094a52a52539c6739ce319ce7294a92a52539c6739c6939ce52a5255a52939ce3294631846318c6128c63084a528ce52946338c63394a519ca528c6518ce5394a938c6118c61084610846118c6518c631946328421184231 [rootWire0, rootWire1, rootWire2, rootWire12, rootWire3, rootWire4, rootWire5, rootWire6, rootWire7]

def rootCase6 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x2b6ad6b5adab5ad6d6b5ab5ad6b49ce759d294b52759ceb39d6b5a52949d6b3ad675a5ad4b5a969ceb594a54946738ce719ce72a5254a4a94a4e319ce739ceb2a5254a4a939c6939d273a5255a52b4a4e32946528ca528c6128c6518ce528ce529ca548c6339ca519ca5394a518ce7394a948c6118c6318ca10846318c6528c63194a32842118c231 [rootWire0, rootWire1, rootWire13, rootWire3, rootWire4, rootWire5, rootWire6, rootWire7]

def rootCase7 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x2b4a5694a56b6ad695a52b4a56b39d2759ca72a4a7494ab39d2949d273a56b3b5a959d292ad6749ce958ca338ca738d2929ce7194a139c65294e3194a539ce929ce34a4a74a4a939d6949ce3394a939ce318c2528c63194a328c67294e3184610946328c6329ca519463394a7294e928c6538c610842318c6318c650842118c6318ca51842108c611 [rootWire0, rootWire14, rootWire1, rootWire2, rootWire3, rootWire4, rootWire5, rootWire6, rootWire7]

def rootCase8 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x2b4ad294a56d5ad6b4a52b5ad293a4e759ce52a4a759ce9295294a4e73a5ad4ad6759d6b3a52549ceb4946338ca9494e719ce719ce329425294e319ce7294a92a52539c674a4ab4a52739ce349ce7294e32946318463194a3394a518ce3184a318c2128c63394a519ca528c672952728c6728c6118c610846318ca30842308c631946518421184611 [rootWire0, rootWire15, rootWire1, rootWire2, rootWire3, rootWire4, rootWire5, rootWire6, rootWire7]

def rootCase9 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x2b5a5294a5ab5ad6b5ad694a52949ce759ce73ace5494a9295294a52949d6b3ad6759d6b3ad67594a9494a54946738ce719ce719ce339c6739ca1094a5294a92a5254a4a939c6939d2739ce349ce939ca32946528ca528c6128c6518ce3184a31946338421294a519ca5394a518ce728c6738c6118c6318ca1084630842318463194a31842118c211 [rootWire0, rootWire16, rootWire1, rootWire2, rootWire3, rootWire4, rootWire5, rootWire6, rootWire7]

def rootCase10 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x2d5ad6b5adad6b5ab5ad6b5ad6b4a5296a4e73ace759ceb39d6b5a5294a5ad4b5a969d6b3ad6759ceb594a5494a9495292a52919ce339c6739ce319ce739ceb2a5254a4a94a4ab4a56949ce349ce939ce32946528ca5294a3394a729523184a31946338c6339ca519ca5394a72952928c6738c6118c6318ca318ca50842318c63194a51842118c611 [rootWire0, rootWire17, rootWire1, rootWire3, rootWire4, rootWire5, rootWire6, rootWire7]

def rootCase11 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x2b5adab5ad295a5295a52b4a56b39d2759ce93ace959ced4a56b594e529d292ad6749d292ad6749ce958ca338ca738d2929ce729ce34a4a739d2529ce74a52b194a139c6539c672952739ce3394a939ce318c2528c63194a328c67294e528ca319ca5394a53a46308c2128c6518ca728c6538c610842318c6318c6518c6329421084631842108c630 [rootWire18, rootWire0, rootWire1, rootWire2, rootWire3, rootWire4, rootWire5, rootWire6, rootWire7]

def rootCase12 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x2b5b56b5ad2b4a52b4a52b5ad293a4e759d273ace96a52b39d6b59ca529d6b3a52549d6b3a52549ceb4946338ca9494e719ce72a52539c6739d252a52939ceb19ce32942539c6939ce529ce349ce7294e32946318463194a3394a518ce528ce529463394a549c63094631842518ce528c6728c6118c610846318ca318c651942108c2318421184630 [rootWire19, rootWire0, rootWire1, rootWire2, rootWire3, rootWire4, rootWire5, rootWire6, rootWire7]

def rootCase13 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x2b6ad6b5ad694a52b5ad694a52949ce759d294b52759ceb39d6b59ce7395292a52549d6b3ad67594a9494a54946738ce719ce72a5254a4a94a4e319ce739ceb19ce339c6729427294e529ce349ce939ca32946528ca528c6128c6518ce528ce529ca548c6339c630946328c63084a528c6738c6118c6318ca10846318c6528c2108c611842118c230 [rootWire20, rootWire0, rootWire1, rootWire2, rootWire3, rootWire4, rootWire5, rootWire6, rootWire7]

def rootCase14 (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool :=
  next 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff0000000000000000000000000000000000000000000000000000000000000000 0x7ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdff00000000000000000000000000000000000000000000000000000000000000007ffffdffffffdfbffffffbf7ffffff7effffffefdffffffbefbbeefbffffebfd7faff5feabfd7fbfdbfeaffabfeb5ff6ffabfeaffad7fdbfedff5b5ff7fd6d7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 0xd 0x1 0x2d5ad6b5ad6b5ad694a5294a5294a5296a4e73ace759ceb39d6b59ce739d6b3ad67595292a525494a9494a5494a9495292a52919ce339c6739ce319ce739ceb19ce339c6739c6939d27394a1394a7294a32946528ca5294a3394a729523184a31946338c6339c630946328c6518ce71842528c6118c6318ca318ca50842318c2108c630842118c610 [rootWire21, rootWire0, rootWire1, rootWire2, rootWire3, rootWire4, rootWire5, rootWire6, rootWire7]

def rootMerge (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool) : Bool := Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec b0 true (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false true (Bool.rec false true (Bool.rec false true b1))) true (Bool.rec (Bool.rec false true b2) true (Bool.rec false true (Bool.rec false true b3)))) true (Bool.rec (Bool.rec false true b4) true b5)) true (Bool.rec false true (Bool.rec false true b6))) true (Bool.rec (Bool.rec (Bool.rec (Bool.rec false true b7) true b8) true b9) true (Bool.rec false true (Bool.rec false true b10)))) true (Bool.rec (Bool.rec (Bool.rec (Bool.rec false true b11) true b12) true b13) true b14))))))))))

lemma rootMergeFalse {{b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool}} (h0 : b0 = false) (h1 : b1 = false) (h2 : b2 = false) (h3 : b3 = false) (h4 : b4 = false) (h5 : b5 = false) (h6 : b6 = false) (h7 : b7 = false) (h8 : b8 = false) (h9 : b9 = false) (h10 : b10 = false) (h11 : b11 = false) (h12 : b12 = false) (h13 : b13 = false) (h14 : b14 = false) : rootMerge b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 = false := by
  subst b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
  rfl

def rootJoin (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) : Bool := rootMerge (rootCase0 next fallback) (rootCase1 next fallback) (rootCase2 next fallback) (rootCase3 next fallback) (rootCase4 next fallback) (rootCase5 next fallback) (rootCase6 next fallback) (rootCase7 next fallback) (rootCase8 next fallback) (rootCase9 next fallback) (rootCase10 next fallback) (rootCase11 next fallback) (rootCase12 next fallback) (rootCase13 next fallback) (rootCase14 next fallback)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootJoinEq (next : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool) (fallback : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Nat → Bool) :
    checkWith next fallback [] denseRootCuts 0 14 1 FF 1 = rootJoin next fallback := by
  conv_lhs => reduce
  conv_rhs => reduce

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootAssemble
    (h0 : rootCase0 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h1 : rootCase1 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h2 : rootCase2 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h3 : rootCase3 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h4 : rootCase4 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h5 : rootCase5 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h6 : rootCase6 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h7 : rootCase7 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h8 : rootCase8 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h9 : rootCase9 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h10 : rootCase10 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h11 : rootCase11 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h12 : rootCase12 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h13 : rootCase13 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    (h14 : rootCase14 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false)
    : BinarySearch.chk [] denseRootCuts 0 14 1 FF 1 = false := by
  calc
    _ = checkWith (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) [] denseRootCuts 0 14 1 FF 1 := denseUseWith
    _ = rootJoin (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) := rootJoinEq _ _
    _ = false := rootMergeFalse h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase0_done : rootCase0 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase1_done : rootCase1 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase2_done : rootCase2 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase3_done : rootCase3 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase4_done : rootCase4 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase5_done : rootCase5 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase6_done : rootCase6 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase7_done : rootCase7 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase8_done : rootCase8 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase9_done : rootCase9 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase10_done : rootCase10 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase11_done : rootCase11 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase12_done : rootCase12 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase13_done : rootCase13 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootCase14_done : rootCase14 (fun l m g k t z v => BinarySearch.look1 l m g 14 14 k t z v) (fun l m g K k t z v y => BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem denseRootClosed : BinarySearch.chk [] cutsGrade0 0 14 1 FF 1 = false :=
  rootAssemble
    rootCase0_done rootCase1_done rootCase2_done rootCase3_done
    rootCase4_done rootCase5_done rootCase6_done rootCase7_done
    rootCase8_done rootCase9_done rootCase10_done rootCase11_done
    rootCase12_done rootCase13_done rootCase14_done

end Search
end DenseRootParts

lemma workRoot : BinarySearch.chk [] cutsGrade0 0 14 1 FF 1 = false := DenseRootParts.denseRootClosed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma workReject (S : Finset ℕ) (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 14 1 S) : False := by
  refine BinarySearch.rejectMinimum (Q := cutsGrade0) (L := 15)
    (by decide +kernel) (by decide) (by decide) cutsGradeOk0 sw hl workBaseFloor [(FF,1)] ffull ?_
  intro p member
  simp only [List.mem_singleton] at member
  subst p
  exact workRoot

end PEqualNP.Outside.L_meta_55705

theorem PEqualNP.Outside.L_meta_55705 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) :=
  PEqualNP.Outside.L_meta_55705.targetWithAcceptedFramework PEqualNP.Outside.L_meta_55705.workBaseFloor PEqualNP.Outside.L_meta_55705.workReject

