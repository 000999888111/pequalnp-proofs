import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_52618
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
def NN : Nat := 947
def AA : Nat := 0x3fffffbfffffbefffffefbfffffbfffffbdfffffdfffffdefffffefffffef7fffff7bfffffbdeffffb556abfff55fffadfffabfff6fffdad55fffabfff5fffafffdfffb6d6bfff6afffdfffb6dbfff6fffdb6fffdbfff0000000000000000000000000000000000000000000000000000000000000000
def HX : Nat := 0x4aa954000aa00052000540009000252aa00054000a000500020004929400095000200049240009000249000240000000000000000000000000000000000000000000000000000000000000000000
def HY : Nat := 0x400000400000410000010400000400000420000020000021000001000001080000084000004210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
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
  Bool.rec (motive := fun _ => Bool) false (
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length) (Nat.beq (cov d l v) l)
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
def segsX : List (ℕ × ℕ) := [(255, 270), (270, 273), (273, 288), (288, 291), (291, 294), (294, 297), (297, 312), (312, 315), (315, 330), (330, 333), (333, 336), (336, 339), (339, 342), (342, 357), (357, 372), (372, 374), (374, 376), (376, 379), (379, 394), (394, 396), (396, 399), (399, 401), (401, 404), (404, 407), (407, 410), (410, 425), (425, 440), (440, 442), (442, 457), (457, 459), (459, 474), (474, 476), (476, 478), (478, 493), (493, 495), (495, 497), (497, 499), (499, 501), (501, 504), (504, 506), (506, 509), (509, 524), (524, 527), (527, 542), (542, 544), (544, 546), (546, 561), (561, 564), (564, 566), (566, 581), (581, 583), (583, 585), (585, 587), (587, 602), (602, 604), (604, 606), (606, 608), (608, 611), (611, 613), (613, 615), (615, 617), (617, 619), (619, 622)]
def segsY : List (ℕ × ℕ) := [(622, 640), (640, 645), (645, 650), (650, 674), (674, 679), (679, 703), (703, 708), (708, 732), (732, 756), (756, 761), (761, 785), (785, 809), (809, 814), (814, 838), (838, 862), (862, 868), (868, 892), (892, 898), (898, 922), (922, 946)]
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
      obtain ⟨w, hw, hs1⟩ := hm.1.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    unfold tst
    rw [hcov]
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
  have : Std.Symm (fun a c : L_meta_52618.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
    {go : (L_meta_52618.X → L_meta_52618.X → Bool) → List L_meta_52618.X → Bool}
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
        have : a.s = c.s := congrArg L_meta_52618.X.s e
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
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_52618.X → L_meta_52618.X → Bool) → List L_meta_52618.X → Bool,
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
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_52618.X.s e))
end sound
def rawP : List ℕ := [0x1fffffc000000000000000000000000000000000000000007fffff000000001fffffc0f0000000104805024028640484809320280000402848090404920284058000480901202840580208091202c0b20484813000000000000000000000000000000000000000000000000000000000000000001004ab5504a8000212a080044a80042a84002254002234200112a2119ba0000893082155d81e004a800608000040000c0000800060000004000008000000020001fff801080000a0001fff80c00006fffc360001bfffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xfffffe000000000000003fffff81fffffde000000000000130801180011900251009c00020118002320129009c0130020002311009c013010c0453011841011cc04a0000000000000000000000000000000000000000000000000000000000000000020891001891020442441010891010851080844888c55a8004221404220c10a534e00319973c008910010000001000000000200006fffc01040000000040002fffc00000c0000062fffc00006180006000186fffd8000cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0x1fffffc000000000000007fffff00000003fffffbc00000000000000001008a00045100491009600250020004510092204b0025004a0103011234045008a080411600450d00490812c0000000000000000000000000000000000000000000000000000000000000000041104806104840884122021104a29364801081241080c442948da08405200c626b7842021802110480402000000000200002bfff000000c00000200005fff8000000006060000680000000301bfff00001b00001bffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xfffffe00000007fffff7fffff78000000000000000000000000002c200261202e000580016000080261405c002c0016002c0801405c00016002c1a60098002609a02e000b0000000000000000000000000000000000000000000000000000000000000000008222101822108110884404222104218110a519c82109080318c9c318c9cf10840c00842060402221010000000400002dfff800000000020100002bfff0000000000003006bfff00000000036c000000001b6fffc0000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0x1fffffc0000000fffffefffffef000000000000000000000000000000000000040130280b8000b00016000580400a0b80016000b0005800b01a68026000098013013482e020b80000b0002c0000000000000000000000000000000000000000000000000000000000000000010440606040610221018828c3c608420600c611f0c611f1e4200e04200e002100701108038004440604008000055fff8000000000000018015fff8000000000000000036d0000000000000036dbfff6fffc0000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0x7fffff01fffffdfffffde00000000000000000000000000000000000000000000000800503c0001c0001c00038000e00d6a02c00058002c0016002c0134a0780241e003c0000070001c00001c000700000000000000000000000000000000000000000000000000000000000000000020803818003820c3e0e003083f83083f83d001e01001e000800f00800f00240078002003c008880383000abfff00000000000000000001ad400000000000000000000036d6bfff6afffdfff8000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0x1fffffc00000007fffff7c000000000000000000000000000000000000000000000000000000000001aaa012000090000900012000480094a0b00016000b0005800b0000001400005000a00000140005000005000140000000000000000000000000000000000000000000000000000000000000000003f07c02007c00083ff00f80fc0000fc000007e00007e000803f00003f000401f800200fc0011007c035560000000000000000000000001ad55fffabfff5fffafffdfff800000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0x1fffffdfffffdf000000000000000000000000000000000000000000000000000000000000000000012ab05c0002e0004e0005c00270000000c00018000c0006000c0000001800006000c00000180006000006000180000000000000000000000000000000000000000000000000000000000000000003ff8003ff8003efc000003f00003f000021f80001f800010fc0000fc000087e000043f0000200f8003556abfff55fffadfffabfff6fffc000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 256 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := 0x3fffffbfffffbefffffefbfffffbfffffbdfffffdfffffdefffffefffffef7fffff7bfffffbdeffffb556abfff55fffadfffabfff6fffdad55fffabfff5fffafffdfffb6d6bfff6afffdfffb6dbfff6fffdb6fffdbffffffffffffffffffefffffffffffffffcfffffffefffffffefffeffeefefaeca0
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
    have : Std.Symm (fun a b : L_meta_52618.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_52618.X.s e)) hpb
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
lemma apI {A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp [] e.1 e.2) (hb : ∀ e ∈ B, Imp [] e.1 e.2) : ∀ e ∈ A ++ B, Imp [] e.1 e.2 := fun e he =>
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
def f (x : Fin 8 → Bool) : Bool := (x 0 && x 2) || (x 1 && x 3) || (x 0 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7)
def EF : ℕ := (rawP.getD 0 0 &&& rawP.getD 2 0) ||| (rawP.getD 1 0 &&& rawP.getD 3 0) ||| (rawP.getD 0 0 &&& rawP.getD 4 0) ||| (rawP.getD 2 0 &&& rawP.getD 4 0) ||| (rawP.getD 0 0 &&& rawP.getD 5 0) ||| (rawP.getD 1 0 &&& rawP.getD 5 0) ||| (rawP.getD 3 0 &&& rawP.getD 5 0) ||| (rawP.getD 0 0 &&& rawP.getD 6 0) ||| (rawP.getD 1 0 &&& rawP.getD 6 0) ||| (rawP.getD 2 0 &&& rawP.getD 6 0) ||| (rawP.getD 3 0 &&& rawP.getD 6 0) ||| (rawP.getD 4 0 &&& rawP.getD 6 0) ||| (rawP.getD 1 0 &&& rawP.getD 7 0) ||| (rawP.getD 2 0 &&& rawP.getD 7 0) ||| (rawP.getD 3 0 &&& rawP.getD 7 0) ||| (rawP.getD 4 0 &&& rawP.getD 7 0) ||| (rawP.getD 5 0 &&& rawP.getD 7 0)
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
def CC : List PEqualNP.CircuitLowerBounds.Gate := [⟨.or, [2, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [19, 22]⟩]
set_option maxRecDepth 100000 in
lemma dec_f : ∀ x : Fin 8 → Bool, decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) = f x := by decide +kernel
set_option maxRecDepth 100000 in
lemma CC_f : ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨CC, 23⟩ (List.ofFn x) = f x := by decide +kernel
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
      obtain ⟨w, hw, hs1⟩ := hm.1.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    unfold tst
    rw [hcov]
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
    {go : (L_meta_52618.X → L_meta_52618.X → Bool) → List L_meta_52618.X → Bool}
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
        have : a.s = c.s := congrArg L_meta_52618.X.s e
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
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_52618.X → L_meta_52618.X → Bool) → List L_meta_52618.X → Bool,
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
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_52618.X.s e))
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
    have : Std.Symm (fun a b : L_meta_52618.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_52618.X.s e)) hpb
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
    ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl (C_mono sw))⟩
  rcases branch with lt | chk
  · have := hm.size.2; omega
  · refine BinarySearch.rejectMinimum (Q := Q) (L := h+1) hp (by omega) (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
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
lemma compareShort {q u budget : ℕ} (hbudget : budget < 16) (hq : q ≤ budget) (hu : u ≤ 1)
    (st : Steps (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0))) (floor : Imp [] 0 15)
    (no : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] 0 → Live Z0 (mz 0) (tz 0) 15 1 S → False) : monoResult budget := by
  obtain ⟨k,t,S,hk,ht,_,hS,hl⟩ := st.liveCount
  have hlow : 15 ≤ k := by
    by_contra bad
    exact floor k (by omega) (hl.sol.mono le_rfl hS)
  have he : k = 15 := by omega
  subst k
  have hm : Min Z0 (mz 0) (tz 0) 15 t S := by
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
def P5 : List (ℕ × ℕ) := []
def G5 : List (ℕ × ℕ) := []
lemma P5ok : ∀ e ∈ P5, Imp [] e.1 e.2 := by simp [P5]
lemma G5ok : ∀ e ∈ G5, HasGrade 1 e := by simp [G5]

noncomputable section fastcore2

def putFast (m : Nat) (isOr : Bool) (s1 s2 x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  st (Bool.rec (motive := fun _ => Nat) (Nat.land s1 s2) (Nat.lor s1 s2) isOr) (fun s =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (st x (fun x1 => st y (fun y1 => st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))
        false (Nat.beq s m))
      false (Nat.beq s 0))

def midF0 (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W)
    (a c : W) (isOr : Bool) (s1 s2 x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z' =>
      kids (child f g) e n z' a.c c.c a.s c.s true true (putFast m isOr s1 s2 x y v)))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)

def midF2 (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W)
    (a c : W) (oa oc isOr : Bool) (s1 s2 x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z' =>
      kids (child f g) e n z' a.c c.c a.s c.s oa oc (putFast m isOr s1 s2 x y v)))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)

def pairF0And (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s _ u =>
    X.rec (motive := fun _ => Bool) (fun c s' _ u' =>
      Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (midF0 f m g e n z v a c false s s' (Nat.lor a.a c.a) (Nat.land a.b c.b))
          (Nat.beq (Nat.xor (Nat.land u' s) u') 0))
        (Nat.beq (Nat.xor (Nat.land u s') u) 0)) cx) ax

def pairF0Or (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u =>
    X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
      Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (midF0 f m g e n z v a c true s s' (Nat.land a.a c.a) (Nat.lor a.b c.b))
          (Nat.beq (Nat.land u' q) 0))
        (Nat.beq (Nat.land u q') 0)) cx) ax

def pairF1And (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s _ u =>
    X.rec (motive := fun _ => Bool) (fun c s' _ u' =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (midF2 f m g e n z v a c false true false s s' (Nat.lor a.a c.a) (Nat.land a.b c.b))
          (Nat.beq (Nat.xor (Nat.land u' s) u') 0))
        (midF2 f m g e n z v a c true (Nat.beq (Nat.xor (Nat.land u' s) u') 0) false s s' (Nat.lor a.a c.a) (Nat.land a.b c.b))
        (Nat.beq (Nat.xor (Nat.land u s') u) 0)) cx) ax

def pairF1Or (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u =>
    X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (midF2 f m g e n z v a c false true true s s' (Nat.land a.a c.a) (Nat.lor a.b c.b))
          (Nat.beq (Nat.land u' q) 0))
        (midF2 f m g e n z v a c true (Nat.beq (Nat.land u' q) 0) true s s' (Nat.land a.a c.a) (Nat.lor a.b c.b))
        (Nat.beq (Nat.land u q') 0)) cx) ax

def pairF2And (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s _ u =>
    X.rec (motive := fun _ => Bool) (fun c s' _ u' =>
      midF2 f m g e n z v a c (Nat.beq (Nat.xor (Nat.land u s') u) 0) (Nat.beq (Nat.xor (Nat.land u' s) u') 0) false s s' (Nat.lor a.a c.a) (Nat.land a.b c.b)) cx) ax

def pairF2Or (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u =>
    X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
      midF2 f m g e n z v a c (Nat.beq (Nat.land u q') 0) (Nat.beq (Nat.land u' q) 0) true s s' (Nat.land a.a c.a) (Nat.lor a.b c.b)) cx) ax

def pairF0 (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (pairF0Or f m g e n z v ax cx) true (pairF0And f m g e n z v ax cx)

def pairF1 (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (pairF1Or f m g e n z v ax cx) true (pairF1And f m g e n z v ax cx)

def pairF2 (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (pairF2Or f m g e n z v ax cx) true (pairF2And f m g e n z v ax cx)

def pairSel (d1 : Nat) (hAnd hOr hBoth : X → X → Bool) : X → X → Bool :=
  Bool.rec (motive := fun _ => X → X → Bool)
    (Bool.rec (motive := fun _ => X → X → Bool) hBoth hOr (Nat.beq d1 1))
    hAnd (Nat.beq d1 0)

def nodeFast (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun xs n1 =>
    Bool.rec (motive := fun _ => Bool) (go (pairF0 f m g e n1 z v) xs)
      (Bool.rec (motive := fun _ => Bool) (go (pairF1 f m g e n1 z v) xs)
        (go (pairF2 f m g e n1 z v) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (mkX d l (wst d l v) v) (Nat.pred n)

def nodeFastD (d1 : Nat) (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun xs n1 =>
    Bool.rec (motive := fun _ => Bool)
      (go (pairSel d1 (pairF0And f m g e n1 z v) (pairF0Or f m g e n1 z v) (pairF0 f m g e n1 z v)) xs)
      (Bool.rec (motive := fun _ => Bool)
        (go (pairSel d1 (pairF1And f m g e n1 z v) (pairF1Or f m g e n1 z v) (pairF1 f m g e n1 z v)) xs)
        (go (pairSel d1 (pairF2And f m g e n1 z v) (pairF2Or f m g e n1 z v) (pairF2 f m g e n1 z v)) xs)
        (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (mkX d l (wst d l v) v) (Nat.pred n)

def mv0Fast (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          nodeFast (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (nodeFast (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (nodeFast (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length

def look0Fast (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv0Fast ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel

def look10Fast (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv0Fast (look0Fast l m g K) l m g k t z v y) true
        (nodeFast (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel

def topC0Fast (l m g K H ph k t z : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv0Fast (look0Fast l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeFast (look10Fast l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)

def startv0Fast (l m g B K t p H ph : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC0Fast l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

def chk0Fast (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv0Fast l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)

end fastcore2

lemma putFast_eq (m : ℕ) (isOr : Bool) (s1 s2 x y : ℕ) (v : List W) :
    putFast m isOr s1 s2 x y v = put m (Bool.rec (motive := fun _ => ℕ) (Nat.land s1 s2) (Nat.lor s1 s2) isOr) x y v := rfl

private lemma nbeq0 {x : ℕ} (hx : x ≠ 0) : Nat.beq x 0 = false := by
  cases h : Nat.beq x 0
  · rfl
  · exact False.elim (hx (Nat.eq_of_beq_eq_true h))

lemma beq_lor_zero (a b : ℕ) :
    Nat.beq (Nat.lor a b) 0 = Bool.rec (motive := fun _ => Bool) false (Nat.beq b 0) (Nat.beq a 0) := by
  rw [bR, no]
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha; subst hb; rfl
  · subst ha; simp [nbeq0 hb]
  · subst hb; simp [nbeq0 ha]
  · have hab : (a ||| b) ≠ 0 := by
      intro h; apply ha; apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun x => x.testBit i) h; simp at hi; simp [hi.1]
    simp [nbeq0 ha, nbeq0 hab]

lemma beq_mul_zero (a b : ℕ) :
    Nat.beq (Nat.mul a b) 0 = Bool.rec (motive := fun _ => Bool) (Nat.beq b 0) true (Nat.beq a 0) := by
  have hm : Nat.mul a b = a * b := rfl
  rw [hm, bR]
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha; subst hb; rfl
  · subst ha; simp
  · subst hb; simp [nbeq0 ha]
  · simp [nbeq0 ha, nbeq0 hb, nbeq0 (mul_ne_zero ha hb)]

lemma pairF0_eq (f : ℕ → List W → Bool) (m g e n z : ℕ) (v : List W) :
    pairF0 f m g e n z v = pair (f0 (mid f m g e n z v)) := by
  funext ax cx
  cases ax with | mk a s q u =>
  cases cx with | mk c s' q' u' =>
  unfold pairF0 pairF0And pairF0Or pair f0 mid midF0
  simp only [beq_lor_zero, putFast_eq]
  cases Nat.beq (Nat.xor (Nat.land u s') u) 0 <;>
    cases Nat.beq (Nat.xor (Nat.land u' s) u') 0 <;>
    cases Nat.beq (Nat.land u q') 0 <;>
    cases Nat.beq (Nat.land u' q) 0 <;> rfl

lemma pairF1_eq (f : ℕ → List W → Bool) (m g e n z : ℕ) (v : List W) :
    pairF1 f m g e n z v = pair (f1 (mid f m g e n z v)) := by
  funext ax cx
  cases ax with | mk a s q u =>
  cases cx with | mk c s' q' u' =>
  unfold pairF1 pairF1And pairF1Or pair f1 mid midF2
  simp only [beq_mul_zero, putFast_eq]
  cases Nat.beq (Nat.xor (Nat.land u s') u) 0 <;>
    cases Nat.beq (Nat.xor (Nat.land u' s) u') 0 <;>
    cases Nat.beq (Nat.land u q') 0 <;>
    cases Nat.beq (Nat.land u' q) 0 <;> rfl

lemma pairF2_eq (f : ℕ → List W → Bool) (m g e n z : ℕ) (v : List W) :
    pairF2 f m g e n z v = pair (f2 (mid f m g e n z v)) := by
  funext ax cx
  cases ax with | mk a s q u =>
  cases cx with | mk c s' q' u' =>
  unfold pairF2 pairF2And pairF2Or pair f2 mid midF2
  simp only [putFast_eq]

lemma nodeFast_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeFast f d l m g e n z v go = node f d l m g e n z v go := by
  unfold nodeFast node
  dsimp only
  rw [pairF0_eq, pairF1_eq, pairF2_eq]

lemma mv0Fast_eq (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) :
    mv0Fast F l m g k t z v y = mv F l m g k t z v y := by
  unfold mv0Fast mv
  simp only [nodeFast_eq]

private lemma look0Fast_succ (l m g fuel k t z : ℕ) (v : List W) :
    look0Fast l m g (fuel + 1) k t z v =
      Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv0Fast (look0Fast l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) := rfl

private lemma look0_succ (l m g fuel k t z : ℕ) (v : List W) :
    look l m g (fuel + 1) k t z v =
      Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) := rfl

lemma look0Fast_eq (l m g fuel : ℕ) : look0Fast l m g fuel = look l m g fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext k t z v
    rw [look0Fast_succ, look0_succ]
    have hfn : (fun y => mv0Fast (look0Fast l m g fuel) l m g k t z v y) =
        (fun y => mv (look l m g fuel) l m g k t z v y) := by
      funext y; rw [ih, mv0Fast_eq]
    rw [hfn]

private lemma look10Fast_succ (l m g K fuel k t z : ℕ) (v : List W) :
    look10Fast l m g K (fuel + 1) k t z v =
      Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
        Bool.rec (motive := fun _ => Bool) (mv0Fast (look0Fast l m g K) l m g k t z v y) true
          (nodeFast (look10Fast l m g K fuel (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1) := rfl

private lemma look10_succ (l m g K fuel k t z : ℕ) (v : List W) :
    look1 l m g K (fuel + 1) k t z v =
      Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
        Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
          (node (look1 l m g K fuel (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1) := rfl

lemma look10Fast_eq (l m g K fuel : ℕ) : look10Fast l m g K fuel = look1 l m g K fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext k t z v
    rw [look10Fast_succ, look10_succ]
    have hfn : (fun y => Bool.rec (motive := fun _ => Bool) (mv0Fast (look0Fast l m g K) l m g k t z v y) true
          (nodeFast (look10Fast l m g K fuel (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS)) =
        (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
          (node (look1 l m g K fuel (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS)) := by
      funext y; rw [ih, look0Fast_eq, mv0Fast_eq, nodeFast_eq]
    rw [hfn]

lemma chk0Fast_eq (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    chk0Fast E Q Z K t H ph = chk E Q Z K t H ph := by
  unfold chk0Fast chk startv0Fast startv topC0Fast topC
  simp only [mv0Fast_eq, look0Fast_eq, look10Fast_eq, nodeFast_eq]

private lemma scan_or_false {p1 p2 : X → Bool} {xs : List X}
    (h1 : scan p1 xs = false) (h2 : scan p2 xs = false) :
    scan (fun x => Bool.rec (motive := fun _ => Bool) (p2 x) true (p1 x)) xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (scan p1 xs) true (p1 x) = false at h1
    change Bool.rec (motive := fun _ => Bool) (scan p2 xs) true (p2 x) = false at h2
    change Bool.rec (motive := fun _ => Bool) (scan _ xs) true (Bool.rec (motive := fun _ => Bool) (p2 x) true (p1 x)) = false
    cases hp1 : p1 x <;> rw [hp1] at h1
    · cases hp2 : p2 x <;> rw [hp2] at h2
      · exact ih h1 h2
      · simp at h2
    · simp at h1

private lemma pairsC_or_false {H : ℕ} {h1 h2 : X → X → Bool} {xs : List X}
    (p1 : pairsC H h1 xs = false) (p2 : pairsC H h2 xs = false) :
    pairsC H (fun a c => Bool.rec (motive := fun _ => Bool) (h2 a c) true (h1 a c)) xs = false := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    change Bool.rec (motive := fun _ => Bool) (pairsC H h1 r) true (scan _ r) = false at p1
    change Bool.rec (motive := fun _ => Bool) (pairsC H h2 r) true (scan _ r) = false at p2
    change Bool.rec (motive := fun _ => Bool) (pairsC H _ r) true (scan _ r) = false
    cases hs1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h1 a x) (hb H (Nat.add a.s x.s))) r <;> rw [hs1] at p1
    · cases hs2 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h2 a x) (hb H (Nat.add a.s x.s))) r <;> rw [hs2] at p2
      · have hsc : (fun x => Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) (h2 a x) true (h1 a x)) (hb H (Nat.add a.s x.s))) =
            (fun x => Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) false (h2 a x) (hb H (Nat.add a.s x.s))) true
              (Bool.rec (motive := fun _ => Bool) false (h1 a x) (hb H (Nat.add a.s x.s)))) := by
          funext x; cases hb H (Nat.add a.s x.s) <;> cases h1 a x <;> cases h2 a x <;> rfl
        rw [hsc, scan_or_false hs1 hs2, ih p1 p2]
      · simp at p2
    · simp at p1

lemma nodeFastD_split {H : ℕ} {f : ℕ → List W → Bool} {d : Bool} {l m g e n z : ℕ} {v : List W}
    (h0 : nodeFastD 0 f d l m g e n z v (fun h xs => pairsC H h (fs xs)) = false)
    (h1 : nodeFastD 1 f d l m g e n z v (fun h xs => pairsC H h (fs xs)) = false) :
    nodeFast f d l m g e n z v (fun h xs => pairsC H h (fs xs)) = false := by
  have hp0 : pairSel 0 (pairF0And f m g e n.pred z v) (pairF0Or f m g e n.pred z v) (pairF0 f m g e n.pred z v) = pairF0And f m g e n.pred z v := rfl
  have hp1 : pairSel 1 (pairF0And f m g e n.pred z v) (pairF0Or f m g e n.pred z v) (pairF0 f m g e n.pred z v) = pairF0Or f m g e n.pred z v := rfl
  have hq0 : pairSel 0 (pairF1And f m g e n.pred z v) (pairF1Or f m g e n.pred z v) (pairF1 f m g e n.pred z v) = pairF1And f m g e n.pred z v := rfl
  have hq1 : pairSel 1 (pairF1And f m g e n.pred z v) (pairF1Or f m g e n.pred z v) (pairF1 f m g e n.pred z v) = pairF1Or f m g e n.pred z v := rfl
  have hr0 : pairSel 0 (pairF2And f m g e n.pred z v) (pairF2Or f m g e n.pred z v) (pairF2 f m g e n.pred z v) = pairF2And f m g e n.pred z v := rfl
  have hr1 : pairSel 1 (pairF2And f m g e n.pred z v) (pairF2Or f m g e n.pred z v) (pairF2 f m g e n.pred z v) = pairF2Or f m g e n.pred z v := rfl
  unfold nodeFastD at h0 h1
  unfold nodeFast
  dsimp only at h0 h1 ⊢
  rw [hp0, hq0, hr0] at h0
  rw [hp1, hq1, hr1] at h1
  cases hb1 : Nat.ble n e <;> rw [hb1] at h0 h1
  · exact pairsC_or_false h0 h1
  · cases hb2 : Nat.ble (Nat.succ n) e <;> rw [hb2] at h0 h1
    · exact pairsC_or_false h0 h1
    · exact pairsC_or_false h0 h1

private lemma rm_det (a c : ℕ) (v : List W) : ∃ r0, ∀ (h : List W → Bool), rm a c v h = h r0 := by
  induction v with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons w v ih =>
    obtain ⟨r0, hr0⟩ := ih
    have step : ∀ (h : List W → Bool), rm a c (w :: v) h =
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm a c v (fun r => h (w :: r))) (rm a c v h) (Nat.beq w.s c)) (rm a c v h) (Nat.beq w.s a) :=
      fun _ => rfl
    cases hb1 : Nat.beq w.s a <;> cases hb2 : Nat.beq w.s c
    · exact ⟨w :: r0, fun h => by rw [step, hb1, hb2]; exact hr0 (fun r => h (w :: r))⟩
    · exact ⟨r0, fun h => by rw [step, hb1, hb2]; exact hr0 h⟩
    · exact ⟨r0, fun h => by rw [step, hb1, hb2]; exact hr0 h⟩
    · exact ⟨r0, fun h => by rw [step, hb1, hb2]; exact hr0 h⟩

private lemma ins_det (o : W) (v : List W) :
    (∀ (h : List W → Bool), ins o v h = false) ∨ ∃ r0, ∀ (h : List W → Bool), ins o v h = h r0 := by
  induction v with
  | nil => exact Or.inr ⟨[o], fun _ => rfl⟩
  | cons w t ih =>
    have step : ∀ (h : List W → Bool), ins o (w :: t) h =
        Bool.rec (motive := fun _ => Bool) (ins o t (fun r => h (w :: r)))
          (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) :=
      fun _ => rfl
    cases hb1 : Nat.ble w.s o.s
    · rcases ih with h0 | ⟨r0, hr0⟩
      · exact Or.inl fun h => by rw [step, hb1]; exact h0 (fun r => h (w :: r))
      · exact Or.inr ⟨w :: r0, fun h => by rw [step, hb1]; exact hr0 (fun r => h (w :: r))⟩
    · cases hb2 : Nat.beq o.s w.s
      · exact Or.inr ⟨o :: w :: t, fun h => by rw [step, hb1, hb2]⟩
      · exact Or.inl fun h => by rw [step, hb1, hb2]

private lemma putFast_det (m : ℕ) (isOr : Bool) (s1 s2 x y : ℕ) (v : List W) :
    (∀ (h : List W → Bool), putFast m isOr s1 s2 x y v h = false) ∨ ∃ r0, ∀ (h : List W → Bool), putFast m isOr s1 s2 x y v h = h r0 := by
  unfold putFast
  simp only [st_eq]
  generalize Bool.rec (motive := fun _ => ℕ) (Nat.land s1 s2) (Nat.lor s1 s2) isOr = s
  cases Nat.beq s 0
  · cases Nat.beq s m
    · exact ins_det ⟨s, x, y, Nat.lor x y, 0⟩ v
    · exact Or.inl fun _ => rfl
  · exact Or.inl fun _ => rfl

private lemma tst_dichotomy (d : Bool) (l e : ℕ) (v : List W) :
    (∀ F, tst d l e v F = false) ∨ ∃ y, ∀ F, tst d l e v F = F y := by
  unfold tst
  cases Nat.beq (cov d l v) l
  · exact Or.inl fun _ => rfl
  · dsimp only
    cases Nat.beq v.length e
    · cases Nat.beq (Nat.succ v.length) e
      · exact Or.inr ⟨0, fun _ => rfl⟩
      · cases bip l (wst d l v) v []
        · cases flk l (wst d l v) v star
          · exact Or.inr ⟨1, fun _ => rfl⟩
          · exact Or.inr ⟨0, fun _ => rfl⟩
        · exact Or.inl fun _ => rfl
    · cases rect d l (wst d l v) v []
      · exact Or.inr ⟨0, fun _ => rfl⟩
      · exact Or.inl fun _ => rfl

private lemma b_or_false {a b : Bool} (h : Bool.rec (motive := fun _ => Bool) b true a = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> simp at h ⊢

private lemma b_or_family {α : Type} {L : List α} {A B : α → Bool} {a b : Bool}
    (ha : (∀ p ∈ L, A p = false) → a = false)
    (hb : (∀ p ∈ L, B p = false) → b = false)
    (hall : ∀ p ∈ L, Bool.rec (motive := fun _ => Bool) (B p) true (A p) = false) :
    Bool.rec (motive := fun _ => Bool) b true a = false := by
  rw [ha fun p hp => (b_or_false (hall p hp)).1, hb fun p hp => (b_or_false (hall p hp)).2]

private lemma b_ite_family {α : Type} {L : List α} {E T : α → Bool} {e t : Bool} (c : Bool)
    (he : (∀ p ∈ L, E p = false) → e = false)
    (ht : (∀ p ∈ L, T p = false) → t = false)
    (hall : ∀ p ∈ L, Bool.rec (motive := fun _ => Bool) (E p) (T p) c = false) :
    Bool.rec (motive := fun _ => Bool) e t c = false := by
  cases c
  · exact he hall
  · exact ht hall

private lemma b_and_family {α : Type} {L : List α} {A : α → Bool} {a : Bool} (c : Bool)
    (ha : (∀ p ∈ L, A p = false) → a = false)
    (hall : ∀ p ∈ L, Bool.rec (motive := fun _ => Bool) false (A p) c = false) :
    Bool.rec (motive := fun _ => Bool) false a c = false :=
  b_ite_family c (fun _ => rfl) ha hall

private lemma child_family {α : Type} {L : List α} {F : α → ℕ → List W → Bool} {f : ℕ → List W → Bool}
    (hf : ∀ z r, (∀ a ∈ L, F a z r = false) → f z r = false)
    {g z : ℕ} {mk : (List W → Bool) → Bool}
    (hmk : (∀ h, mk h = false) ∨ ∃ r0, ∀ h, mk h = h r0)
    (hall : ∀ a ∈ L, child (F a) g mk z = false) : child f g mk z = false := by
  unfold child at hall ⊢
  refine b_and_family (Nat.beq (Nat.land z g) g) (fun hall' => ?_) hall
  simp only [st_eq] at hall' ⊢
  rcases hmk with h0 | ⟨r0, hr0⟩
  · exact h0 _
  · rw [hr0 (f z)]
    exact hf z r0 fun a ha => by have h := hall' a ha; rwa [hr0 (F a z)] at h

private lemma kids_family {α : Type} {L : List α}
    {F : α → ℕ → List W → Bool} {f : ℕ → List W → Bool}
    (hf : ∀ z r, (∀ a ∈ L, F a z r = false) → f z r = false)
    {g e n z x y a c' : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (hmk : (∀ h, mk h = false) ∨ ∃ r0, ∀ h, mk h = h r0)
    (hall : ∀ p ∈ L, kids (child (F p) g) e n z x y a c' oa oc mk = false) :
    kids (child f g) e n z x y a c' oa oc mk = false := by
  have hmk_rm : ∀ u w, (∀ h, mk (fun r => rm u w r h) = false) ∨ ∃ r1, ∀ h, mk (fun r => rm u w r h) = h r1 := by
    intro u w
    rcases hmk with h0 | ⟨r0, hr0⟩
    · exact Or.inl fun _ => h0 _
    · obtain ⟨r1, hr1⟩ := rm_det u w r0
      exact Or.inr ⟨r1, fun h => (hr0 _).trans (hr1 h)⟩
  unfold kids at hall ⊢
  exact b_or_family
    (b_and_family oa (b_and_family oc (child_family hf (hmk_rm a c'))))
    (b_or_family
      (b_and_family (Nat.ble (Nat.succ n) e)
        (b_or_family
          (b_and_family oc (child_family hf (hmk_rm c' c')))
          (b_and_family oa (child_family hf (hmk_rm a a)))))
      (b_and_family (Nat.ble (Nat.succ (Nat.succ n)) e) (child_family hf hmk)))
    hall

private lemma midF2_family {α : Type} {L : List α}
    {F : α → ℕ → List W → Bool} {f : ℕ → List W → Bool}
    (hf : ∀ z r, (∀ a ∈ L, F a z r = false) → f z r = false)
    {m g e n z : ℕ} {v : List W} {a c : W} {oa oc isOr : Bool} {s1 s2 x y : ℕ}
    (hall : ∀ p ∈ L, midF2 (F p) m g e n z v a c oa oc isOr s1 s2 x y = false) :
    midF2 f m g e n z v a c oa oc isOr s1 s2 x y = false := by
  unfold midF2 at hall ⊢
  refine b_and_family _ (fun hall' => ?_) hall
  simp only [st_eq] at hall' ⊢
  exact kids_family hf (putFast_det m isOr s1 s2 x y v) hall'

private lemma midF0_family {α : Type} {L : List α}
    {F : α → ℕ → List W → Bool} {f : ℕ → List W → Bool}
    (hf : ∀ z r, (∀ a ∈ L, F a z r = false) → f z r = false)
    {m g e n z : ℕ} {v : List W} {a c : W} {isOr : Bool} {s1 s2 x y : ℕ}
    (hall : ∀ p ∈ L, midF0 (F p) m g e n z v a c isOr s1 s2 x y = false) :
    midF0 f m g e n z v a c isOr s1 s2 x y = false :=
  midF2_family hf hall

private lemma scan_family {α : Type} {L : List α} {P : α → X → Bool} {p : X → Bool}
    (hp : ∀ x, (∀ a ∈ L, P a x = false) → p x = false) {xs : List X}
    (hall : ∀ a ∈ L, scan (P a) xs = false) : scan p xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : ∀ a ∈ L, P a x = false ∧ scan (P a) xs = false := fun a ha => b_or_false (hall a ha)
    change Bool.rec (motive := fun _ => Bool) (scan p xs) true (p x) = false
    rw [hp x fun a ha => (hx a ha).1, ih fun a ha => (hx a ha).2]

private lemma pairsC_family {α : Type} {L : List α} {H : ℕ} {P : α → X → X → Bool} {h : X → X → Bool}
    (hh : ∀ a c, (∀ q ∈ L, P q a c = false) → h a c = false) {xs : List X}
    (hall : ∀ q ∈ L, pairsC H (P q) xs = false) : pairsC H h xs = false := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    have hr : ∀ q ∈ L, scan (fun x => Bool.rec (motive := fun _ => Bool) false (P q a x) (hb H (Nat.add a.s x.s))) r = false ∧
        pairsC H (P q) r = false := fun q hq => b_or_false (hall q hq)
    change Bool.rec (motive := fun _ => Bool) (pairsC H h r) true (scan _ r) = false
    have hsc : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
      refine scan_family (fun x hx => ?_) (fun q hq => (hr q hq).1)
      cases hhb : hb H (Nat.add a.s x.s)
      · rfl
      · exact hh a x fun q hq => by have := hx q hq; rw [hhb] at this; exact this
    rw [hsc, ih fun q hq => (hr q hq).2]

private lemma pairSel_family {α : Type} {L : List α}
    {F : α → ℕ → List W → Bool} {f : ℕ → List W → Bool}
    (hf : ∀ z r, (∀ a ∈ L, F a z r = false) → f z r = false)
    (d1 m g e n z : ℕ) (v : List W) (ax cx : X) :
    ((∀ p ∈ L, pairSel d1 (pairF0And (F p) m g e n z v) (pairF0Or (F p) m g e n z v) (pairF0 (F p) m g e n z v) ax cx = false) →
      pairSel d1 (pairF0And f m g e n z v) (pairF0Or f m g e n z v) (pairF0 f m g e n z v) ax cx = false) ∧
    ((∀ p ∈ L, pairSel d1 (pairF1And (F p) m g e n z v) (pairF1Or (F p) m g e n z v) (pairF1 (F p) m g e n z v) ax cx = false) →
      pairSel d1 (pairF1And f m g e n z v) (pairF1Or f m g e n z v) (pairF1 f m g e n z v) ax cx = false) ∧
    ((∀ p ∈ L, pairSel d1 (pairF2And (F p) m g e n z v) (pairF2Or (F p) m g e n z v) (pairF2 (F p) m g e n z v) ax cx = false) →
      pairSel d1 (pairF2And f m g e n z v) (pairF2Or f m g e n z v) (pairF2 f m g e n z v) ax cx = false) := by
  cases ax with | mk a s q u =>
  cases cx with | mk c s' q' u' =>
  have h0A : (∀ p ∈ L, pairF0And (F p) m g e n z v ⟨a, s, q, u⟩ ⟨c, s', q', u'⟩ = false) →
      pairF0And f m g e n z v ⟨a, s, q, u⟩ ⟨c, s', q', u'⟩ = false := by
    unfold pairF0And; dsimp only
    exact b_and_family _ (b_and_family _ (midF0_family hf))
  have h0O : (∀ p ∈ L, pairF0Or (F p) m g e n z v ⟨a, s, q, u⟩ ⟨c, s', q', u'⟩ = false) →
      pairF0Or f m g e n z v ⟨a, s, q, u⟩ ⟨c, s', q', u'⟩ = false := by
    unfold pairF0Or; dsimp only
    exact b_and_family _ (b_and_family _ (midF0_family hf))
  have h1A : (∀ p ∈ L, pairF1And (F p) m g e n z v ⟨a, s, q, u⟩ ⟨c, s', q', u'⟩ = false) →
      pairF1And f m g e n z v ⟨a, s, q, u⟩ ⟨c, s', q', u'⟩ = false := by
    unfold pairF1And; dsimp only
    cases Nat.beq (Nat.xor (Nat.land u s') u) 0
    · exact b_and_family _ (midF2_family hf)
    · exact midF2_family hf
  have h1O : (∀ p ∈ L, pairF1Or (F p) m g e n z v ⟨a, s, q, u⟩ ⟨c, s', q', u'⟩ = false) →
      pairF1Or f m g e n z v ⟨a, s, q, u⟩ ⟨c, s', q', u'⟩ = false := by
    unfold pairF1Or; dsimp only
    cases Nat.beq (Nat.land u q') 0
    · exact b_and_family _ (midF2_family hf)
    · exact midF2_family hf
  have h2A : (∀ p ∈ L, pairF2And (F p) m g e n z v ⟨a, s, q, u⟩ ⟨c, s', q', u'⟩ = false) →
      pairF2And f m g e n z v ⟨a, s, q, u⟩ ⟨c, s', q', u'⟩ = false := midF2_family hf
  have h2O : (∀ p ∈ L, pairF2Or (F p) m g e n z v ⟨a, s, q, u⟩ ⟨c, s', q', u'⟩ = false) →
      pairF2Or f m g e n z v ⟨a, s, q, u⟩ ⟨c, s', q', u'⟩ = false := midF2_family hf
  unfold pairSel pairF0 pairF1 pairF2
  cases Nat.beq d1 0 <;> cases Nat.beq d1 1 <;> dsimp only
  · exact ⟨b_or_family h0A h0O, b_or_family h1A h1O, b_or_family h2A h2O⟩
  · exact ⟨h0O, h1O, h2O⟩
  · exact ⟨h0A, h1A, h2A⟩
  · exact ⟨h0A, h1A, h2A⟩

private lemma nodeFastD_family {α : Type} {L : List α}
    {F : α → ℕ → List W → Bool} {f : ℕ → List W → Bool}
    (hf : ∀ z r, (∀ a ∈ L, F a z r = false) → f z r = false)
    {d1 : ℕ} {d : Bool} {l m g e n z H : ℕ} {v : List W}
    (hall : ∀ p ∈ L, nodeFastD d1 (F p) d l m g e n z v (fun h xs => pairsC H h (fs xs)) = false) :
    nodeFastD d1 f d l m g e n z v (fun h xs => pairsC H h (fs xs)) = false := by
  unfold nodeFastD at hall ⊢
  dsimp only at hall ⊢
  exact b_ite_family (Nat.ble n e)
    (pairsC_family (fun ax cx => (pairSel_family hf d1 m g e (Nat.pred n) z v ax cx).1))
    (b_ite_family (Nat.ble (Nat.succ n) e)
      (pairsC_family (fun ax cx => (pairSel_family hf d1 m g e (Nat.pred n) z v ax cx).2.1))
      (pairsC_family (fun ax cx => (pairSel_family hf d1 m g e (Nat.pred n) z v ax cx).2.2)))
    hall

def mFullN (M2 : List ℕ) : Bool := (List.range MM).all (fun r => M2.any (fun H2 => hb H2 r))

private lemma pairs_of_mFullN {M2 : List ℕ} (hM : mFullN M2 = true) {h : X → X → Bool} {ys : List X}
    (hall : ∀ H2 ∈ M2, pairsC H2 h ys = false) : pairs h ys = false := by
  simp only [mFullN, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  induction ys with
  | nil => rfl
  | cons a r ih =>
    have hr := fun H2 hH => b_or_false (hall H2 hH)
    change Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) = false
    have hsc : scan (h a) r = false := by
      have hall_x : ∀ x ∈ r, h a x = false := by
        intro x hxr
        obtain ⟨H2, hpM, hpb⟩ := hM ((a.s + x.s) % MM) (Nat.mod_lt _ (by decide))
        rw [← hb_mod] at hpb
        have hs := scan_false (hr H2 hpM).1 x hxr
        change Bool.rec (motive := fun _ => Bool) false (h a x) (hb H2 (Nat.add a.s x.s)) = false at hs
        have hpb' : hb H2 (Nat.add a.s x.s) = true := hpb
        rw [hpb'] at hs
        exact hs
      clear hr ih hall
      induction r with
      | nil => rfl
      | cons x r ihr =>
        change Bool.rec (motive := fun _ => Bool) (scan (h a) r) true (h a x) = false
        rw [hall_x x List.mem_cons_self, ihr fun y hy => hall_x y (List.mem_cons_of_mem _ hy)]
    rw [hsc, ih fun H2 hH => (hr H2 hH).2]

def pairsCN (H2 : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (scan (fun a => scan (fun c => Bool.rec (motive := fun _ => Bool) false (h a c) (hb H2 (Nat.add a.s c.s))) (fs xs)) (fr xs))
    true
    (pairsC H2 h (fr xs))

private lemma scan_of_all_false {p : X → Bool} {xs : List X} (h : ∀ x ∈ xs, p x = false) : scan p xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (scan p xs) true (p x) = false
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private lemma pairsN_of_mFullN {M2 : List ℕ} (hM : mFullN M2 = true) {h : X → X → Bool} {xs : List X}
    (hall : ∀ H2 ∈ M2, pairsCN H2 h xs = false) : pairsN h xs = false := by
  have hp := fun H2 hH => b_or_false (hall H2 hH)
  unfold pairsN
  rw [pairs_of_mFullN hM fun H2 hH => (hp H2 hH).1]
  simp only [mFullN, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  refine scan_of_all_false fun a ha => scan_of_all_false fun c hc => ?_
  obtain ⟨H2, hH2, hpb⟩ := hM ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
  rw [← hb_mod] at hpb
  have s1 := scan_false (hp H2 hH2).2 a ha
  have s2 := scan_false s1 c hc
  change Bool.rec (motive := fun _ => Bool) false (h a c) (hb H2 (Nat.add a.s c.s)) = false at s2
  have hpb' : hb H2 (Nat.add a.s c.s) = true := hpb
  rw [hpb'] at s2
  exact s2

def pairsPC (H2 q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => Bool.rec (motive := fun _ => Bool) false
    (scan (fun c => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (h a c) (hb H2 (Nat.add a.s c.s)))
      false (Nat.beq c.s q)) xs)
    (Nat.beq a.s q)) xs

def pairsQC (H2 q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => Bool.rec (motive := fun _ => Bool) false
    (scan (fun c => Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (h a c) (hb H2 (Nat.add a.s c.s)))
      (Nat.beq c.s q')) xs)
    (Nat.beq a.s q)) xs

private lemma pairsP_of_mFullN {M2 : List ℕ} (hM : mFullN M2 = true) {q : ℕ} {h : X → X → Bool} {xs : List X}
    (hall : ∀ H2 ∈ M2, pairsPC H2 q h xs = false) : pairsP q h xs = false := by
  simp only [mFullN, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  unfold pairsP
  refine scan_of_all_false fun a ha => ?_
  cases haq : Nat.beq a.s q
  · rfl
  · dsimp only
    refine scan_of_all_false fun c hc => ?_
    cases hcq : Nat.beq c.s q
    · dsimp only
      obtain ⟨H2, hH2, hpb⟩ := hM ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
      rw [← hb_mod] at hpb
      have s1 := scan_false (hall H2 hH2) a ha
      rw [haq] at s1
      have s2 := scan_false s1 c hc
      rw [hcq] at s2
      change Bool.rec (motive := fun _ => Bool) false (h a c) (hb H2 (Nat.add a.s c.s)) = false at s2
      have hpb' : hb H2 (Nat.add a.s c.s) = true := hpb
      rw [hpb'] at s2
      exact s2
    · rfl

private lemma pairsQ_of_mFullN {M2 : List ℕ} (hM : mFullN M2 = true) {q q' : ℕ} {h : X → X → Bool} {xs : List X}
    (hall : ∀ H2 ∈ M2, pairsQC H2 q q' h xs = false) : pairsQ q q' h xs = false := by
  simp only [mFullN, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  unfold pairsQ
  refine scan_of_all_false fun a ha => ?_
  cases haq : Nat.beq a.s q
  · rfl
  · dsimp only
    refine scan_of_all_false fun c hc => ?_
    cases hcq : Nat.beq c.s q'
    · rfl
    · dsimp only
      obtain ⟨H2, hH2, hpb⟩ := hM ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
      rw [← hb_mod] at hpb
      have s1 := scan_false (hall H2 hH2) a ha
      rw [haq] at s1
      have s2 := scan_false s1 c hc
      rw [hcq] at s2
      change Bool.rec (motive := fun _ => Bool) false (h a c) (hb H2 (Nat.add a.s c.s)) = false at s2
      have hpb' : hb H2 (Nat.add a.s c.s) = true := hpb
      rw [hpb'] at s2
      exact s2

private lemma cv_family {α : Type} {L : List α} {d : Bool} {l : ℕ} {v : List W} {B : α → Bool} {b : Bool}
    (hb : (∀ p ∈ L, B p = false) → b = false)
    (hall : ∀ p ∈ L, cv d l v (B p) = false) : cv d l v b = false := by
  unfold cv at hall ⊢
  cases d
  · exact b_and_family (Nat.beq (cov false l v) l) hb hall
  · exact hb hall

private lemma prd_family {α : Type} {L : List α} {t : ℕ} {F : α → ℕ → Bool} {f : ℕ → Bool}
    (hf : ∀ s, (∀ p ∈ L, F p s = false) → f s = false)
    (hall : ∀ p ∈ L, prd t (F p) = false) : prd t f = false := by
  cases t
  · rfl
  · exact hf _ hall

private lemma anySub_family {α : Type} {L : List α}
    {d : Bool} {l : ℕ} {v : List W} {c : ℕ} {F : α → List W → Bool} {f : List W → Bool}
    (hf : ∀ r, (∀ a ∈ L, F a r = false) → f r = false)
    (hall : ∀ a ∈ L, anySub d l v c (F a) = false) : anySub d l v c f = false := by
  induction v generalizing c F f with
  | nil => exact hf [] hall
  | cons w t ih =>
    have step : ∀ (g : List W → Bool), anySub d l (w :: t) c g =
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false (anySub d l t c g) (Nat.beq (Nat.lor c (cov d l t)) l))
          true
          (st (Nat.lor c (sp d l w.s)) fun c' => anySub d l t c' (fun r => g (w :: r))) := fun _ => rfl
    rw [step, st_eq]
    refine b_or_family (ih fun r hr => hf (w :: r) hr) (b_and_family _ (ih hf)) (fun a ha => ?_)
    have h := hall a ha
    rw [step, st_eq] at h
    exact h

structure CtxD where
  l : ℕ
  m : ℕ
  g : ℕ
  B : ℕ
  p : ℕ
  v : List W

def wBeq (x y : W) : Bool :=
  Nat.beq x.s y.s && Nat.beq x.a y.a && Nat.beq x.b y.b && Nat.beq x.c y.c && Nat.beq x.r y.r

private lemma wBeq_eq {x y : W} (h : wBeq x y = true) : x = y := by
  cases x; cases y
  simp only [wBeq, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

def listWBeq : List W → List W → Bool
  | [], [] => true
  | x :: xs, y :: ys => wBeq x y && listWBeq xs ys
  | _, _ => false

private lemma listWBeq_eq : ∀ {xs ys : List W}, listWBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [listWBeq, Bool.and_eq_true] at h
    rw [wBeq_eq h.1, listWBeq_eq h.2]

def ctxBeq (a b : CtxD) : Bool :=
  Nat.beq a.l b.l && Nat.beq a.m b.m && Nat.beq a.g b.g && Nat.beq a.B b.B && Nat.beq a.p b.p && listWBeq a.v b.v

lemma ctxBeq_eq {a b : CtxD} (h : ctxBeq a b = true) : a = b := by
  cases a; cases b
  simp only [ctxBeq, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hv⟩
  rw [listWBeq_eq hv]

def mkCtxD0 (E Q : List (ℕ × ℕ)) (Z K : ℕ) : CtxD :=
  ⟨lz Z, mz Z, pL (Q.map fun _ => 16), pL (Q.map fun e => 16 + (K - e.2)), pwr E Z, avl (PZ Q) (mz Z) (rawL E)⟩

noncomputable def chk0FastD (d : CtxD) (K t H ph : ℕ) : Bool :=
  anySub (pos t) d.l d.v 0 (fun r => startv0Fast d.l d.m d.g d.B K t d.p H ph r)

lemma chk0_of_chk0FastD {d : CtxD} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (hd : ctxBeq d (mkCtxD0 E Q Z K) = true) (h : chk0FastD d K t H ph = false) :
    chk E Q Z K t H ph = false := by
  rw [← chk0Fast_eq]
  rw [ctxBeq_eq hd] at h
  unfold chk0FastD mkCtxD0 at h
  unfold chk0Fast
  simpa only [frc_eq, st_eq] using h

namespace BinarySearch
noncomputable section fastbs2

def mvFast (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          nodeFast (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (nodeFast (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (nodeFast (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length

def lookFast (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mvFast ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel

def look1Fast (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mvFast (lookFast l m g K) l m g k t z v y) true
        (nodeFast (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel

def mv2Fast (H2 : Nat) (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          nodeFast (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQC H2 q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (nodeFast (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsPC H2 q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (nodeFast (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v (pairsCN H2))) v.length

def step2Fast (l m g K H2 K0 k1 t z1 : Nat) (v1 : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) l (Nat.sub (Nat.succ k1) t) v1 (fun y1 =>
      Bool.rec (motive := fun _ => Bool)
        (mv2Fast H2 (lookFast l m g K) l m g k1 t z1 v1 y1)
        true
        (nodeFast (look1Fast l m g K K0 (Nat.sub k1 1) t) (pos t) l m g (Nat.sub (Nat.sub k1 t) y1) v1.length z1 v1
          (fun h xs => pairsC H2 h (fs xs)))))
    true (Nat.ble v1.length 1)

def topCFast (l m g K H ph k t z : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mvFast (lookFast l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeFast (look1Fast l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)

def topC2Fast (l m g K H ph d1 H2 k t z : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv2Fast H2 (lookFast l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeFastD d1 (step2Fast l m g K H2 (Nat.sub K 1) (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)

def startvFast (l m g B K t p H ph : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topCFast l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

def startv2Fast (l m g B K t p H ph d1 H2 : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC2Fast l m g K H ph d1 H2 K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

def chkFast (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startvFast l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)

def chk2 (E Q : List (ℕ × ℕ)) (Z K t H ph d1 H2 : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv2Fast l m g B K t p H ph d1 H2 r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)

def mkCtxD (E Q : List (ℕ × ℕ)) (Z K t : ℕ) : CtxD :=
  ⟨lz Z, mz Z, pL (Q.map fun _ => 16), pL (Q.map fun e => 16 + (K - t - e.2)), pwr E Z, avl (PZ Q) (mz Z) (rawL E)⟩

def chkFastD (d : CtxD) (K t H ph : ℕ) : Bool :=
  anySub (pos t) d.l d.v 0 (fun r => startvFast d.l d.m d.g d.B K t d.p H ph r)

def chk2D (d : CtxD) (K t H ph d1 H2 : ℕ) : Bool :=
  anySub (pos t) d.l d.v 0 (fun r => startv2Fast d.l d.m d.g d.B K t d.p H ph d1 H2 r)

end fastbs2

lemma mvFast_eq (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) :
    mvFast F l m g k t z v y = mv F l m g k t z v y := by
  unfold mvFast mv
  simp only [nodeFast_eq]

private lemma lookFast_succ (l m g fuel k t z : ℕ) (v : List W) :
    lookFast l m g (fuel + 1) k t z v =
      Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mvFast (lookFast l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) := rfl

private lemma look_succ (l m g fuel k t z : ℕ) (v : List W) :
    look l m g (fuel + 1) k t z v =
      Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) := rfl

lemma lookFast_eq (l m g fuel : ℕ) : lookFast l m g fuel = look l m g fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext k t z v
    rw [lookFast_succ, look_succ]
    have hfn : (fun y => mvFast (lookFast l m g fuel) l m g k t z v y) =
        (fun y => mv (look l m g fuel) l m g k t z v y) := by
      funext y; rw [ih, mvFast_eq]
    rw [hfn]

private lemma look1Fast_succ (l m g K fuel k t z : ℕ) (v : List W) :
    look1Fast l m g K (fuel + 1) k t z v =
      Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
        Bool.rec (motive := fun _ => Bool) (mvFast (lookFast l m g K) l m g k t z v y) true
          (nodeFast (look1Fast l m g K fuel (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1) := rfl

private lemma look1_succ (l m g K fuel k t z : ℕ) (v : List W) :
    look1 l m g K (fuel + 1) k t z v =
      Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
        Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
          (node (look1 l m g K fuel (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1) := rfl

lemma look1Fast_eq (l m g K fuel : ℕ) : look1Fast l m g K fuel = look1 l m g K fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext k t z v
    rw [look1Fast_succ, look1_succ]
    have hfn : (fun y => Bool.rec (motive := fun _ => Bool) (mvFast (lookFast l m g K) l m g k t z v y) true
          (nodeFast (look1Fast l m g K fuel (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS)) =
        (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
          (node (look1 l m g K fuel (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS)) := by
      funext y; rw [ih, lookFast_eq, mvFast_eq, nodeFast_eq]
    rw [hfn]

lemma chkFast_eq (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    chkFast E Q Z K t H ph = chk E Q Z K t H ph := by
  unfold chkFast chk startvFast startv topCFast topC
  simp only [mvFast_eq, lookFast_eq, look1Fast_eq, nodeFast_eq]

private lemma nots_family {α : Type} {L : List α}
    {F : α → ℕ → ℕ → List W → Bool} {f : ℕ → ℕ → List W → Bool}
    (hf : ∀ s z r, (∀ p ∈ L, F p s z r = false) → f s z r = false)
    {m g e n z q : ℕ} {v r : List W}
    (hall : ∀ p ∈ L, nots (F p) m g e n z q v r = false) :
    nots f m g e n z q v r = false := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have step : ∀ (G : ℕ → ℕ → List W → Bool), nots G m g e n z q v (a :: r) =
        Bool.rec (motive := fun _ => Bool) (nots G m g e n z q v r) true
          (Bool.rec (motive := fun _ => Bool)
            (st (Nat.xor a.s m) (fun s => st z (fun z' => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v' =>
              Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) false (child (G s) g (fun h => h v') (Nat.sub z' a.c)) (Nat.ble (Nat.succ n) e))
                true
                (Bool.rec (motive := fun _ => Bool) false (child (G s) g (rm a.s a.s v') z') (Nat.ble n e))))))
            false (Nat.beq (Nat.succ a.s) q)) := fun _ => rfl
    rw [step]
    refine b_or_family (fun ha => ?_) ih (fun p hp => by have h := hall p hp; rwa [step] at h)
    refine b_ite_family (Nat.beq (Nat.succ a.s) q) (fun ha' => ?_) (fun _ => rfl) ha
    simp only [st_eq] at ha' ⊢
    rcases ins_det ⟨Nat.xor a.s m, a.b, a.a, a.c, 0⟩ v with h0 | ⟨v', hv'⟩
    · exact h0 _
    · rw [hv']
      refine b_or_family
        (b_and_family (Nat.ble n e) (child_family (hf (Nat.xor a.s m)) (Or.inr (rm_det a.s a.s v'))))
        (b_and_family (Nat.ble (Nat.succ n) e) (child_family (hf (Nat.xor a.s m)) (Or.inr ⟨v', fun _ => rfl⟩)))
        (fun p hp => by have h := ha' p hp; rwa [hv'] at h)

private lemma mv2_to_mv {M2 : List ℕ} (hM2 : mFullN M2 = true)
    {F : ℕ → ℕ → ℕ → List W → Bool} {l m g k t z : ℕ} {v : List W} {y : ℕ}
    (hall : ∀ H2 ∈ M2, mv2Fast H2 F l m g k t z v y = false) :
    mvFast F l m g k t z v y = false := by
  have hp := fun H2 hH => b_or_false (hall H2 hH)
  unfold mvFast
  dsimp only
  have hnd : nodeFast (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsN = false := by
    have hps : ∀ H2 ∈ M2,
        Bool.rec (motive := fun _ => Bool)
          (pairsCN H2 (pairF0 (F (Nat.sub k 1) t) m g (Nat.sub (Nat.sub k t) y) v.length.pred z v) (mkX (pos t) l (wst (pos t) l v) v))
          (Bool.rec (motive := fun _ => Bool)
            (pairsCN H2 (pairF1 (F (Nat.sub k 1) t) m g (Nat.sub (Nat.sub k t) y) v.length.pred z v) (mkX (pos t) l (wst (pos t) l v) v))
            (pairsCN H2 (pairF2 (F (Nat.sub k 1) t) m g (Nat.sub (Nat.sub k t) y) v.length.pred z v) (mkX (pos t) l (wst (pos t) l v) v))
            (Nat.ble v.length.succ (Nat.sub (Nat.sub k t) y)))
          (Nat.ble v.length (Nat.sub (Nat.sub k t) y)) = false := fun H2 hH => (hp H2 hH).1
    unfold nodeFast
    dsimp only
    exact b_ite_family (Nat.ble v.length (Nat.sub (Nat.sub k t) y))
      (pairsN_of_mFullN hM2)
      (b_ite_family (Nat.ble v.length.succ (Nat.sub (Nat.sub k t) y))
        (pairsN_of_mFullN hM2)
        (pairsN_of_mFullN hM2))
      hps
  have hnt : prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          nodeFast (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (nodeFast (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) v.length z 0 v v) = false := by
    refine prd_family (fun s hs => ?_) (fun H2 hH => (hp H2 hH).2)
    refine nots_family (fun q z1 v1 hq1 => ?_) hs
    refine cv_family (fun hcv1 => ?_) hq1
    rcases tst_dichotomy (pos s) l (Nat.sub k s) v1 with h0 | ⟨y1, hy1⟩
    · exact h0 _
    · rw [hy1]
      have hy1_all : ∀ H2 ∈ M2,
          nodeFast (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y1) v1.length z1 v1 (pairsPC H2 q) = false ∧
          prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
              nodeFast (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQC H2 q q'))))
              m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y1) v1.length z1 (Nat.succ q) v1 v1) = false := by
        intro H2 hH
        have h := hcv1 H2 hH
        rw [hy1] at h
        exact b_or_false h
      have hndP : nodeFast (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y1) v1.length z1 v1 (pairsP q) = false := by
        unfold nodeFast
        dsimp only
        exact b_ite_family (Nat.ble v1.length (Nat.sub (Nat.sub (Nat.sub k 1) s) y1))
          (pairsP_of_mFullN hM2)
          (b_ite_family (Nat.ble v1.length.succ (Nat.sub (Nat.sub (Nat.sub k 1) s) y1))
            (pairsP_of_mFullN hM2)
            (pairsP_of_mFullN hM2))
          (fun H2 hH => (hy1_all H2 hH).1)
      have hndQ : prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          nodeFast (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y1) v1.length z1 (Nat.succ q) v1 v1) = false := by
        refine prd_family (fun s2 hs2 => ?_) (fun H2 hH => (hy1_all H2 hH).2)
        refine nots_family (fun q' z2 v2 hq2 => ?_) hs2
        refine cv_family (fun hcv2 => ?_) hq2
        rcases tst_dichotomy (pos s2) l (Nat.sub (Nat.sub k 1) s2) v2 with h02 | ⟨y2, hy2⟩
        · exact h02 _
        · rw [hy2]
          unfold nodeFast
          dsimp only
          exact b_ite_family (Nat.ble v2.length (Nat.sub (Nat.sub (Nat.sub k 2) s2) y2))
            (pairsQ_of_mFullN hM2)
            (b_ite_family (Nat.ble v2.length.succ (Nat.sub (Nat.sub (Nat.sub k 2) s2) y2))
              (pairsQ_of_mFullN hM2)
              (pairsQ_of_mFullN hM2))
            (fun H2 hH => by have h := hcv2 H2 hH; rwa [hy2] at h)
      rw [hndP, hndQ]
  rw [hnd, hnt]

private lemma step2_to_look1 {l m g K K0 k1 t z1 : ℕ} {v1 : List W} {M2 : List ℕ}
    (hM2 : mFullN M2 = true)
    (hall : ∀ H2 ∈ M2, step2Fast l m g K H2 K0 k1 t z1 v1 = false) :
    look1Fast l m g K (K0 + 1) k1 t z1 v1 = false := by
  have hM := hM2
  simp only [mFullN, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨H0, hH0, _⟩ := hM 0 (by decide)
  rw [look1Fast_succ]
  unfold step2Fast at hall
  refine b_ite_family (Nat.ble v1.length 1) (fun hall' => ?_) (fun hall' => hall' H0 hH0) hall
  rcases tst_dichotomy (pos t) l (Nat.sub (Nat.succ k1) t) v1 with h0 | ⟨y1, hy1⟩
  · exact h0 _
  · rw [hy1]
    have hy_all : ∀ H2 ∈ M2,
        nodeFast (look1Fast l m g K K0 (Nat.sub k1 1) t) (pos t) l m g (Nat.sub (Nat.sub k1 t) y1) v1.length z1 v1 (fun h xs => pairsC H2 h (fs xs)) = false ∧
        mv2Fast H2 (lookFast l m g K) l m g k1 t z1 v1 y1 = false := by
      intro H2 hH
      have h := hall' H2 hH
      rw [hy1] at h
      exact b_or_false h
    have hmv : mvFast (lookFast l m g K) l m g k1 t z1 v1 y1 = false :=
      mv2_to_mv hM2 fun H2 hH => (hy_all H2 hH).2
    have hnd : nodeFast (look1Fast l m g K K0 (Nat.sub k1 1) t) (pos t) l m g (Nat.sub (Nat.sub k1 t) y1) v1.length z1 v1 pairsS = false := by
      have hps : ∀ H2 ∈ M2,
          Bool.rec (motive := fun _ => Bool)
            (pairsC H2 (pairF0 (look1Fast l m g K K0 (Nat.sub k1 1) t) m g (Nat.sub (Nat.sub k1 t) y1) v1.length.pred z1 v1) (fs (mkX (pos t) l (wst (pos t) l v1) v1)))
            (Bool.rec (motive := fun _ => Bool)
              (pairsC H2 (pairF1 (look1Fast l m g K K0 (Nat.sub k1 1) t) m g (Nat.sub (Nat.sub k1 t) y1) v1.length.pred z1 v1) (fs (mkX (pos t) l (wst (pos t) l v1) v1)))
              (pairsC H2 (pairF2 (look1Fast l m g K K0 (Nat.sub k1 1) t) m g (Nat.sub (Nat.sub k1 t) y1) v1.length.pred z1 v1) (fs (mkX (pos t) l (wst (pos t) l v1) v1)))
              (Nat.ble v1.length.succ (Nat.sub (Nat.sub k1 t) y1)))
            (Nat.ble v1.length (Nat.sub (Nat.sub k1 t) y1)) = false := fun H2 hH => (hy_all H2 hH).1
      unfold nodeFast
      dsimp only [pairsS]
      exact b_ite_family (Nat.ble v1.length (Nat.sub (Nat.sub k1 t) y1))
        (pairs_of_mFullN hM2)
        (b_ite_family (Nat.ble v1.length.succ (Nat.sub (Nat.sub k1 t) y1))
          (pairs_of_mFullN hM2)
          (pairs_of_mFullN hM2))
        hps
    rw [hnd, hmv]

private lemma chkFastD_of_chk2D_core {d : CtxD} {K0 t H ph : ℕ} {D M2 : List ℕ}
    (hD : D = [2] ∨ D = [0, 1]) (hM2 : mFullN M2 = true)
    (hall : ∀ d1 ∈ D, ∀ H2 ∈ M2, chk2D d (K0 + 1) t H ph d1 H2 = false) :
    chkFastD d (K0 + 1) t H ph = false := by
  have hM := hM2
  simp only [mFullN, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨H0, hH0, _⟩ := hM 0 (by decide)
  let DP : List (ℕ × ℕ) := D.flatMap (fun d1 => M2.map (fun H2 => (d1, H2)))
  have hmemDP : ∀ d1 ∈ D, ∀ H2 ∈ M2, (d1, H2) ∈ DP := by
    intro d1 hd1 H2 hH
    simp only [DP, List.mem_flatMap, List.mem_map]
    exact ⟨d1, hd1, H2, hH, rfl⟩
  have hd_step : ∀ (l m g B p : ℕ) (r : List W),
      (∀ dq ∈ DP, startv2Fast l m g B (K0 + 1) t p H ph dq.1 dq.2 r = false) →
      startvFast l m g B (K0 + 1) t p H ph r = false := by
    intro l m g B p r hr
    unfold startv2Fast at hr
    unfold startvFast
    refine b_and_family (hasP p r) (b_and_family (Nat.ble r.length (Nat.sub (Nat.succ (K0 + 1)) t)) (fun hr' => ?_)) hr
    have hch_d : ∀ d1 ∈ D, child (fun z r' =>
        Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ (K0 + 1)) t) r' (fun y =>
          Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mvFast (lookFast l m g (K0 + 1)) l m g (K0 + 1) t z r' y) (Nat.beq ph 1)) true
            (nodeFastD d1 (look1Fast l m g (K0 + 1) (K0 + 1) (Nat.sub (K0 + 1) 1) t) (pos t) l m g (Nat.sub (Nat.sub (K0 + 1) t) y) r'.length z r' (fun h xs => pairsC H h (fs xs)))))
          true (Nat.ble r'.length 1)) g (fun h => h r) (Nat.sub B (sumc r)) = false := by
      intro d1 hd1
      refine child_family (L := M2) (fun z r' hq => ?_) (Or.inr ⟨r, fun _ => rfl⟩) (fun H2 hH => hr' (d1, H2) (hmemDP d1 hd1 H2 hH))
      unfold topC2Fast at hq
      refine b_ite_family (Nat.ble r'.length 1) (fun hq' => ?_) (fun hq' => hq' H0 hH0) hq
      rcases tst_dichotomy (pos t) l (Nat.sub (Nat.succ (K0 + 1)) t) r' with h0 | ⟨y, hy⟩
      · exact h0 _
      · rw [hy]
        have hsub : Nat.sub (K0 + 1) 1 = K0 := Nat.add_sub_cancel K0 1
        have hy_q : ∀ H2 ∈ M2,
            nodeFastD d1 (step2Fast l m g (K0 + 1) H2 K0 K0 t) (pos t) l m g (Nat.sub (Nat.sub (K0 + 1) t) y) r'.length z r' (fun h xs => pairsC H h (fs xs)) = false ∧
            Bool.rec (motive := fun _ => Bool) false (mv2Fast H2 (lookFast l m g (K0 + 1)) l m g (K0 + 1) t z r' y) (Nat.beq ph 1) = false := by
          intro H2 hH
          have h := hq' H2 hH
          rw [hy, hsub] at h
          exact b_or_false h
        rw [hsub]
        have hnd : nodeFastD d1 (look1Fast l m g (K0 + 1) (K0 + 1) K0 t) (pos t) l m g (Nat.sub (Nat.sub (K0 + 1) t) y) r'.length z r' (fun h xs => pairsC H h (fs xs)) = false :=
          nodeFastD_family (fun _ _ hstep => step2_to_look1 hM2 hstep) (fun H2 hH => (hy_q H2 hH).1)
        have hmv1 : Bool.rec (motive := fun _ => Bool) false (mvFast (lookFast l m g (K0 + 1)) l m g (K0 + 1) t z r' y) (Nat.beq ph 1) = false :=
          b_and_family (Nat.beq ph 1) (mv2_to_mv hM2) (fun H2 hH => (hy_q H2 hH).2)
        rw [hnd, hmv1]
    rcases hD with rfl | rfl
    · exact hch_d 2 (by simp)
    · have hc0 := hch_d 0 (by simp)
      have hc1 := hch_d 1 (by simp)
      unfold child at hc0 hc1 ⊢
      unfold topCFast
      cases hzg : Nat.beq (Nat.land (Nat.sub B (sumc r)) g) g
      · rfl
      · rw [hzg] at hc0 hc1
        simp only [st_eq] at hc0 hc1 ⊢
        cases hbl : Nat.ble r.length 1
        · rw [hbl] at hc0 hc1
          rcases tst_dichotomy (pos t) l (Nat.sub (Nat.succ (K0 + 1)) t) r with h0 | ⟨y, hy⟩
          · exact h0 _
          · rw [hy] at hc0 hc1 ⊢
            obtain ⟨n0, m0⟩ := b_or_false hc0
            obtain ⟨n1, _⟩ := b_or_false hc1
            rw [nodeFastD_split n0 n1, m0]
        · rw [hbl] at hc0
          exact hc0
  unfold chk2D at hall
  unfold chkFastD
  refine anySub_family (L := DP) (fun r hr => hd_step _ _ _ _ _ r hr) (fun dq hdq => ?_)
  simp only [DP, List.mem_flatMap, List.mem_map] at hdq
  obtain ⟨d1, hd1, H2, hH, rfl⟩ := hdq
  exact hall d1 hd1 H2 hH

lemma chk_of_chkFastD {d : CtxD} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (hd : ctxBeq d (mkCtxD E Q Z K t) = true) (h : chkFastD d K t H ph = false) :
    chk E Q Z K t H ph = false := by
  rw [← chkFast_eq]
  rw [ctxBeq_eq hd] at h
  unfold chkFastD mkCtxD at h
  unfold chkFast
  simpa only [frc_eq, st_eq] using h

lemma chk_of_chk2D {d : CtxD} {E Q : List (ℕ × ℕ)} {Z K0 t H ph : ℕ} {D M2 : List ℕ}
    (hd : ctxBeq d (mkCtxD E Q Z (K0 + 1) t) = true)
    (hD : D = [2] ∨ D = [0, 1]) (hM2 : mFullN M2 = true)
    (hall : ∀ d1 ∈ D, ∀ H2 ∈ M2, chk2D d (K0 + 1) t H ph d1 H2 = false) :
    chk E Q Z (K0 + 1) t H ph = false :=
  chk_of_chkFastD hd (chkFastD_of_chk2D_core hD hM2 hall)

lemma chk_of_chk2 {E Q : List (ℕ × ℕ)} {Z K0 t H ph : ℕ} {D M2 : List ℕ}
    (hD : D = [2] ∨ D = [0, 1]) (hM2 : mFullN M2 = true)
    (hall : ∀ d1 ∈ D, ∀ H2 ∈ M2, chk2 E Q Z (K0 + 1) t H ph d1 H2 = false) :
    chk E Q Z (K0 + 1) t H ph = false := by
  rw [← chkFast_eq]
  have hall' : ∀ d1 ∈ D, ∀ H2 ∈ M2, chk2D (mkCtxD E Q Z (K0 + 1) t) (K0 + 1) t H ph d1 H2 = false := by
    intro d1 hd1 H2 hH
    have h := hall d1 hd1 H2 hH
    unfold chk2 at h
    unfold chk2D mkCtxD
    simpa only [frc_eq, st_eq] using h
  have hfast := chkFastD_of_chk2D_core hD hM2 hall'
  unfold chkFastD mkCtxD at hfast
  unfold chkFast
  simpa only [frc_eq, st_eq] using hfast

end BinarySearch

abbrev Entry := ℕ × ℕ
def gradeE (E : List Entry) (z b t : ℕ) : Prop :=
  ∀ q u, u ≤ t → q < b+u → ¬ Steps (mz z) (tz z) q u (C (mz z) (WZ E z))
def mapBits (is : List ℕ) (w : ℕ) : ℕ :=
  is.foldr (fun i r => Nat.bit (w.testBit i) r) 0
lemma mapBits_and (is : List ℕ) (a b : ℕ) : mapBits is (a &&& b) = mapBits is a &&& mapBits is b := by
  induction is with
  | nil => simp [mapBits]
  | cons i is ih =>
    simp only [mapBits, List.foldr_cons, Nat.land_bit, Nat.testBit_and] at ih ⊢
    rw [ih]
lemma mapBits_or (is : List ℕ) (a b : ℕ) : mapBits is (a ||| b) = mapBits is a ||| mapBits is b := by
  induction is with
  | nil => simp [mapBits]
  | cons i is ih =>
    simp only [mapBits, List.foldr_cons, Nat.lor_bit, Nat.testBit_or] at ih ⊢
    rw [ih]
lemma mapBits_xor (is : List ℕ) (a b : ℕ) : mapBits is (a ^^^ b) = mapBits is a ^^^ mapBits is b := by
  induction is with
  | nil => simp [mapBits]
  | cons i is ih =>
    simp only [mapBits, List.foldr_cons, Nat.xor_bit, Nat.testBit_xor] at ih ⊢
    rw [ih]
lemma mapBits_zero (is : List ℕ) : mapBits is 0 = 0 := by
  induction is with
  | nil => simp [mapBits]
  | cons i is ih =>
    simp only [mapBits,List.foldr_cons,Nat.zero_testBit,Nat.bit_false] at ih ⊢
    omega
lemma mapBits_op (is : List ℕ) (d : Bool) (a b : ℕ) : mapBits is (op d a b) = op d (mapBits is a) (mapBits is b) := by
  cases d
  · exact mapBits_and is a b
  · exact mapBits_or is a b
lemma transferSteps {m T q u S} (is : List ℕ) (h : Steps m T q u S) :
    ∀ {U : Set ℕ}, (∀ w ∈ S, mapBits is w ∈ U) → Steps (mapBits is m) (mapBits is T) q u U := by
  induction h with
  | done ht => intro U sub; exact .done (sub _ ht)
  | @un q u S a ha _ ih =>
    intro U sub
    apply Steps.un (sub _ ha) (ih ?_)
    rintro x (rfl|hx)
    · exact Or.inl (mapBits_xor is a m)
    · exact Or.inr (sub _ hx)
  | @bi q u S d a b ha hb _ ih =>
    intro U sub
    apply Steps.bi (d := d) (sub _ ha) (sub _ hb) (ih ?_)
    rintro x (rfl|hx)
    · exact Or.inl (mapBits_op is d a b)
    · exact Or.inr (sub _ hx)
def transferOK (is : List ℕ) (W W' : List ℕ) (z z' : ℕ) : Bool :=
  mapBits is (mz z) == mz z' && mapBits is (tz z) == tz z' &&
    W.all (fun w => W'.contains (mapBits is w))
def projectedWires (E : List Entry) (z : ℕ) := (rawL E).map (fun w => w &&& mz z)
lemma wires_ok {x E z} : x ∈ projectedWires E z ↔ x ∈ WZ E z := by
  simp only [projectedWires,List.mem_map,WZ,Set.mem_ofPred_eq]
  constructor <;> rintro ⟨w,hw,eq⟩ <;> exact ⟨w,hw,eq.symm⟩
lemma transportGrade {is z z' E E' b t}
    (ok : transferOK is (projectedWires E z) (projectedWires E' z') z z' = true)
    (known : gradeE E' z' b t) : gradeE E z b t := by
  simp only [transferOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at ok
  intro q u hu hq st
  have projected := transferSteps is st (U := C (mz z') (WZ E' z')) (by
    rintro w (hw | hw)
    · exact Or.inl (wires_ok.mp (ok.2 _ (wires_ok.mpr hw)))
    · rcases hw with rfl | (rfl : w = mz z)
      · exact Or.inr (by simp [mapBits_zero])
      · exact Or.inr (by simp [ok.1.1]))
  rw [ok.1.1,ok.1.2] at projected
  exact known q u hu hq projected
lemma transferSol {m T q S} (is : List ℕ) (h : Sol Z0 m T q S) :
    ∀ {U : Set ℕ}, (∀ w ∈ S, mapBits is w ∈ U) → Sol Z0 (mapBits is m) (mapBits is T) q U := by
  induction h with
  | done ht => intro U sub; exact .done (sub _ ht)
  | @un q S a ha _ ih =>
    intro U sub
    refine .un (sub _ ha) (ih ?_)
    rintro x (rfl|hx)
    · exact Or.inl (mapBits_xor is a m)
    · exact Or.inr (sub _ hx)
  | @bi q S d a b ha hb _ _ ih =>
    intro U sub
    refine .bi (d := d) (sub _ ha) (sub _ hb) (al0 _ _ _) (ih ?_)
    rintro x (rfl|hx)
    · exact Or.inl (mapBits_op is d a b)
    · exact Or.inr (sub _ hx)
lemma transportFloor {is z z' E E' b}
    (ok : transferOK is (projectedWires E z) (projectedWires E' z') z z' = true)
    (known : Imp E' z' b) : Imp E z b := by
  simp only [transferOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at ok
  intro q hq st
  have projected := transferSol is st (U := C (mz z') (WZ E' z')) (by
    rintro w (hw | hw)
    · exact Or.inl (wires_ok.mp (ok.2 _ (wires_ok.mpr hw)))
    · rcases hw with rfl | (rfl : w = mz z)
      · exact Or.inr (by simp [mapBits_zero])
      · exact Or.inr (by simp [ok.1.1]))
  rw [ok.1.1,ok.1.2] at projected
  exact known q hq projected


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mz0_lt : mz 0 < 2 ^ (2 * NN) := by decide +kernel

lemma map_range_getD (f : ℕ → ℕ) {k : ℕ} (hk : k < 2 * NN) :
    ((List.range (2 * NN)).map f).getD k 0 = f k := by
  have hk' : k < ((List.range (2 * NN)).map f).length := by simp [hk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
  simp

lemma mapBits_testBit (is : List ℕ) (w : ℕ) : ∀ k, (mapBits is w).testBit k = if k < is.length then w.testBit (is.getD k 0) else false := by
  induction is with
  | nil => intro k; simp [mapBits]
  | cons i is ih =>
    intro k
    cases k with
    | zero => simp [mapBits]
    | succ k =>
      simp only [mapBits, List.foldr_cons, Nat.testBit_bit_succ, List.length_cons, Nat.succ_lt_succ_iff, List.getD_cons_succ]
      exact ih k

lemma mapBits_left_inv {sF invF : ℕ → ℕ}
    (hinv : (List.range (2 * NN)).all (fun i => Nat.beq (sF (invF i)) i) = true)
    (hlt : (List.range (2 * NN)).all (fun i => Nat.ble (Nat.succ (invF i)) (2 * NN)) = true)
    {x : ℕ} (hx : x &&& mz 0 = x) :
    mapBits ((List.range (2 * NN)).map invF) (mapBits ((List.range (2 * NN)).map sF) x) = x := by
  have hinv' := List.all_eq_true.1 hinv
  have hlt' := List.all_eq_true.1 hlt
  apply Nat.eq_of_testBit_eq; intro k
  rw [mapBits_testBit, List.length_map, List.length_range]
  by_cases hk : k < 2 * NN
  · rw [if_pos hk, map_range_getD invF hk, mapBits_testBit, List.length_map, List.length_range]
    have hj : invF k < 2 * NN := by
      have := Nat.le_of_ble_eq_true (hlt' k (List.mem_range.2 hk)); omega
    rw [if_pos hj, map_range_getD sF hj]
    rw [Nat.eq_of_beq_eq_true (hinv' k (List.mem_range.2 hk))]
  · rw [if_neg hk]
    have hxlt : x < 2 ^ (2 * NN) := by
      have hle : x ≤ mz 0 := by rw [← hx]; exact Nat.and_le_right
      exact lt_of_le_of_lt hle mz0_lt
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by omega) (by omega)))).symm

lemma mapBits_inj_of_left_inv {sF invF : ℕ → ℕ}
    (hinv : (List.range (2 * NN)).all (fun i => Nat.beq (sF (invF i)) i) = true)
    (hlt : (List.range (2 * NN)).all (fun i => Nat.ble (Nat.succ (invF i)) (2 * NN)) = true) :
    ∀ x y, x &&& mz 0 = x → y &&& mz 0 = y →
      mapBits ((List.range (2 * NN)).map sF) x = mapBits ((List.range (2 * NN)).map sF) y → x = y := by
  intro x y hx hy he
  rw [← mapBits_left_inv hinv hlt hx, ← mapBits_left_inv hinv hlt hy, he]

lemma transferLive_aut {s : List ℕ}
    (hok : transferOK s (projectedWires [] 0) (projectedWires [] 0) 0 0 = true)
    (hinj : ∀ x y, x &&& mz 0 = x → y &&& mz 0 = y → mapBits s x = mapBits s y → x = y)
    {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 (mz 0) (tz 0) k t S)
    (hbd : ∀ x ∈ S, x &&& mz 0 = x) : Live Z0 (mz 0) (tz 0) k t (S.image (mapBits s)) := by
  simp only [transferOK, Bool.and_eq_true, beq_iff_eq] at hok
  have hm := hok.1.1
  have ht := hok.1.2
  induction hl with
  | stop =>
    simpa [ht] using (Live.stop (R := Z0) (m := mz 0) (T := tz 0))
  | @un k t a U hl ih =>
    have ha : a &&& mz 0 = a := hbd a (by simp)
    have hU : ∀ x ∈ insert (a ^^^ mz 0) U, x &&& mz 0 = x := by
      intro x hx; simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun n => n.testBit i) ha
        simp only [Nat.testBit_and, Nat.testBit_xor] at this ⊢
        cases hmi : (mz 0).testBit i <;> simp_all
      · exact hbd x (by simp [hx])
    have hih := ih hU
    rw [Finset.image_insert, mapBits_xor, hm] at hih
    rw [Finset.image_insert]
    exact .un hih
  | @bi k t d a b U hab _ hl ih =>
    have ha : a &&& mz 0 = a := hbd a (by simp)
    have hb : b &&& mz 0 = b := hbd b (by simp)
    have hU : ∀ x ∈ insert (op d a b) U, x &&& mz 0 = x := by
      intro x hx; simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rw [← ha, ← hb]
        cases d <;> simp only [op, Bool.cond_false, Bool.cond_true]
        · apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]; cases (mz 0).testBit i <;> simp
        · apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_or]; cases (mz 0).testBit i <;> simp
      · exact hbd x (by simp [hx])
    have hih := ih hU
    rw [Finset.image_insert, mapBits_op] at hih
    rw [Finset.image_insert, Finset.image_insert]
    have hne : mapBits s a ≠ mapBits s b := fun e => hab (hinj a b ha hb e)
    exact .bi hne (al0 _ _ _) hih

def mFullGroup (syms : List (List ℕ)) (W : List ℕ) (M : List (ℕ × ℕ)) : Bool :=
  W.all (fun a => W.all (fun b => Nat.beq a b ||
    M.any (fun p => hb p.1 ((a + b) % MM)) ||
    syms.any (fun s => M.any (fun p => hb p.1 ((mapBits s a + mapBits s b) % MM))))) &&
  M.any (fun p => Nat.beq p.2 1)

namespace BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejectMinimumGroup {Q : List (ℕ × ℕ)} {L k t : ℕ} {S : Finset ℕ}
    {syms : List (List ℕ)}
    (hsyms : ∀ s ∈ syms, transferOK s (projectedWires [] 0) (projectedWires [] 0) 0 0 = true ∧
      ∀ x y, x &&& mz 0 = x → y &&& mz 0 = y → mapBits s x = mapBits s y → x = y)
    (hp : pOk 0 Q = true) (hL : L ≤ 16) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1)))
    (hSW : (S : Set ℕ) ⊆ WZ [] 0)
    (hl : Live Z0 (mz 0) (tz 0) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0)))
    (M : List (ℕ × ℕ)) (hMf : mFullGroup syms (projectedWires [] 0) M = true)
    (hchk : ∀ p ∈ M, chk [] Q 0 (L-1) t p.1 p.2 = false) : False := by
  classical
  simp only [mFullGroup, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at hMf
  obtain ⟨hM1, p0, hp0, hp1⟩ := hMf
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0',hp1'⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz 0 &&& mz 0 = tz 0 := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz 0 = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he; obtain ⟨⟨a, b⟩, c⟩ := hp2 e he; exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have rejectOne : ∀ (S0 : Finset ℕ), (S0 : Set ℕ) ⊆ WZ [] 0 → Live Z0 (mz 0) (tz 0) k t S0 →
      (Live (RZ [] 0) (mz 0) (tz 0) k t S0 ∨
        ∃ k0 d a b S1, k = k0 + 1 ∧ RZ [] 0 a ≠ 0 ∧ RZ [] 0 b ≠ 0 ∧
          Bi Z0 d a b S0 S1 ∧ Live Z0 (mz 0) (tz 0) k0 t S1 ∧ ∃ p ∈ M, hb p.1 ((a + b) % MM) = true) → False := by
    intro S0 hSW0 hl0 hcase
    have hm : Min Z0 (mz 0) (tz 0) k t S0 := ⟨hl0, fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW0))⟩
    have hmW : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) ({x | RZ [] 0 x ≠ 0} ∪ (S0 : Set ℕ))) := by
      intro q hq hs; rw [RZ_set] at hs
      refine lower q hq (hs.mono le_rfl ?_)
      rintro x ((hx | hx) | hx)
      · exact Or.inl hx
      · exact Or.inl (hSW0 hx)
      · exact Or.inr hx
    have hbd : ∀ x ∈ S0, x &&& mz 0 = x := by intro x hx; obtain ⟨w,_,rfl⟩ := hSW0 hx; rw [Nat.and_assoc,Nat.and_self]
    obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0') (nb hp1') hbd
    have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
        ¬ Steps (mz e.1) (tz 0 &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S0)) := by
      intro e he q u hu hq hs
      have h3 := (hproj e he).1; rw [tz_sub h3] at hs
      exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW0)))
    have htk := hm.size.2
    have hpw : pwr [] 0 = 0 ∨ pwr [] 0 ∈ S0 := Or.inl rfl
    obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz 0) (rawL [])
    set v := (avl (PZ Q) (mz 0) (rawL [])).filter (fun w => decide (w.s ∈ S0)) with hv
    have hsub : v.Sublist (avl (PZ Q) (mz 0) (rawL [])) := List.filter_sublist
    have hnd : (v.map W.s).Nodup := by rw [List.Nodup, List.pairwise_map]; exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
    have hrep : Rep v S0 := by
      refine ⟨hnd, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩; rw [hv, List.mem_filter] at hw; simpa using hw.2
      · intro hx; obtain ⟨w, hw, rfl⟩ := hSW0 hx
        obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
        exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
    have hwok : ∀ w ∈ v, WOk (PZ Q) w := fun w hw => by obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
    have hcod : ∀ w ∈ v, w.r = RZ [] 0 w.s := fun w hw => by
      obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
      have : x &&& mz 0 ∈ WZ [] 0 := ⟨x, hx, rfl⟩
      change 3 = RZ [] 0 (x &&& mz 0); rw [RZ, ite_eq_left this]
    have hgood : ∀ w ∈ v, Good (lz 0) w.s := fun w hw => by obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) 0
    have hPlen : (PZ Q).length = Q.length := by simp [PZ]
    have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
      intro j hj; rw [hPlen] at hj
      simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
    have X : Ctx (PZ Q) (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (tz 0) := by
      refine ⟨fun i hi => lz_lg 0 i hi, fun j hj => ?_, ?_⟩
      · obtain ⟨e1, e2⟩ := hPget j hj; have h3 := hproj _ e2; rw [e1, tz_sub h3.1]; exact h3
      · rw [pL_pk, List.length_map, hPlen]
        refine pk_congr fun j hj => ?_
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    have hcl : Cl (PZ Q) (tz 0) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S0 := by
      intro j hj q u hu hq
      obtain ⟨e1,e2⟩ := hPget j hj
      have memj : j < Q.length := by simpa [PZ] using hj
      have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
      change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
      rw [eqj] at hq; rw [e1]; exact hno _ e2 q u hu (by omega)
    have hle := cnt_le X hrep hwok hcl hm (by omega)
    have hst : StOk (PZ Q) (tz 0) (lz 0) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S0 := by
      refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
      rw [sumc_eq hwok, pk16, pk_sub]; intro j hj; have := hle j hj; omega
    have hcov : ∀ i, (lz 0).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz 0) v).testBit i = true := by
      intro i hli; right; rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg 0 i hli
      obtain ⟨w, hw, hs1⟩ := hl0.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs1]; rfl⟩
    have hsz := hm.size.1
    have hcard := hrep.card
    have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by change v.length ≤ L - 1 + 1 - t; omega)
    have hhas : hasP (pwr [] 0) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
    have all : ∀ p ∈ M, topC (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v = false := by
      intro p hpM; have h2 := hchk p hpM; simp only [chk, frc_eq, st_eq] at h2
      have h3 := anySub_false (by simp) h2 v hsub hcov
      simp only [startv, hhas, hble] at h3
      exact child_sound X (fun h => rfl) hst hm (by omega) h3
    have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) (lz 0) (L - 1 + 1 - t) v (fun y =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (L - 1)) (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v y) (Nat.beq p.2 1)) true
        (node (look1 (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (L - 1) (L - 1) (L - 1 - 1) t) (pos' t) (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (L - 1 - t - y) v.length (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
      intro p hpM; have h := all p hpM
      change (Bool.rec (motive := fun _ => Bool) (tst (pos t) _ _ v _) true (Nat.ble v.length 1) : Bool) = false at h
      rw [bR, pos_eq] at h
      cases h0' : Nat.ble v.length 1 with
      | true => rw [h0'] at h; simp at h
      | false =>
        rw [h0', Bool.cond_false] at h
        refine ⟨?_, h⟩; by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h0'; simp at h0'
    obtain ⟨y, hFy, hyk⟩ := tst_sound X hst hm (by omega)
    have un2 := fun p hpM => (hFy _).symm.trans (un p hpM).2
    have hmv : mv (look (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (L - 1)) (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v y = false := by
      have := (or_false' X (un2 p0 hp0)).2; rw [bR, hp1, Bool.cond_true] at this; exact this
    rcases hcase with hlR | ⟨k0, d, a, b, S1, hk0, ha, hb', hb, hl1, p, hpM, hpb⟩
    · exact mv_sound X (RZ_R [] 0) (look_sound X (RZ_R [] 0) (L - 1)) hst (fun w hw => Or.inr (hcod w hw)) (un p0 hp0).1 hmv k (by omega) ⟨hlR, hm.2⟩ (hyk.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
    · rw [← hb_mod] at hpb
      obtain ⟨L0, hL0⟩ : ∃ j, L - 1 = j + 1 := ⟨L - 2, by omega⟩
      obtain ⟨wa, hwa, rfl⟩ := hrep.mem.1 hb.sub.1
      obtain ⟨wb, hwb, rfl⟩ := hrep.mem.1 hb.sub.2.1
      have hst' : StOk (PZ Q) (tz 0) (lz 0) (L0 + 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S0 := hL0 ▸ hst
      have hm' : Min Z0 (mz 0) (tz 0) (k0 + 1) t S0 := hk0 ▸ hm
      have hnd : node (look1 (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (L - 1) (L - 1) L0 t) (pos' t) (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (L0 + 1 - t - y) v.length (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v (fun h xs => pairsC p.1 h (fs xs)) = false := by
        have h1 := (or_false' X (un2 p hpM)).1
        have hsub : L - 1 - 1 = L0 := by omega
        rw [hsub] at h1
        rw [← hL0]
        exact h1
      obtain ⟨z', r, hf, hst1, hmem⟩ := node_bi X hst' hm' (by omega) rfl rfl (NK.sizeB hcard hm' (by omega) hb hl1 (hk0 ▸ hL0 ▸ hyk)) hb hl1 (fun h xs hp' u w hu hw hux hwy hxs => by
        subst hxs
        have hpw := pairsC_false hp'
        have : Std.Symm (fun u w : L_meta_52618.X => L_meta_52618.hb p.1 (u.s + w.s) = true → (h u w = false ∨ h w u = false)) :=
          ⟨fun u w h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
        rw [hrep.inj hu hwa hux, hrep.inj hw hwb hwy]
        exact (hpw.imp (S := fun u w => L_meta_52618.hb p.1 (u.s + w.s) = true → (h u w = false ∨ h w u = false)) fun h e => Or.inl (h e)).forall
          (fs_mem (List.mem_map_of_mem hwa) (by change wa.r ≠ 0; rw [hcod wa hwa]; exact ha))
          (fs_mem (List.mem_map_of_mem hwb) (by change wb.r ≠ 0; rw [hcod wb hwb]; exact hb'))
          (fun e => hb.1 (congrArg L_meta_52618.X.s e)) hpb) hnd
      have hfr : RZ [] 0 (op d wa.s wb.s) = 0 := by
        by_contra hne
        refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
        have hx' := hb.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl (Or.inl hne)
        · exact Or.inl (Or.inr hx')
      refine look1_sound X (RZ_R [] 0) (RZ_R2 [] 0) (L - 1) L0 t z' r S1 hf hst1 (fun w hw => ?_) k0 (by omega) hl1 ?_
      · rcases hmem w hw with ⟨e1, e2⟩ | h
        · rw [e1, e2, hfr]
        · exact hcod w h
      · intro q hq hs'
        refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
        rintro x ((hx | hx) | hx)
        · exact Or.inr (Or.inl (Or.inl hx))
        · have hx' := hb.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inr hx'))
        · exact Or.inr (Or.inr hx)
  have hmWS : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) ({x | RZ [] 0 x ≠ 0} ∪ (S : Set ℕ))) := by
    intro q hq hs; rw [RZ_set] at hs
    refine lower q hq (hs.mono le_rfl ?_)
    rintro x ((hx | hx) | hx)
    · exact Or.inl hx
    · exact Or.inl (hSW hx)
    · exact Or.inr hx
  rcases front (RZ_R2 [] 0) hl hmWS with hlR | ⟨k0, d, a, b, S1, hk0, ha, hb', hb, hl1⟩
  · exact rejectOne S hSW hl (Or.inl hlR)
  · have haW : a ∈ projectedWires [] 0 := wires_ok.mpr (hSW hb.sub.1)
    have hbW : b ∈ projectedWires [] 0 := wires_ok.mpr (hSW hb.sub.2.1)
    rcases hM1 a haW b hbW with (heq | hdirect) | ⟨s, hsMem, hsym⟩
    · exact absurd (Nat.eq_of_beq_eq_true heq) hb.1
    · exact rejectOne S hSW hl (Or.inr ⟨k0, d, a, b, S1, hk0, ha, hb', hb, hl1, hdirect⟩)
    · obtain ⟨hsok, hsinj⟩ := hsyms s hsMem
      have hok := hsok
      simp only [transferOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at hok
      have hbdS : ∀ x ∈ S, x &&& mz 0 = x := by intro x hx; obtain ⟨w,_,rfl⟩ := hSW hx; rw [Nat.and_assoc,Nat.and_self]
      have hSW' : ((S.image (mapBits s)) : Set ℕ) ⊆ WZ [] 0 := by
        intro x hx; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact wires_ok.mp (hok.2 y (wires_ok.mpr (hSW hy)))
      have hl' := transferLive_aut hsok hsinj hl hbdS
      have hbd1 : ∀ x ∈ S1, x &&& mz 0 = x := by
        intro x hx; have hx' := hb.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · have hba := hbdS a hb.sub.1; have hbb := hbdS b hb.sub.2.1
          rw [← hba, ← hbb]; cases d <;> simp only [op, Bool.cond_false, Bool.cond_true]
          · apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]; cases (mz 0).testBit i <;> simp
          · apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_or]; cases (mz 0).testBit i <;> simp
        · exact hbdS x hx'
      have hl1' := transferLive_aut hsok hsinj hl1 hbd1
      have hbi' : Bi Z0 d (mapBits s a) (mapBits s b) (S.image (mapBits s)) (S1.image (mapBits s)) := by
        obtain ⟨hne, U, e1, e2, _⟩ := hb
        refine ⟨fun e => hne (hsinj a b (hbdS a (by rw [e1]; simp)) (hbdS b (by rw [e1]; simp)) e),
          U.image (mapBits s), ?_, ?_, al0 _ _ _⟩
        · rw [e1, Finset.image_insert, Finset.image_insert]
        · rw [e2, Finset.image_insert, mapBits_op]
      have ha' : RZ [] 0 (mapBits s a) ≠ 0 := by
        have hm' : mapBits s a ∈ WZ [] 0 := wires_ok.mp (hok.2 a haW)
        rw [RZ, ite_eq_left hm']; decide
      have hb'' : RZ [] 0 (mapBits s b) ≠ 0 := by
        have hm' : mapBits s b ∈ WZ [] 0 := wires_ok.mp (hok.2 b hbW)
        rw [RZ, ite_eq_left hm']; decide
      exact rejectOne (S.image (mapBits s)) hSW' hl' (Or.inr ⟨k0, d, mapBits s a, mapBits s b, S1.image (mapBits s), hk0, ha', hb'', hbi', hl1', hsym⟩)
end BinarySearch

section cert
def symTab3 : ℕ := 0x3b2f64ec3d83b1f62ebfd7badf5aebbd73abf56eb3d63aaf53ea9d4ba8f4ee9fd43a6f4ce97d2ba2f44e87d0ba4f48e8fd1b9ff3ee83d039ef3be79ceb9cf36e6fce39af34e63cc399f32e5fcbb96f2ae53cb395f26e4bca393f24e43c8391f22e3fc778f71ce37c638cf1ae2fc5389f16e2bc4b88ef8defbd379ef6debbcb77eeede3bc376ee9dd9baf746e7dd5b9b72ee2dc7b937cf10e1fc3385f0ee1bc2b83f06e13c2382f03e05bff82701e01bfb7eefadf7bf370ee0dbdb7f6eedcce39bb36e6cce19bf34e68ccf9af35666cc998f32e62cc397b2e660cb79772fec4d4da93516a1d4ba8f4fe9dd39a834f69bd35a634ce97d27a5b4ae92d21a474a6accb39632be56d4fb0f5fec2d7db07606bad7bae75e6bbd71adf5aeb6d69acb58eadd67ac3576afd1f95328e50c9f94f2964cc9792b2764dc9391f23648c8b8ff2263ec8790720642cef8f31de3ac739cb6ded7dadb6b6ced8da5b476aed4da7b4366ecfd9db3365ec8d8bb2b636c9d8f96b55eaad53aa32ae8ed15a2746e8cd17a1742688d0fa1b41e80d05a073fe7dcf79e33d679cfd9f31ee76ceb9d339e38c6f8db1a635c678cb17e2ec638c315e2ac5b8b314e27c5189b12e22c4789310e20c3f87b0ce1cc2f86b0ee18c3785b0ae14c2784308e12c1f83b06e0cc1782b04e07c1181b00e03c0980302e02bff7faea5fcbd17eae95f8ba173ee75cdb97732e35c8b8b726e25cab8f70ef4dfbbcf706e05e4b7d6f6de5bbb736eada5b6b6f6ced95b8b6b6c6eadfdba77e6e8df7bed7d6fa5f2be77b2f75f0bd77c6f7dedbd570af35e5b7f78ef15e1bc177aefdd8bb7772ebdddbb5766eb5b0b556a6d6da7b576bed75a8b5969ad2da4afb68ac85a0af75eabcd78aed5deb8d73ae15d2b7d75ae55bac8da1b1f5b2c6d6aad35a2b3d65acd582b1563abf57ab2561abb5fad1d7cb3f67aced9cb3566eca596b3164eccd97b2b64ab6d8ead7632c5d8ab1361ec4581b09616c0586b0760abfd5cab756aacd58aad55ea8d53aa9542aad52a9f53aa6d2da5952aa4549a8f506a0544a5550aa3545a7f4a29ed26a4b49291523a434728f51fa3746a9051da334baa654ba5750e94d3ea4f4f29dd3aa714e69bd31a694d698536a674ca97d18a2f45a8ad13a2944a86d0fa2143288d0ea1742a84cfe9ff41a6d4dba0730e61500a0f4227ecfc9f73ea7c4f99e53d278cf69e13de7acf39df3ba6c4d79d73025fcbe9792f65bcb996d2ea5acbb9712d259cdca094166cced9d935a6a4d59a734a68cd099d33e644cb99931e634cd99532662cc4a0540660cea9d33a2734e79c138a724df9cb38e70cde9bb2ca58caa95328a50c9a9332c257ca894f2824fc9892f2ba56ca694b27a4ec9692b2b255ca49472724dc9492724a48c8a91320a40c7a8f324247c8890f2023fc788ef23a46c8690b1fa3ec768eb23245c849071f23dc748e71ca38c6a8d318a30c5a8b31c237c688cf1822fc588af1ba36c668cb17a2ec568ab1b235c648c71722dc548a714a28c4a89310a20c3a87314227c4888f1021fc3886f13a26c4688b0fa1ec3686b13225c448870f21dc348670ca18c2a85308a10c1a8330c217c2884f0820fc1882f0ba16c2684b07a0ec1682b0b215c248470720dc1482704a08c0a81300a00bfa7f304207c0880f001ffbf87ef03a06c0680aff9febf67eb03205c04806ff1fdbf47e6fc9f8bea7d2f89f0bda7b2fc1f7be87cef81efbd87aefb9f6be67caf79eebd67aafb1f5be47c6f71edbd47a6f49e8bca792f09e0bba772f41e7bc878ef01dfbb876ef39e6bc678aef9debb676af31e5bc4786ef1ddbb4766ec9d8bae75aec1d7bac756ea1d3baa752e91d1ba674ae89d03a173ee79cdb9c73ae69ccb9872ee49c8b9071ee59cab94726e31c5b8e71ae29c438970ee19c1b8470ae09c0b7e6fae01bfb7c6f6de9bbb766f2de1b9b726eadd1b8b6e6dadc1b7b6c6d4dadb4b686cad99b3b646c2d81b1b626bed79a2b44682d01a1b4267ecf19db3e67ace99b339670cd59a337666cc997b30662d19aeb5c6b2d61adb5a6aed51a9b566aad49a834f698d45a734d696d29a3b48692cb996b2b658ca994abe576ae95cabd578ad95aab4570add59ab1560ac957aae556aa556aa8554ab188af35e2bbd772f25e0bb1752e95dabad742e75cab99722e05c6b896fadd5bcb857caa654aa9151af4620c3187b0b61cc3583b0a60cc2584305608c0981b015febf97d3005fabed7e2dc542a794ea9c540a7d4ca9852ea6d4d296528a4d4aa92518a4545a9051ca3547ac4512a2143a8657eca19232364ec9992b1f63cc8990b2063ac698e31b632c618ab1262ec4d8b31454ebe17baf65eaa896dad75acb696cad85a4b456aad45a6b4166acf59cb31652c858ab1d632cb592a2961ac2582b0142a84506a05412804fe9f13da7e4fa9e13ba7a4f29d93a2754e69c937a704e29b936a6c4d699934a644ce9a932a684c698930a604ba9792fa5c4b69692ca584ae9592a2554a69392825149a94927a4c49688524a3548e87d22a1d43886d0d21843284d0aa1242c8450ba144208d92423441c83518a0b4148250420640e80501a044007fd02a023fc8892522048c879222434849051fa404728ed1ea3847c8f11d23741e8cd1920c4608bd1722d4568b112a284528911522744c88cfe9f73ec7e8fa1f83f87ecfa9f93e67c8f89ca3de774f69c838e718e29c33886f8e01bd3826f0e11bf376778f71dc372768db9b636a6d0d91b335a6bcd81ac3566c4d71aa3967c0e49ec3d67a8f49e73d0784f19e53c0798f21e23be6e8ed9b83b2760eb9d63a8754e71d13a4734e99d039e730d49a834e698d29a3348678d01a133a688cf99c336668bd17932e654cb19431c634c897731e64cc918c2ea628b99722e25bcb816e2d25acb61682ce5b4b51662f6664cc1783205d8c5974312620c398530c610bf1813045f4c19802fe5f0b29642c6588b01612be568ae15d2b2578ad9582ae558a594c2a649c9415022043ca69542aa528a494828e514a313f2824f8a193d288508a013c2764949213821a430859092144108310320e40884105202400949512a44989d1392464849112023e4788e91b2384548c11922844c8d11722c4488894f29c4389b93626a4cc9a12d25e4c4961322604b89592a1fe3f87b8f61de3b8738e61fa3f07a8f41da3b0728e41f63e8798f21d63a8718e21f23e0788f01d23a0708e01be3786b8d619e338638c61ba3706a8d419a330628c41b6368698d2196328618c21b2360688d0192320608c017e2f85b8b615e2b8538a617a2f05a8b415a2b0528a41762e8598b21562a8518a21722e0588b01522a0508a013e2784b89611e2384388613a2704a89411a23042884136268498921162284188213226048890112220408800fe1f83b8760de1b8338660fa1f03a8740da1b0328640f61e8398720d61a8318620f21e0388700d21a0308600be1782b85609e138238460ba1702a85409a130228440b616829852096128218420b2160288500921202084007e0f81b83605e0b81382607a0f01a83405a0b0128240760e8198320560a8118220720e0188300520a01082003e0780b81601e0380380603a0700a81401a0300280403606809812016028018020320600881001202000800
def symF3 (i : ℕ) : ℕ := (symTab3 >>> (11 * i)) &&& 2047
def symBits3 : List ℕ := (List.range (2 * NN)).map symF3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symRoot3 : transferOK symBits3 (projectedWires [] 0) (projectedWires [] 0) 0 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symF3_lt : (List.range (2 * NN)).all (fun i => Nat.ble (Nat.succ (symF3 i)) (2 * NN)) = true := by decide +kernel
def symTab5 : ℕ := 0x3b2f5fec5d87b0763ec9d57ac757eadd67ae75beb5d77af74eea1d4ba7f54ea3d4fa6f2ee49c7f93f22e4dc8792f20e51c8f95f2ae53cb396f18e35c738cf1ee37c779af12e2bc5389f16e5fd339ef40e7fcfba0f47e8bd0fa4f4be8dd13a1748e95cdb9c73ae6fcf39cf3be2fccb98f30e67cd388e87d07a1b42e84d11a3345e8ad13a374767bcf59fb41678cf99ff3ce81cfba037ce4bc939372664ac9d94329651c9f94f2a641c7f8fb21e47c8591720648c8991b70e37c698d71b6dcd37a7f4f69dd39a83526a3d45a8752ea6d25a434a697d27a5b4d691d33a574c6c4da1b5769ed2da3b536d6d8dafb5b6cedbd93b1763eccd97b2b636cfd9db2366eacceb9db39e74d4f99b35669cd199f35e6fcdd9b736670ce39732de5fcc597b2ee65cc399330663d1fbb7786f2ddfbbb78ef5df1bd379ef6defba3716e4dcdbaf71eeadd3bb372ee7cef9632ce56caf9cb5c6bbd75af75cebcd81aff616bed83b0f56eb0d5fad359eaed6dacb58eb7d6b96b1de3cc738eb2af05e11c1f8370ae13c378670be21c3b87efae03bf37f6fbe09c0381efde05bff1eeaad57aa354e38dc1b776fedec678a71662bc558b71862fc5d8c719622c4989b11e28c4b89f10e15c2987b0de1cc3386b0be18c3b85b1061fc2763b08d6cc1f69706d5bab3562ad552aa153ea9d55aa355aaa557a9d7fac85fcb477ead65f8b1962ac4d8bb07602c2586b05606c3d85b115fef4d7dbcf6aad4de4af75e6bc57aae55beb9d75ae35dab8574aef5baeada1ba769ee8d6aad159eb4d61abf58ab2560acb58eaf566abb70ad7daeb7f67eced9cb3d656c9d96b33652cd598b3765ec95b0bcd796d6dd2b57706e05a8bf369b075a4bd168afeda0bc7782f15e1bb575eeddddbb3762ef5dcbbf75ac8dd4b1f842c6dd0b9b73ee75c7b89722e55c6b97716e4dccb875fafdd7cb7d6eededbcb6b6cedb5b8b696e6dbdb2b756c6b6e12ad77defa5f6beb7b6f5deebe37b2f95f0be77bef555cc1982705e0ac0580301e05c0381f02608c0d7fea6cd79b152a6acd4a8f40681544a7d50a614c3a7f4aa9ecc097d2fe5c4b59692e65dcb79792da5d4bd9674ba764eda574a294d43a4f3aa744e99c337e6f4e29cb382734e49cf38e6ed18a2f4568b50ea1942e87d11a1b44e88514a2542a84cdb9b541a83d08a07502a0d00a0b4127ecd29a1346654c799733664cc899d332634cf98b3baa5d4c9d74f29d53ba674c29a536a654c69c535a734de97cdc9fd3fe6cd2ca5b35aa45499a73f27d4fb9e73c27a4f79e53e278cf69f33d677cc4a8b51a60d26a494968ed1ba3d4828e522a3f46a91d21a332ca494a29052c2484a09012ba4749e8fd2b24649c8f92aa4549a8f52a2444988f129a434968ed292424948e92c648ca19032be47c9f8ff2b646c9d8fb2ae45c9b8f72a644c998f329e43c978ef29642c958eb28e41c938e70ca094228050c2084208010ba0741e7fd0b20641c7f90aa0541a7f50a2044187f109a034167ed092024147e90c608c218030be07c1f7ff0b606c1d7fb0ae05c1b7f70a604c197f309e03c177ef09602c157eb08e01c137e71ca294628851c2284608811ba2745e87d1b22645c8791aa2545a8751a22445887119a2345686d192224548691c628c618831be27c5f87f1b626c5d87b1ae25c5b8771a624c5987319e23c5786f19622c5586b18e21c53866fc9e93e2784fc1e83e0780fb9e73de77cfb1e63dc778fa9e53da774fa1e43d8770f99e33d676cf91e23d4768fc5e8be1782fbde7bdf77efb5e6bdd77afade5bdb776fa5e4bd9772f9de3bd776ef95e2bd576af8de1bd3766ec9d63af75ceb5d83b1744e95d23a374cea5d43a7754eadcdb9d73ee71d0b9e740e69bdb716d8dd1b7b736dcdc9b6b756e0de1bbb766f2de9b2b676d2d99b5b686d4e09afb626c2d81b1b7c732e29c6b8c716e39ca392720e59cc393722e3dcab97706e15c3b84712e19c43646fedf9beb80702d796a2d05a6b4968ad55b2b616bad65b4b6d642c7596b3d62ac9598b19672ca59ad194c296534a654ba9b53aa7d4f29c540a854728c516a414a28f524a354aa91526cb942281504a0d94ae85d8bad752e95dabc5782ef5dcbc979adf5bab85722e05c6b9d6f2e65c4b9588b1d644c818fb1e642c9d92b24646c9994316624c518cb1862ec4d8e31b62ac697cac2586b0160af4566add5b2b5568ae15e2bb574ae55eabe552aa1562af556aa9592ae562ab5582dc674cf59fb3c676cf9a1345682d01a1b4466acbd98b33670cc19bb36672cc99a2c454aa9951aa457ec1584307614c1984b0d618c3d85b0e620be97eafc602c017db035febf98230254ea2144a8650ea89a93556a8d4dabb566b4d65ac35d6b6d71a3b4e692d2da435169ad41a534f698a297baf85eabd942b2d654cb195a804ec9e53c2774f49f53e27b4fc9fd37a714e69c13aa724e89b9312614d69a134a664ce99132a6a4c69b5362603b6978dca5c3e4968d41a634a69ccf99d338680d119e346684d219b496775249f048e7e5229d93ae758ec1d039a744e99cf39c750e91d53988d8e52343ee7d9189c838c714e39bf378700e11be3866f4e09c4376888f72203e8878db9b53686d8d71ac35e6c4d69b23606acd99aa41e7f0fda0c3d87a8f49eb3c4780f19e63c279cf29e83c877cfea334647e90f9f841c834faa463e696cf8a353de928f6a3045a8bd172274488a11522644a8ad14a2c446779109dc4ba7690ea1a43886d0a21142a85d09a184248590ca10396920e4a0b41082904a0240080d02a0140c810ffa073fc6e92f9b848890521a424748e11da3e4728fd1ea404788dcd4a594ac9612ba4f49a9412924e4a89452aa534986689212532e4889099429c53cc898b31e43c8818c2ee6288690b2184148110120c4208210920641c851002f64e49d1782ea5d8c817426e4d49b12e2584ac9793225a4cc989342604a8b29642c458cad9592b0570af15a2c0574b095f2ae558941272a6550aa95031a638a69522a25288f91d23c45c8a1182344588a91b23244c8e112276660cc93831261cc41802fa604c197f2fc614c11863085f09494b298498bc97a246654cb12029251ca414027a504a213f28a4f8a19462844f088992326438b99712e45a8b416b2da5a4b796c2ce5c0b71661fe37c778cf1fa374768cd1f636c758cb1f2364748c91ee35c738c71ea354728c51e634c718c31e2344708c11fc378770ce1f8370760cc1f4368750ca1f0360740c81ec358730c61e8350720c41e4348710c21e0340700c00fe17c3784f0fa1743684d0f616c3584b0f2164348490ee15c338470ea154328450e614c318430e2144308410fc1783704e0f81703604c0f41683504a0f0160340480ec158330460e8150320440e4148310420e01403004017e27c5788f17a2745688d17626c5588b1722645488916e25c5388716a2545288516624c518831622445088117c2785708e1782705608c1742685508a1702605408816c2585308616825052084164248510821602405008007e07c1780f07a0741680d07606c1580b0720641480906e05c1380706a0541280506604c118030620441080107c0781700e0780701600c0740681500a0700601400806c05813006068050120040640481100206004010000
def symF5 (i : ℕ) : ℕ := (symTab5 >>> (11 * i)) &&& 2047
def symBits5 : List ℕ := (List.range (2 * NN)).map symF5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symRoot5 : transferOK symBits5 (projectedWires [] 0) (projectedWires [] 0) 0 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symF5_lt : (List.range (2 * NN)).all (fun i => Nat.ble (Nat.succ (symF5 i)) (2 * NN)) = true := by decide +kernel
def symTab6 : ℕ := 0x3b2f5fec1d8fb1761ec9d57ab759eb1d5fad75deb9d6faf750e9dd4ba7f53ea3d53a6f2ee49c7f92f20e51c8f93f22e4dc8794f2ce57cab96f1ae31c738cf1de37c7b9af12e27c5b8af14e5fd339ef3ee83d039ff43e93d1fa2f4be85d23a3744e95ce39b73ae6fcef9cf3ce2fcc399f32e63cd388e4bc9392b2764dc9994327e53ca59472a643c838ff23e42c7d91720646c899237ce87d07a1344686d0ba3344e8dd17a2b4767acfd9f33de82cf19ff3ce80cfba0770e37c6b8d31b6dcd71af75cebcd77aeb616bed83b035fec3d61abf56eb4d67acb5beaed6bac75b6c4ccd9a733e6bcd59a33766cce19bf36e71cb997f2de62cc397b2ee64cc798332eacc778f31ce3ad4fb4368ed5da9b4f696d6db5b676c6d7db7b2763ec5d99b2b636cdd97b3f646ced1fc178370ae13c2383f0be21c3b86f0ce1fc077e6fadfdc0b7deffe09c0f7ef00cefaab55ea8d539cb4de9cd41a7f4f69dd43a97526a3d45a9b4a692d21a5f49e91d31a5b4ae9ad3396b3ae76ce79d32aeeddddbc7786f2ddfbcf7b6f5df1bd37bee4dd1b8b736e3dd3b9f766e5dd7bab1ee58cb395b2be38dc1b776f6dfc678a71562dc598af17631c618bf19624c4589b11e27c4b8a310e15c2987b0be1cc3b86b0de18c3385b1061fc275b308d8ec1f69706d5bab3562ad550aa553eaa551aab55ea9d56a9d7fad0dfcafb7ead3df8ad55a2b3d69abf586b1d60abd592b3562acb576f4da3bcf6bed75e4b3f676ce59eb27656cc594b3366ecbd96b3564aead90ba76b2e8d8cb15626c5d80b07616c0d86b11612c1587aff70ad55a9b7f5eebcd78af55beb9574ae35d6bbd73aed5c2b75b0b83702d6df9b5779af2da8ba569b075a4bf768aea5a0b7d6eededbcb676d6dbdb4b656e2dd5b6b736c6c8dfdb1f84ac6df7be97dafadebbdb7c2f65f1be77bef75f2bd55faf457cbc7782f15e1baf76aee5d8bbb77eeddd9bbd75ab6e10ad7742e6dcfb9d712e3dc9b8d72ae65c8b97716e1d5cc1982705e0ac0180b02601c0b82301e07c0d7fea6cec9db52a6a4d5a8f30a61d44a5150a80d02a7f50e9ecea9d13a66fce19bd392704e59cf38e714e69bb4ba6bcd8a574fa94d2aa4f3025f4bf96b2e25a4ba96f2ee5ecb99792da59d18a2f4568b50ca1d42e8850da2345287d13a2542a84d04a0b41a7fcfea07516a35009b536e7ecd29a134663cca999322634cd99f32e64cce98b3ba9652d9d749a92525a374768fd1ca3548291d1ea454868ccdca1141e6cd4ba9935aa4d489a73f27d4fb9e13ce7b4f29ef3e67acf49f13c677cc4a8150660d3ca754ee98533a6b4c69b539a694ca9c537a5f2ca494ae91d2aa454a690d28a4149e8fd26a3d4968ed2c2484ac9192a2444a49092824049c8f92623c4948e92c648cad91b2a644ca590b28640c9d8fb2663cc958eb2be47cab91729e43ca390727e3fc9b8f725e3bc938e70ca0942e81d0aa0542680d08a0141e7fd069fd4167ed0c20842c8190a2044248090820041c7f9061fc4147e90c608c2d81b0a604c2580b08600c1d7fb065fcc157eb0be07c2b81709e03c2380707dffc1b7f705dfbc137e71ca2946e89d1aa2546688d18a2145e87d16a1d45686d1c22846c8991a2244648891822045c8791621c4548691c628c6d89b1a624c6588b18620c5d87b1661cc5586b1be27c6b89719e23c6388717e1fc5b87715e1bc53866fc9e93ee79cfa9e53e678cf89e13de77cf69dd3d676cfc1e83ec798fa1e43e4788f81e03dc778f61dc3d4768fc5e8bed79afa5e4be578af85e0bdd77af65dcbd576afbde7beb796f9de3be3786f7ddfbdb776f5ddbbd3766ec9d63ad760ebdd73b1744e8dd33a5748e9dd53a9750eadceb9b73ee71d039e742e69bdb716d8dc9b6b756e0dd1b7b736dcdd9bcb786eede9b3b656d2d99b53686d6e09afb606c6d89b0b7c732e29c5b8e71ae31c8396728e49cc38f72ae4dc8b9770ae0dc3b84710e19c4b646fae01bfb7e702d794c29652ea6d4d29953aa715029f53ca854828e518a5147a8b524a3549a9152ad196a2d05a2b5569ad25b2b596d2d85aeb6d63acb592b2167ac5598b1966aca59ccb942282502a0d94b05614c1984b0860ec3d85b0e61ac31882fd5f8be980b005fec117db025fcc0d88ab356cad15c2b756aaed5cabd578ae95f2a9558aa157aae556aa958ab055aac97ca88512a1943af463ac7991321640c7d91b2764cc959232862cc518931962ec4d8d318638c558dadc6a4d4dabb566aad51ac35d6b6d69acb5c69cd25a3b4b69ed21a63516a0d29a6ac45eebe17aaf657eba174aed5d8bad752ee5e4bc5782ef5e6b856fadd5c8b816f2e55c6b8973ae654eb0961ac0582a899d33b67ccf59fb3c680d0da1345682d1198b3565eccd98336668ce59933866ea2952aa6546a9142b2d654cad962804ec9dd3d2794f09ed3f27d4f89fd38a6f4e69c13a2724ea9b9312614d699134a6a4ce9a132a664c69b536260372978eda5c3e4968d41a634a69cce99f338684cf1a2348680d199b4967b9249ca48e7d1229b736a6d0db1ac35c6c0d69ab3626ccd79b23548d8f82343f87ed189ec3d47a4f59e03c4794f09e63d0790f19e73be888eea203f2878ec9d73ac760e69d03a4738e99d53a273cea1cc41e7dcfb20c390718e29c73786fce09be384710e01c337a6ecfea0e41a7e9231f84668c8faa1f3e696cf8a483de884f6a0b41082904a00404811009ff40a81d01a063fc779251dc4be769222414869091c23a47a8e51f2404788ed1fa373968d4e4a3045a8bd1722444e8a512a2a4588a11322b4466e92e9b843a8690e21b4228510b21342e8650aa18424840d4a594ac9612ba4d49e945272524aa9412a2534986689c93a32e4849119421e440c897531e538a798c3206289b93526c4b09712b2624b4991342604bc9992a2f6490929783165d8bb97421a42c8610220a4048390421042883109206400b29642c458cac95b2b0574ad15e2c2570b015f2ae558a89522a6530a595032464ca69272505288f91d23c4508b91922a44c8d11c2304588d9122765e4bd1382e65c4b91682d45b0b49672da5c0b596f2dc598949552a8498cc199246658ca92029251ca413d28050c9f94428c508a094527c4f08898d31c438c49873105f4c01822fc60cc31812fe614c217c1fe37c7d8db1ee35c798d31de33c758cb1ce31c718c31fa3747c8d91ea354788d11da334748c91ca314708c11fc3787d0da1ec358790d21dc338750ca1cc318710c21f83707c0d81e8350780d01d8330740c81c8310700c00fe17c3d85b0ee15c398530de13c3584b0ce11c318430fa1743c8590ea154388510da134348490ca114308410fc1783d05a0ec158390520dc1383504a0cc118310420f81703c0580e8150380500d8130340480c81103004017e27c5d89b16e25c5989315e23c5588b14e21c5188317a2745c89916a2545889115a2345488914a2145088117c2785d09a16c2585909215c2385508a14c218510821782705c09816825058090158230540881482105008007e07c1d81b06e05c1981305e03c1580b04e01c1180307a0741c81906a0541881105a0341480904a0141080107c0781d01a06c0581901205c0381500a04c018110020780701c018068050180100580301400804801010000
def symF6 (i : ℕ) : ℕ := (symTab6 >>> (11 * i)) &&& 2047
def symBits6 : List ℕ := (List.range (2 * NN)).map symF6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symRoot6 : transferOK symBits6 (projectedWires [] 0) (projectedWires [] 0) 0 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symF6_lt : (List.range (2 * NN)).all (fun i => Nat.ble (Nat.succ (symF6 i)) (2 * NN)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symF3_inv : (List.range (2 * NN)).all (fun i => Nat.beq (symF3 (symF3 i)) i) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symF5_inv : (List.range (2 * NN)).all (fun i => Nat.beq (symF5 (symF6 i)) i) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symF6_inv : (List.range (2 * NN)).all (fun i => Nat.beq (symF6 (symF5 i)) i) = true := by decide +kernel
def rootSyms : List (List ℕ) := [symBits3, symBits5, symBits6]
set_option maxRecDepth 100000 in
lemma rootSyms_ok : ∀ s ∈ rootSyms, transferOK s (projectedWires [] 0) (projectedWires [] 0) 0 0 = true ∧
    ∀ x y, x &&& mz 0 = x → y &&& mz 0 = y → mapBits s x = mapBits s y → x = y := by
  intro s hs; simp only [rootSyms, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨symRoot3, mapBits_inj_of_left_inv symF3_inv symF3_lt⟩
  · exact ⟨symRoot5, mapBits_inj_of_left_inv symF5_inv symF6_lt⟩
  · exact ⟨symRoot6, mapBits_inj_of_left_inv symF6_inv symF5_lt⟩
lemma mkP {R : List (ℕ × ℕ)} (hR : ∀ e ∈ R, Imp [] e.1 e.2) {z l : ℕ} (h : okE [] (pr R z) (z, l) = true) : Imp [] z l :=
  imp_okE (e := (z, l)) (Q := pr R z) (Or.inl rfl) h (fun e he => hR e (List.mem_of_mem_filter he))
lemma mkG {R : List (ℕ × ℕ)} (hR : ∀ e ∈ R, HasGrade 1 e) {z l : ℕ} (hp : Imp [] z l) (h : gradeTest 1 R (z, l) = true) : HasGrade 1 (z, l) :=
  checkedGrade (before := R) (e := (z, l)) hp (fun e he => by simpa [gradedRow] using hR e he) h
def m2_1 : List ℕ := [FF]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m2_1_cov : mFullN m2_1 = true := by decide +kernel
def s3_0 : ℕ := 0x249249249249249249249249249249249249249249249249249249
def s3_1 : ℕ := 0x92492492492492492492492492492492492492492492492492492
def s3_2 : ℕ := 0x124924924924924924924924924924924924924924924924924924
def m2_3 : List ℕ := [s3_0,s3_1,s3_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m2_3_cov : mFullN m2_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_23 : Imp [] 23 5 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_23 : HasGrade 1 (23,5) := mkG G5ok p_23 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_29 : Imp [] 29 5 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_29 : HasGrade 1 (29,5) := mkG G5ok p_29 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_46 : Imp [] 46 5 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_46 : HasGrade 1 (46,5) := mkG G5ok p_46 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_58 : Imp [] 58 5 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_58 : HasGrade 1 (58,5) := mkG G5ok p_58 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_85 : Imp [] 85 7 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_85 : HasGrade 1 (85,7) := mkG G5ok p_85 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_86 : Imp [] 86 5 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_86 : HasGrade 1 (86,5) := mkG G5ok p_86 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_92 : Imp [] 92 5 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_92 : HasGrade 1 (92,5) := mkG G5ok p_92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_106 : Imp [] 106 5 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_106 : HasGrade 1 (106,5) := mkG G5ok p_106 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_142 : Imp [] 142 5 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_142 : HasGrade 1 (142,5) := mkG G5ok p_142 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_149 : Imp [] 149 5 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_149 : HasGrade 1 (149,5) := mkG G5ok p_149 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_154 : Imp [] 154 5 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_154 : HasGrade 1 (154,5) := mkG G5ok p_154 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_170 : Imp [] 170 7 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_170 : HasGrade 1 (170,7) := mkG G5ok p_170 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_202 : Imp [] 202 5 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_202 : HasGrade 1 (202,5) := mkG G5ok p_202 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_212 : Imp [] 212 5 := mkP P5ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_212 : HasGrade 1 (212,5) := mkG G5ok p_212 (by decide +kernel)
def P4 : List (ℕ × ℕ) := [(23,5),(29,5),(46,5),(58,5),(85,7),(86,5),(92,5),(106,5),(142,5),(149,5),(154,5),(170,7),(202,5),(212,5)]
lemma P4ok : ∀ e ∈ P4, Imp [] e.1 e.2 := consFloor p_23 (consFloor p_29 (consFloor p_46 (consFloor p_58 (consFloor p_85 (consFloor p_86 (consFloor p_92 (consFloor p_106 (consFloor p_142 (consFloor p_149 (consFloor p_154 (consFloor p_170 (consFloor p_202 (consFloor p_212 (P5ok))))))))))))))
def G4 : List (ℕ × ℕ) := [(23,5),(29,5),(46,5),(58,5),(85,7),(86,5),(92,5),(106,5),(142,5),(149,5),(154,5),(170,7),(202,5),(212,5)]
lemma G4ok : ∀ e ∈ G4, HasGrade 1 e := consGrade g_23 (consGrade g_29 (consGrade g_46 (consGrade g_58 (consGrade g_85 (consGrade g_86 (consGrade g_92 (consGrade g_106 (consGrade g_142 (consGrade g_149 (consGrade g_154 (consGrade g_170 (consGrade g_202 (consGrade g_212 (G5ok))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_11 : Imp [] 11 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_11 : HasGrade 1 (11,7) := mkG G4ok p_11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_14 : Imp [] 14 6 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_14 : HasGrade 1 (14,6) := mkG G4ok p_14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_21 : Imp [] 21 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_21 : HasGrade 1 (21,8) := mkG G4ok p_21 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_22 : Imp [] 22 6 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_22 : HasGrade 1 (22,6) := mkG G4ok p_22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_26 : Imp [] 26 6 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_26 : HasGrade 1 (26,6) := mkG G4ok p_26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_28 : Imp [] 28 6 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_28 : HasGrade 1 (28,6) := mkG G4ok p_28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_42 : Imp [] 42 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_42 : HasGrade 1 (42,8) := mkG G4ok p_42 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_52 : Imp [] 52 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_52 : HasGrade 1 (52,7) := mkG G4ok p_52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_67 : Imp [] 67 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_67 : HasGrade 1 (67,8) := mkG G4ok p_67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_69 : Imp [] 69 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_69 : HasGrade 1 (69,8) := mkG G4ok p_69 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_73 : Imp [] 73 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_73 : HasGrade 1 (73,8) := mkG G4ok p_73 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_74 : Imp [] 74 6 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_74 : HasGrade 1 (74,6) := mkG G4ok p_74 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_81 : Imp [] 81 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_81 : HasGrade 1 (81,8) := mkG G4ok p_81 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_84 : Imp [] 84 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_84 : HasGrade 1 (84,8) := mkG G4ok p_84 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_97 : Imp [] 97 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_97 : HasGrade 1 (97,8) := mkG G4ok p_97 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_98 : Imp [] 98 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_98 : HasGrade 1 (98,7) := mkG G4ok p_98 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_100 : Imp [] 100 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_100 : HasGrade 1 (100,7) := mkG G4ok p_100 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_104 : Imp [] 104 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_104 : HasGrade 1 (104,7) := mkG G4ok p_104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_112 : Imp [] 112 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_112 : HasGrade 1 (112,7) := mkG G4ok p_112 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_131 : Imp [] 131 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_131 : HasGrade 1 (131,7) := mkG G4ok p_131 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_133 : Imp [] 133 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_133 : HasGrade 1 (133,7) := mkG G4ok p_133 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_137 : Imp [] 137 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_137 : HasGrade 1 (137,7) := mkG G4ok p_137 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_138 : Imp [] 138 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_138 : HasGrade 1 (138,8) := mkG G4ok p_138 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_145 : Imp [] 145 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_145 : HasGrade 1 (145,7) := mkG G4ok p_145 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_148 : Imp [] 148 6 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_148 : HasGrade 1 (148,6) := mkG G4ok p_148 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_161 : Imp [] 161 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_161 : HasGrade 1 (161,8) := mkG G4ok p_161 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_162 : Imp [] 162 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_162 : HasGrade 1 (162,8) := mkG G4ok p_162 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_164 : Imp [] 164 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_164 : HasGrade 1 (164,8) := mkG G4ok p_164 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_168 : Imp [] 168 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_168 : HasGrade 1 (168,8) := mkG G4ok p_168 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_176 : Imp [] 176 8 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_176 : HasGrade 1 (176,8) := mkG G4ok p_176 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_194 : Imp [] 194 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_194 : HasGrade 1 (194,7) := mkG G4ok p_194 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_196 : Imp [] 196 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_196 : HasGrade 1 (196,7) := mkG G4ok p_196 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_200 : Imp [] 200 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_200 : HasGrade 1 (200,7) := mkG G4ok p_200 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_208 : Imp [] 208 7 := mkP P4ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_208 : HasGrade 1 (208,7) := mkG G4ok p_208 (by decide +kernel)
def P3 : List (ℕ × ℕ) := [(11,7),(14,6),(21,8),(22,6),(26,6),(28,6),(42,8),(52,7),(67,8),(69,8),(73,8),(74,6),(81,8),(84,8),(97,8),(98,7),(100,7),(104,7),(112,7),(131,7),(133,7),(137,7),(138,8),(145,7),(148,6),(161,8),(162,8),(164,8),(168,8),(176,8),(194,7),(196,7),(200,7),(208,7)] ++ P4
lemma P3ok : ∀ e ∈ P3, Imp [] e.1 e.2 := consFloor p_11 (consFloor p_14 (consFloor p_21 (consFloor p_22 (consFloor p_26 (consFloor p_28 (consFloor p_42 (consFloor p_52 (consFloor p_67 (consFloor p_69 (consFloor p_73 (consFloor p_74 (consFloor p_81 (consFloor p_84 (consFloor p_97 (consFloor p_98 (consFloor p_100 (consFloor p_104 (consFloor p_112 (consFloor p_131 (consFloor p_133 (consFloor p_137 (consFloor p_138 (consFloor p_145 (consFloor p_148 (consFloor p_161 (consFloor p_162 (consFloor p_164 (consFloor p_168 (consFloor p_176 (consFloor p_194 (consFloor p_196 (consFloor p_200 (consFloor p_208 (P4ok))))))))))))))))))))))))))))))))))
def G3 : List (ℕ × ℕ) := [(11,7),(14,6),(21,8),(22,6),(26,6),(28,6),(42,8),(52,7),(67,8),(69,8),(73,8),(74,6),(81,8),(84,8),(97,8),(98,7),(100,7),(104,7),(112,7),(131,7),(133,7),(137,7),(138,8),(145,7),(148,6),(161,8),(162,8),(164,8),(168,8),(176,8),(194,7),(196,7),(200,7),(208,7)] ++ G4
lemma G3ok : ∀ e ∈ G3, HasGrade 1 e := consGrade g_11 (consGrade g_14 (consGrade g_21 (consGrade g_22 (consGrade g_26 (consGrade g_28 (consGrade g_42 (consGrade g_52 (consGrade g_67 (consGrade g_69 (consGrade g_73 (consGrade g_74 (consGrade g_81 (consGrade g_84 (consGrade g_97 (consGrade g_98 (consGrade g_100 (consGrade g_104 (consGrade g_112 (consGrade g_131 (consGrade g_133 (consGrade g_137 (consGrade g_138 (consGrade g_145 (consGrade g_148 (consGrade g_161 (consGrade g_162 (consGrade g_164 (consGrade g_168 (consGrade g_176 (consGrade g_194 (consGrade g_196 (consGrade g_200 (consGrade g_208 (G4ok))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_6 : Imp [] 6 10 := mkP P3ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_6 : HasGrade 1 (6,10) := mkG G3ok p_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_96 : Imp [] 96 10 := mkP P3ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_96 : HasGrade 1 (96,10) := mkG G3ok p_96 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_192 : Imp [] 192 10 := mkP P3ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_192 : HasGrade 1 (192,10) := mkG G3ok p_192 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_65 : Imp [] 65 11 := mkP P3ok (by decide +kernel)
def ctx_g65 : CtxD := ⟨0x3e00000003f03b53f03d539f81da9f81dc94fc0ed4000000b7e076c50000002c0f8350000a0bf5505faa05f6a0bed02fac00000000000000000000000036c607ed601fac00036187ed00001801f6c00000000000000000000000000000000000000000000000000000000000000000000,0x1f00000001f81da9f81ea9cfc0ed4fc0ee4a7e076a0000005bf03b628000001607c1a8000505faa82fd502fb505f6817d60000000000000000000000001b6303f6b00fd60001b0c3f680000c00fb6000000000000000000000000000000000000000000000000000000000000000000000000000000003e00000003f03b53f03d539f81da9f81dc94fc0ed4000000b7e076c50000002c0f8350000a0bf5505faa05f6a0bed02fac00000000000000000000000036c607ed601fac00036187ed00001801f6c00000000000000000000555555555555555500000000000000005555555555555555,0x21084210,0x27294a52,0,[⟨0x1f00000000000000000000000000000000000000000000000000000000000000000000000004000020000200004000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e00000003f00003f000021f80001f800010fc000000000087e00004000000200f8000000a0bf5505faa05f6a0bed02fac0000000000000000000000000000000000000000000000000000000000000000000000000000000555555555555555500000000000000000000000000000000,0x0,0x0,0x0,3⟩,⟨0x1f81da9f81ea9c00000000000000000000000000000000000000000000000000501c0000c0000c0001800060000000000000000000000000013420380200e00000000030000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000002000000003003b03003d039001c01001c000800e000000002400700000000008080300000a0bf50000000000000000000000000000000000000000000036c607ed601fac00000000000000000000000000000000000000000555555550000000000000000000000005555555500000000,0x100000,0x0,0x100000,3⟩,⟨0x1f81da80000000fc0ed4fc0ee4a000000000000000000000000000000000000040130280b8000b000160005800000000000000000000000001a60026000098000013082e000000000b000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000028038408020400c011a0c011c144000c0000000020006010000000004004000080000505fa80000000000000000000000000000000000000036c0000000000000036187ed0000000000000000000000000000000555500005555000000000000000000005555000055550000,0x2008000,0x0,0x2008000,3⟩,⟨0x1f81ea8000000000000007e076a00000003f03b62800000000000000001008a0004510049100960025000000000000000000000000001030112300450000080411600000c0049000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000020104220344001001201000c042808d000000000c026850000000001004000020000000002000020bed000000000000000000000000000000606000060000000030187ed0000180000000000000000000000000505050505050505000000000000000005050505050505050,0x2000020,0x0,0x2000020,3⟩,⟨0xfc0ed400000007e076a000000580000000000000000000000000028200241002a0005000140000000000000000000000000080100540001400001a00090000008002a00000000000000000000000000000000000000000000000000000000000000000000000000000000008000000004022104018110a019882009080300c94000000b10040c0000000040202100000000040000205f68000000000000000000000000000000000300607ed000000000360000000001801f6c00000000000000000000550055005500550000000000000000005500550055005500,0x400,0x0,0x400,3⟩,⟨0xfc0ee4000000000000003f03b6000000016000000000000120801100011100240009400000000000000000000000000200022100094000010c044000004001140000000000000000000000000000000000000000000000000000000000000000000000000000000002000000001009101005108080488881588004021400000010a034c00000002c0081100000000010000000002000002fac00000000000000000000000000c00000601fac000061800000001801f6c00000000000000000000444444444444444400000000000000004444444444444444,0x1,0x0,0x1,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ctx_g65_ok : ctxBeq ctx_g65 (BinarySearch.mkCtxD [] (pr G3 65) 65 11 1) = true := by decide +kernel
noncomputable def fg65 (h p : ℕ) : Bool := BinarySearch.chkFastD ctx_g65 11 1 h p
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g65_0_f : fg65 0x0 1 = false := by decide +kernel
lemma g65_0 : BinarySearch.chk [] (pr G3 65) 65 11 1 0x0 1 = false := BinarySearch.chk_of_chkFastD ctx_g65_ok g65_0_f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g65_1_f : fg65 0x3fbffffafeffeffbffffffbbfefeffefffffffbffffbfaffffffff 0 = false := by decide +kernel
lemma g65_1 : BinarySearch.chk [] (pr G3 65) 65 11 1 0x3fbffffafeffeffbffffffbbfefeffefffffffbffffbfaffffffff 0 = false := BinarySearch.chk_of_chkFastD ctx_g65_ok g65_1_f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g65_2_f : fg65 0x40500000000 0 = false := by decide +kernel
lemma g65_2 : BinarySearch.chk [] (pr G3 65) 65 11 1 0x40500000000 0 = false := BinarySearch.chk_of_chkFastD ctx_g65_ok g65_2_f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g65_3_f : fg65 0x100100000004000000000000000 0 = false := by decide +kernel
lemma g65_3 : BinarySearch.chk [] (pr G3 65) 65 11 1 0x100100000004000000000000000 0 = false := BinarySearch.chk_of_chkFastD ctx_g65_ok g65_3_f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g65_4_f : fg65 0x44010000000000000000000000000000 0 = false := by decide +kernel
lemma g65_4 : BinarySearch.chk [] (pr G3 65) 65 11 1 0x44010000000000000000000000000000 0 = false := BinarySearch.chk_of_chkFastD ctx_g65_ok g65_4_f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g65_5_f : fg65 0x100100400000000000000000000000000000000000000 0 = false := by decide +kernel
lemma g65_5 : BinarySearch.chk [] (pr G3 65) 65 11 1 0x100100400000000000000000000000000000000000000 0 = false := BinarySearch.chk_of_chkFastD ctx_g65_ok g65_5_f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g65_6_f : fg65 0x4000050000000000000000000000000000000000000000000000 0 = false := by decide +kernel
lemma g65_6 : BinarySearch.chk [] (pr G3 65) 65 11 1 0x4000050000000000000000000000000000000000000000000000 0 = false := BinarySearch.chk_of_chkFastD ctx_g65_ok g65_6_f
def gCs65 : List (ℕ × ℕ) := [(0x0,1),(0x3fbffffafeffeffbffffffbbfefeffefffffffbffffbfaffffffff,0),(0x40500000000,0),(0x100100000004000000000000000,0),(0x44010000000000000000000000000000,0),(0x100100400000000000000000000000000000000000000,0),(0x4000050000000000000000000000000000000000000000000000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gCv65 : mFull gCs65 = true := by decide +kernel
lemma gAl65 : ∀ p ∈ gCs65, BinarySearch.chk [] (pr G3 65) 65 11 1 p.1 p.2 = false := by
  intro p hp; simp only [gCs65, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact g65_0
  · exact g65_1
  · exact g65_2
  · exact g65_3
  · exact g65_4
  · exact g65_5
  · exact g65_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_65 : HasGrade 1 (65,11) := gradeFromFloor (t := 1) p_65 (by decide +kernel) (by decide +kernel) fun S sw hl => BinarySearch.rejectMinimum (Q := pr G3 65) (L := 12) (by decide +kernel) (by decide) (by decide) (fun e he => G3ok e (List.mem_of_mem_filter he)) sw hl p_65 gCs65 gCv65 gAl65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tr_12_6 : transferOK symBits6 (projectedWires [] 12) (projectedWires [] 6) 12 6 = true := by decide +kernel
lemma p_12 : Imp [] 12 10 := transportFloor tr_12_6 p_6
lemma g_12 : HasGrade 1 (12,10) := transportGrade tr_12_6 g_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tr_18_6 : transferOK symBits5 (projectedWires [] 18) (projectedWires [] 6) 18 6 = true := by decide +kernel
lemma p_18 : Imp [] 18 10 := transportFloor tr_18_6 p_6
lemma g_18 : HasGrade 1 (18,10) := transportGrade tr_18_6 g_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tr_24_6 : transferOK symBits3 (projectedWires [] 24) (projectedWires [] 6) 24 6 = true := by decide +kernel
lemma p_24 : Imp [] 24 10 := transportFloor tr_24_6 p_6
lemma g_24 : HasGrade 1 (24,10) := transportGrade tr_24_6 g_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tr_129_96 : transferOK symBits5 (projectedWires [] 129) (projectedWires [] 96) 129 96 = true := by decide +kernel
lemma p_129 : Imp [] 129 10 := transportFloor tr_129_96 p_96
lemma g_129 : HasGrade 1 (129,10) := transportGrade tr_129_96 g_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tr_160_65 : transferOK symBits5 (projectedWires [] 160) (projectedWires [] 65) 160 65 = true := by decide +kernel
lemma p_160 : Imp [] 160 11 := transportFloor tr_160_65 p_65
lemma g_160 : HasGrade 1 (160,11) := transportGrade tr_160_65 g_65
def P2 : List (ℕ × ℕ) := [(6,10),(12,10),(18,10),(24,10),(65,11),(96,10),(129,10),(160,11),(192,10)] ++ P3
lemma P2ok : ∀ e ∈ P2, Imp [] e.1 e.2 := consFloor p_6 (consFloor p_12 (consFloor p_18 (consFloor p_24 (consFloor p_65 (consFloor p_96 (consFloor p_129 (consFloor p_160 (consFloor p_192 (P3ok)))))))))
def G2 : List (ℕ × ℕ) := [(6,10),(12,10),(18,10),(24,10),(65,11),(96,10),(129,10),(160,11),(192,10)] ++ G3
lemma G2ok : ∀ e ∈ G2, HasGrade 1 e := consGrade g_6 (consGrade g_12 (consGrade g_18 (consGrade g_24 (consGrade g_65 (consGrade g_96 (consGrade g_129 (consGrade g_160 (consGrade g_192 (G3ok)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_1 : Imp [] 1 12 := mkP P2ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_1 : HasGrade 1 (1,12) := mkG G2ok p_1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_64 : Imp [] 64 12 := mkP P2ok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_64 : HasGrade 1 (64,12) := mkG G2ok p_64 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tr_32_1 : transferOK symBits5 (projectedWires [] 32) (projectedWires [] 1) 32 1 = true := by decide +kernel
lemma p_32 : Imp [] 32 12 := transportFloor tr_32_1 p_1
lemma g_32 : HasGrade 1 (32,12) := transportGrade tr_32_1 g_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tr_128_64 : transferOK symBits5 (projectedWires [] 128) (projectedWires [] 64) 128 64 = true := by decide +kernel
lemma p_128 : Imp [] 128 12 := transportFloor tr_128_64 p_64
lemma g_128 : HasGrade 1 (128,12) := transportGrade tr_128_64 g_64
def ctx_p2 : CtxD := ⟨0x3df76ebfe76ebcfbbdbaebef76ebef7aeb5f7bb74000001efbddeafbddf2e000000780000001ef76eb546abfd945fdcadfdc8bfb500001ac51fdcabfb91fda80001fd9b616bfb9080001fd9b0c3f750fdcc3000003f6b0000000000000000000000000000000000000000000000000000000000000000,0x1efbb75ff3b75e7ddedd75f7bb75f7bd75afbddba000000f7deef57deef970000003c0000000f7bb75aa355feca2fee56fee45fda80000d628fee55fdc8fed40000fecdb0b5fdc840000fecd861fba87ee61800001fb580000000000000000000000000000000000000000000000000000000000000003df76ebfe76ebcfbbdbaebef76ebef7aeb5f7bb74000001efbddeafbddf2e000000780000001ef76eb546abfd945fdcadfdc8bfb500001ac51fdcabfb91fda80001fd9b616bfb9080001fd9b0c3f750fdcc3000003f6b3333333333333333333333333333333333333333333333333333333333333333,0x42108421084210842108421084210,0x5eb7bdef7bdeb4a56b6a52d6b5652,0,[⟨0x1efbb75ff3b75e000000000000000000000000000000000000000000000000000000000000000000012a305c0002e0004e0005c00000000000c00018000c0000000c0000001800000000c00000180006000000000180000000000000000000000000000000000000000000000000000000000000000003df0003fe0003cf8000003e00003e000021f000000000010f80000f8000080000004000000000f0003546abfd945fdcadfdc8bfb5000000000000000000000000000000000000000000000000000000000000000000003333333333333333333333333333333300000000000000000000000000000000,0x4210800000021084000000000000,0x0,0x4210800000021084000000000000,3⟩,⟨0x1efbb7400000007ddedd74000000000000000000000000000000000000000000000000000000000001aa201200009000090001200000009420b00016000b0000000b0000001400000000a00000140005000000000140000000000000000000000000000000000000000000000000000000000000000003d07402007400083bd00e80f40000f4000007a000000000803d00003d00040000002000000010074035460000000000000000000000001ac51fdcabfb91fda80001fd98000000000000000000000000000000000000003333333333333333000000000000000033333333333333330000000000000000,0x4000042000020000210800000000,0x0,0x4000042000020000210800000000,3⟩,⟨0x1ff3b74000000000000000000000000000000000000000007deef90000000000000000f000000010480402402064040480800000000040204808040400000404800048080000004048020808020240800000811000000000000000000000000000000000000000000000000000000000000000001004ab5404a8000212a080044a80042a84002254000000200112a2119b20000000080000001e004a800608000040000c0000800000000004000008000000000001fd980108000080001fd980c00000fdcc3000003f6b2222222222222222222222222222222222222222222222222222222222222222,0x400004000800000400,0x0,0x400004000800000400,3⟩,⟨0x7ddedd01f7bb75f7bd75a00000000000000000000000000000000000000000000000800503c0001c0001c00038000000d6202c00058002c0000002c0130a07800400003c0000070001c000000000700000000000000000000000000000000000000000000000000000000000000000020802818002820c3a0a003083683083a835001a000000000800d00800d002000000000000000880283000abfd900000000000000000001ac40000000000000000000003616bfb9080001fd980000000000000000000003333333300000000333333330000000033333333000000003333333300000000,0x200040108001000200040000000,0x0,0x200040108001000200040000000,3⟩,⟨0x1f7bb740000000fbddba000000f000000000000000000000000000000000000040120200a8000a0001400000040080a80014000a0000000a01a08024000000012010402a000a800000000280000000000000000000000000000000000000000000000000000000000000000010440606040610221018828c34608420600c61170000001e4200e04200e000000001000000004440604008000045fdc8000000000000018011fdc800000000000000003610000000000000030c3f750fdcc00000000003333000033330000333300003333000033330000333300003333000033330000,0x10002100400000000002100020,0x0,0x10002100400000000002100020,3⟩,⟨0x1f7bd74000000000000007deef500000000000003c000000000000000010088000441004800092000000200044100900049000000480103011004000008808001120044010000001240000000000000000000000000000000000000000000000000000000000000000041104806104840884122021104a293248010812400000042948ca08405200000007800000002110480402000000000200000bfb5000000c00000200001fda80000000060600000800000003003f75000003000003f6b3030303030303030303030303030303030303030303030303030303030303030,0x802008400000000000108001,0x0,0x802008400000000000108001,3⟩,⟨0xfbddba00000007deef57deef970000000000000000000000000002c200261202e000580000000080261405c002c0000002c0801405c00000002c18600980026018000000b0000000000000000000000000000000000000000000000000000000000000000008222001822008110880404222004218010a519400000000318c88318c90e00000000000000002220010000000400002dfdc800000000020100002bfb90000000000003006bfb900000000030c00000000030000000003300330033003300330033003300330033003300330033003300330033003300,0x4210840108000080010042008400,0x0,0x4210840108000080010042008400,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ctx_p2_ok : ctxBeq ctx_p2 (mkCtxD0 [] (pr P2 2) 2 12) = true := by decide +kernel
noncomputable def f_p2 (t h p : ℕ) : Bool := chk0FastD ctx_p2 12 t h p
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_0_0 : f_p2 0 0x0 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_0_1 : f_p2 0 0x3fffffffffffffbbefbbffffbeebaebbefffffefbffbffffffffff 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_0_2 : f_p2 0 0x1040040000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_0_3 : f_p2 0 0x441000000000000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_0_4 : f_p2 0 0x51000000000000000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_0_5 : f_p2 0 0x11400000000000000000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_0_6 : f_p2 0 0x440000400000000000000000000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_0_7 : f_p2 0 0x4410000000000000000000000000000000000000 0 = false := by decide +kernel
def p2C0 : List (ℕ × ℕ) := [(0x0,1),(0x3fffffffffffffbbefbbffffbeebaebbefffffefbffbffffffffff,0),(0x1040040000000000,0),(0x441000000000000000000000,0),(0x51000000000000000000000000,0),(0x11400000000000000000000000000,0),(0x440000400000000000000000000000000000,0),(0x4410000000000000000000000000000000000000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2V0 : mFull p2C0 = true := by decide +kernel
lemma p2A0 : ∀ p ∈ p2C0, chk [] (pr P2 2) 2 12 0 p.1 p.2 = false := by
  intro p hp; simp only [p2C0, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact chk0_of_chk0FastD ctx_p2_ok p2_0_0
  · exact chk0_of_chk0FastD ctx_p2_ok p2_0_1
  · exact chk0_of_chk0FastD ctx_p2_ok p2_0_2
  · exact chk0_of_chk0FastD ctx_p2_ok p2_0_3
  · exact chk0_of_chk0FastD ctx_p2_ok p2_0_4
  · exact chk0_of_chk0FastD ctx_p2_ok p2_0_5
  · exact chk0_of_chk0FastD ctx_p2_ok p2_0_6
  · exact chk0_of_chk0FastD ctx_p2_ok p2_0_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_1_0 : f_p2 1 0x0 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_1_1 : f_p2 1 0x3fffffffffffffbbefbbffffbeebaebbefffffefbffbffffffffff 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_1_2 : f_p2 1 0x441000001040040000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_1_3 : f_p2 1 0x11451000000000000000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_1_4 : f_p2 1 0x4410440000400000000000000000000000000000 0 = false := by decide +kernel
def p2C1 : List (ℕ × ℕ) := [(0x0,1),(0x3fffffffffffffbbefbbffffbeebaebbefffffefbffbffffffffff,0),(0x441000001040040000000000,0),(0x11451000000000000000000000000,0),(0x4410440000400000000000000000000000000000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2V1 : mFull p2C1 = true := by decide +kernel
lemma p2A1 : ∀ p ∈ p2C1, chk [] (pr P2 2) 2 12 1 p.1 p.2 = false := by
  intro p hp; simp only [p2C1, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact chk0_of_chk0FastD ctx_p2_ok p2_1_0
  · exact chk0_of_chk0FastD ctx_p2_ok p2_1_1
  · exact chk0_of_chk0FastD ctx_p2_ok p2_1_2
  · exact chk0_of_chk0FastD ctx_p2_ok p2_1_3
  · exact chk0_of_chk0FastD ctx_p2_ok p2_1_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_2_f : f_p2 2 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_3_f : f_p2 3 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_4_f : f_p2 4 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_5_f : f_p2 5 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_6_f : f_p2 6 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_7_f : f_p2 7 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_8_f : f_p2 8 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_9_f : f_p2 9 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_10_f : f_p2 10 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_11_f : f_p2 11 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2_12_f : f_p2 12 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_2 : Imp [] 2 13 := by
  refine imp_of (E := []) (Q := pr P2 2) (Z := 2) (L := 13) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he => P2ok e (List.mem_of_mem_filter he)) (Or.inr fun t ht => ?_)
  interval_cases t
  · exact ⟨p2C0, p2V0, p2A0⟩
  · exact ⟨p2C1, p2V1, p2A1⟩
  · exact ⟨[(FF,1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact chk0_of_chk0FastD ctx_p2_ok p2_2_f⟩
  · exact ⟨[(FF,1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact chk0_of_chk0FastD ctx_p2_ok p2_3_f⟩
  · exact ⟨[(FF,1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact chk0_of_chk0FastD ctx_p2_ok p2_4_f⟩
  · exact ⟨[(FF,1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact chk0_of_chk0FastD ctx_p2_ok p2_5_f⟩
  · exact ⟨[(FF,1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact chk0_of_chk0FastD ctx_p2_ok p2_6_f⟩
  · exact ⟨[(FF,1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact chk0_of_chk0FastD ctx_p2_ok p2_7_f⟩
  · exact ⟨[(FF,1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact chk0_of_chk0FastD ctx_p2_ok p2_8_f⟩
  · exact ⟨[(FF,1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact chk0_of_chk0FastD ctx_p2_ok p2_9_f⟩
  · exact ⟨[(FF,1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact chk0_of_chk0FastD ctx_p2_ok p2_10_f⟩
  · exact ⟨[(FF,1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact chk0_of_chk0FastD ctx_p2_ok p2_11_f⟩
  · exact ⟨[(FF,1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact chk0_of_chk0FastD ctx_p2_ok p2_12_f⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tr_4_2 : transferOK symBits6 (projectedWires [] 4) (projectedWires [] 2) 4 2 = true := by decide +kernel
lemma p_4 : Imp [] 4 13 := transportFloor tr_4_2 p_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tr_8_2 : transferOK symBits3 (projectedWires [] 8) (projectedWires [] 2) 8 2 = true := by decide +kernel
lemma p_8 : Imp [] 8 13 := transportFloor tr_8_2 p_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tr_16_2 : transferOK symBits5 (projectedWires [] 16) (projectedWires [] 2) 16 2 = true := by decide +kernel
lemma p_16 : Imp [] 16 13 := transportFloor tr_16_2 p_2
lemma g_2 : HasGrade 1 (2,12) := gradeWeak p_2
lemma g_4 : HasGrade 1 (4,12) := gradeWeak p_4
lemma g_8 : HasGrade 1 (8,12) := gradeWeak p_8
lemma g_16 : HasGrade 1 (16,12) := gradeWeak p_16
def P1 : List (ℕ × ℕ) := [(1,12),(2,13),(4,13),(8,13),(16,13),(32,12),(64,12),(128,12)] ++ P2
lemma P1ok : ∀ e ∈ P1, Imp [] e.1 e.2 := consFloor p_1 (consFloor p_2 (consFloor p_4 (consFloor p_8 (consFloor p_16 (consFloor p_32 (consFloor p_64 (consFloor p_128 (P2ok))))))))
def G1 : List (ℕ × ℕ) := [(1,12),(2,12),(4,12),(8,12),(16,12),(32,12),(64,12),(128,12)] ++ G2
lemma G1ok : ∀ e ∈ G1, HasGrade 1 e := consGrade g_1 (consGrade g_2 (consGrade g_4 (consGrade g_8 (consGrade g_16 (consGrade g_32 (consGrade g_64 (consGrade g_128 (G2ok))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseFloor : Imp [] 0 15 := mkP P1ok (by decide +kernel)
def ctx_rt : CtxD := ⟨0x3fffffbfffffbefffffefbfffffbfffffbdfffffdfffffdefffffefffffef7fffff7bfffffbdeffffb556abfff55fffadfffabfff6fffdad55fffabfff5fffafffdfffb6d6bfff6afffdfffb6dbfff6fffdb6fffdbfff0000000000000000000000000000000000000000000000000000000000000000,0x1fffffdfffffdf7fffff7dfffffdfffffdefffffefffffef7fffff7fffff7bfffffbdfffffdef7fffdaab55fffaafffd6fffd5fffb7ffed6aafffd5fffafffd7ffefffdb6b5fffb57ffefffdb6dfffb7ffedb7ffedfff80000000000000000000000000000000000000000000000000000000000000003fffffbfffffbefffffefbfffffbfffffbdfffffdfffffdefffffefffffef7fffff7bfffffbdeffffb556abfff55fffadfffabfff6fffdad55fffabfff5fffafffdfffb6d6bfff6afffdfffb6dbfff6fffdb6fffdbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x1084210842108421084210842108421084210842108421084210842108421084210842108421084210,0x19cdf39ce739be739cdef7bdad6b5b17b5ef7bdef7b5ad8b5ad7b6318b62f49d293a529494a5294a52,0,[⟨0x1fffffdfffffdf000000000000000000000000000000000000000000000000000000000000000000012ab05c0002e0004e0005c00270000000c00018000c0006000c0000001800006000c00000180006000006000180000000000000000000000000000000000000000000000000000000000000000003ff8003ff8003efc000003f00003f000021f80001f800010fc0000fc000087e000043f0000200f8003556abfff55fffadfffabfff6fffc000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0x108421080000000000421084210842108421000000000000000000000000108400000000800000000,0x0,0x108421080000000000421084210842108421000000000000000000000000108400000000800000000,3⟩,⟨0x1fffffc00000007fffff7c000000000000000000000000000000000000000000000000000000000001aaa012000090000900012000480094a0b00016000b0005800b0000001400005000a00000140005000005000140000000000000000000000000000000000000000000000000000000000000000003f07c02007c00083ff00f80fc0000fc000007e00007e000803f00003f000401f800200fc0011007c035560000000000000000000000001ad55fffabfff5fffafffdfff800000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x108000004210800000421080000000000000084210842108420000000000100021000000040000000,0x0,0x108000004210800000421080000000000000084210842108420000000000100021000000040000000,3⟩,⟨0x1fffffc000000000000000000000000000000000000000007fffff000000001fffffc0f0000000104805024028640484809320280000402848090404920284058000480901202840580208091202c0b20484813000000000000000000000000000000000000000000000000000000000000000001004ab5504a8000212a080044a80042a84002254002234200112a2119ba0000893082155d81e004a800608000040000c0000800060000004000008000000020001fff801080000a0001fff80c00006fffc360001bfffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1000000800108000000000040100421000000802008420000000802000401000000000000001,0x0,0x1000000800108000000000040100421000000802008420000000802000401000000000000001,3⟩,⟨0x7fffff01fffffdfffffde00000000000000000000000000000000000000000000000800503c0001c0001c00038000e00d6a02c00058002c0016002c0134a0780241e003c0000070001c00001c000700000000000000000000000000000000000000000000000000000000000000000020803818003820c3e0e003083f83083f83d001e01001e000800f00800f00240078002003c008880383000abfff00000000000000000001ad400000000000000000000036d6bfff6afffdfff8000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x400004000042000000004210840000000084210800000001080000000008020000000002000000,0x0,0x400004000042000000004210840000000084210800000001080000000008020000000002000000,3⟩,⟨0x1fffffc0000000fffffefffffef000000000000000000000000000000000000040130280b8000b00016000580400a0b80016000b0005800b01a68026000098013013482e020b80000b0002c0000000000000000000000000000000000000000000000000000000000000000010440606040610221018828c3c608420600c611f0c611f1e4200e04200e002100701108038004440604008000055fff8000000000000018015fff8000000000000000036d0000000000000036dbfff6fffc0000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x100021000210840108400004000002100000080000042000001004210800000000084000000100000,0x0,0x100021000210840108400004000002100000080000042000001004210800000000084000000100000,3⟩,⟨0x1fffffc000000000000007fffff00000003fffffbc00000000000000001008a00045100491009600250020004510092204b0025004a0103011234045008a080411600450d00490812c0000000000000000000000000000000000000000000000000000000000000000041104806104840884122021104a29364801081241080c442948da08405200c626b7842021802110480402000000000200002bfff000000c00000200005fff8000000006060000680000000301bfff00001b00001bffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x100001080210802108001000010002000020000200040000401004010840000000000210000000400,0x0,0x100001080210802108001000010002000020000200040000401004010840000000000210000000400,3⟩,⟨0xfffffe00000007fffff7fffff78000000000000000000000000002c200261202e000580016000080261405c002c0016002c0801405c00016002c1a60098002609a02e000b0000000000000000000000000000000000000000000000000000000000000000008222101822108110884404222104218110a519c82109080318c9c318c9cf10840c00842060402221010000000400002dfff800000000020100002bfff0000000000003006bfff00000000036c000000001b6fffc0000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x8420084200042100020000200000008400004000000108000084200042000000080200000008000,0x0,0x8420084200042100020000200000008400004000000108000084200042000000080200000008000,3⟩,⟨0xfffffe000000000000003fffff81fffffde000000000000130801180011900251009c00020118002320129009c0130020002311009c013010c0453011841011cc04a0000000000000000000000000000000000000000000000000000000000000000020891001891020442441010891010851080844888c55a8004221404220c10a534e00319973c008910010000001000000000200006fffc01040000000040002fffc00000c0000062fffc00006180006000186fffd8000cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x8420084010042008000080000800008001000010000100020080210042000000004010000000020,0x0,0x8420084010042008000080000800008001000010000100020080210042000000004010000000020,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ctx_rt_ok : ctxBeq ctx_rt (BinarySearch.mkCtxD [] (pr G1 0) 0 15 1) = true := by decide +kernel
noncomputable def frt (h p : ℕ) : Bool := BinarySearch.chkFastD ctx_rt 15 1 h p
noncomputable def frtd (h1 ph d1 h2 : ℕ) : Bool := BinarySearch.chk2D ctx_rt 15 1 h1 ph d1 h2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_0_f : frt 0x0 1 = false := by decide +kernel
lemma rt_0 : BinarySearch.chk [] (pr G1 0) 0 15 1 0x0 1 = false := BinarySearch.chk_of_chkFastD ctx_rt_ok rt_0_f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_1_f : frt 0x40000 0 = false := by decide +kernel
lemma rt_1 : BinarySearch.chk [] (pr G1 0) 0 15 1 0x40000 0 = false := BinarySearch.chk_of_chkFastD ctx_rt_ok rt_1_f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_2_0 : frtd 0x4000000000000000 0 0 FF = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_2_1 : frtd 0x4000000000000000 0 1 FF = false := by decide +kernel
lemma rt_2 : BinarySearch.chk [] (pr G1 0) 0 15 1 0x4000000000000000 0 = false := by
  refine BinarySearch.chk_of_chk2D ctx_rt_ok (D := [0, 1]) (M2 := m2_1) (Or.inr rfl) m2_1_cov ?_
  intro d1 hd1 H2 hH; simp only [m2_1, List.mem_singleton] at hH; subst hH
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1; rcases hd1 with rfl | rfl
  · exact rt_2_0
  · exact rt_2_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_3_0 : frtd 0x400000000000000000 0 0 FF = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_3_1 : frtd 0x400000000000000000 0 1 FF = false := by decide +kernel
lemma rt_3 : BinarySearch.chk [] (pr G1 0) 0 15 1 0x400000000000000000 0 = false := by
  refine BinarySearch.chk_of_chk2D ctx_rt_ok (D := [0, 1]) (M2 := m2_1) (Or.inr rfl) m2_1_cov ?_
  intro d1 hd1 H2 hH; simp only [m2_1, List.mem_singleton] at hH; subst hH
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1; rcases hd1 with rfl | rfl
  · exact rt_3_0
  · exact rt_3_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_4_0 : frtd 0x400000000000000000000000000000000000000 0 0 FF = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_4_1 : frtd 0x400000000000000000000000000000000000000 0 1 FF = false := by decide +kernel
lemma rt_4 : BinarySearch.chk [] (pr G1 0) 0 15 1 0x400000000000000000000000000000000000000 0 = false := by
  refine BinarySearch.chk_of_chk2D ctx_rt_ok (D := [0, 1]) (M2 := m2_1) (Or.inr rfl) m2_1_cov ?_
  intro d1 hd1 H2 hH; simp only [m2_1, List.mem_singleton] at hH; subst hH
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1; rcases hd1 with rfl | rfl
  · exact rt_4_0
  · exact rt_4_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_5_0_0 : frtd 0x1000000000000000000000000000000000000000000000000 0 0 s3_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_5_0_1 : frtd 0x1000000000000000000000000000000000000000000000000 0 0 s3_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_5_0_2 : frtd 0x1000000000000000000000000000000000000000000000000 0 0 s3_2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_5_1_0 : frtd 0x1000000000000000000000000000000000000000000000000 0 1 s3_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_5_1_1 : frtd 0x1000000000000000000000000000000000000000000000000 0 1 s3_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_5_1_2 : frtd 0x1000000000000000000000000000000000000000000000000 0 1 s3_2 = false := by decide +kernel
lemma rt_5 : BinarySearch.chk [] (pr G1 0) 0 15 1 0x1000000000000000000000000000000000000000000000000 0 = false := by
  refine BinarySearch.chk_of_chk2D ctx_rt_ok (D := [0, 1]) (M2 := m2_3) (Or.inr rfl) m2_3_cov ?_
  intro d1 hd1 H2 hH
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1
  simp only [m2_3, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hd1 with rfl | rfl <;> rcases hH with rfl | rfl | rfl
  · exact rt_5_0_0
  · exact rt_5_0_1
  · exact rt_5_0_2
  · exact rt_5_1_0
  · exact rt_5_1_1
  · exact rt_5_1_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_6_0_0 : frtd 0x10000000000000000000000000000000000000000000 0 0 s3_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_6_0_1 : frtd 0x10000000000000000000000000000000000000000000 0 0 s3_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_6_0_2 : frtd 0x10000000000000000000000000000000000000000000 0 0 s3_2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_6_1_0 : frtd 0x10000000000000000000000000000000000000000000 0 1 s3_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_6_1_1 : frtd 0x10000000000000000000000000000000000000000000 0 1 s3_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_6_1_2 : frtd 0x10000000000000000000000000000000000000000000 0 1 s3_2 = false := by decide +kernel
lemma rt_6 : BinarySearch.chk [] (pr G1 0) 0 15 1 0x10000000000000000000000000000000000000000000 0 = false := by
  refine BinarySearch.chk_of_chk2D ctx_rt_ok (D := [0, 1]) (M2 := m2_3) (Or.inr rfl) m2_3_cov ?_
  intro d1 hd1 H2 hH
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1
  simp only [m2_3, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hd1 with rfl | rfl <;> rcases hH with rfl | rfl | rfl
  · exact rt_6_0_0
  · exact rt_6_0_1
  · exact rt_6_0_2
  · exact rt_6_1_0
  · exact rt_6_1_1
  · exact rt_6_1_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_7_0_0 : frtd 0x4000000 0 0 s3_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_7_0_1 : frtd 0x4000000 0 0 s3_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_7_0_2 : frtd 0x4000000 0 0 s3_2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_7_1_0 : frtd 0x4000000 0 1 s3_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_7_1_1 : frtd 0x4000000 0 1 s3_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_7_1_2 : frtd 0x4000000 0 1 s3_2 = false := by decide +kernel
lemma rt_7 : BinarySearch.chk [] (pr G1 0) 0 15 1 0x4000000 0 = false := by
  refine BinarySearch.chk_of_chk2D ctx_rt_ok (D := [0, 1]) (M2 := m2_3) (Or.inr rfl) m2_3_cov ?_
  intro d1 hd1 H2 hH
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1
  simp only [m2_3, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hd1 with rfl | rfl <;> rcases hH with rfl | rfl | rfl
  · exact rt_7_0_0
  · exact rt_7_0_1
  · exact rt_7_0_2
  · exact rt_7_1_0
  · exact rt_7_1_1
  · exact rt_7_1_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_8_0_0 : frtd 0x400000000000000000000000000000000000000000 0 0 s3_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_8_0_1 : frtd 0x400000000000000000000000000000000000000000 0 0 s3_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_8_0_2 : frtd 0x400000000000000000000000000000000000000000 0 0 s3_2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_8_1_0 : frtd 0x400000000000000000000000000000000000000000 0 1 s3_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_8_1_1 : frtd 0x400000000000000000000000000000000000000000 0 1 s3_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_8_1_2 : frtd 0x400000000000000000000000000000000000000000 0 1 s3_2 = false := by decide +kernel
lemma rt_8 : BinarySearch.chk [] (pr G1 0) 0 15 1 0x400000000000000000000000000000000000000000 0 = false := by
  refine BinarySearch.chk_of_chk2D ctx_rt_ok (D := [0, 1]) (M2 := m2_3) (Or.inr rfl) m2_3_cov ?_
  intro d1 hd1 H2 hH
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1
  simp only [m2_3, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hd1 with rfl | rfl <;> rcases hH with rfl | rfl | rfl
  · exact rt_8_0_0
  · exact rt_8_0_1
  · exact rt_8_0_2
  · exact rt_8_1_0
  · exact rt_8_1_1
  · exact rt_8_1_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_9_0_0 : frtd 0x4000000000000000000 0 0 s3_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_9_0_1 : frtd 0x4000000000000000000 0 0 s3_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_9_0_2 : frtd 0x4000000000000000000 0 0 s3_2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_9_1_0 : frtd 0x4000000000000000000 0 1 s3_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_9_1_1 : frtd 0x4000000000000000000 0 1 s3_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_9_1_2 : frtd 0x4000000000000000000 0 1 s3_2 = false := by decide +kernel
lemma rt_9 : BinarySearch.chk [] (pr G1 0) 0 15 1 0x4000000000000000000 0 = false := by
  refine BinarySearch.chk_of_chk2D ctx_rt_ok (D := [0, 1]) (M2 := m2_3) (Or.inr rfl) m2_3_cov ?_
  intro d1 hd1 H2 hH
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1
  simp only [m2_3, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hd1 with rfl | rfl <;> rcases hH with rfl | rfl | rfl
  · exact rt_9_0_0
  · exact rt_9_0_1
  · exact rt_9_0_2
  · exact rt_9_1_0
  · exact rt_9_1_1
  · exact rt_9_1_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_10_0_0 : frtd 0x10000000000000000000000000000000 0 0 s3_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_10_0_1 : frtd 0x10000000000000000000000000000000 0 0 s3_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_10_0_2 : frtd 0x10000000000000000000000000000000 0 0 s3_2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_10_1_0 : frtd 0x10000000000000000000000000000000 0 1 s3_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_10_1_1 : frtd 0x10000000000000000000000000000000 0 1 s3_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt_10_1_2 : frtd 0x10000000000000000000000000000000 0 1 s3_2 = false := by decide +kernel
lemma rt_10 : BinarySearch.chk [] (pr G1 0) 0 15 1 0x10000000000000000000000000000000 0 = false := by
  refine BinarySearch.chk_of_chk2D ctx_rt_ok (D := [0, 1]) (M2 := m2_3) (Or.inr rfl) m2_3_cov ?_
  intro d1 hd1 H2 hH
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1
  simp only [m2_3, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hd1 with rfl | rfl <;> rcases hH with rfl | rfl | rfl
  · exact rt_10_0_0
  · exact rt_10_0_1
  · exact rt_10_0_2
  · exact rt_10_1_0
  · exact rt_10_1_1
  · exact rt_10_1_2
def firstCases : List (ℕ × ℕ) := [(0x0,1),(0x40000,0),(0x4000000000000000,0),(0x400000000000000000,0),(0x400000000000000000000000000000000000000,0),(0x1000000000000000000000000000000000000000000000000,0),(0x10000000000000000000000000000000000000000000,0),(0x4000000,0),(0x400000000000000000000000000000000000000000,0),(0x4000000000000000000,0),(0x10000000000000000000000000000000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma casesCover : mFullGroup rootSyms (projectedWires [] 0) firstCases = true := by decide +kernel
lemma allFirst : ∀ p ∈ firstCases, BinarySearch.chk [] (pr G1 0) 0 15 1 p.1 p.2 = false := by
  intro p hp; simp only [firstCases, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rt_0
  · exact rt_1
  · exact rt_2
  · exact rt_3
  · exact rt_4
  · exact rt_5
  · exact rt_6
  · exact rt_7
  · exact rt_8
  · exact rt_9
  · exact rt_10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma signedImpossible (S : Finset ℕ) (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 15 1 S) : False := BinarySearch.rejectMinimumGroup rootSyms_ok (Q := pr G1 0) (L := 16) (by decide +kernel) (by decide) (by decide) (fun e he => G1ok e (List.mem_of_mem_filter he)) sw hl baseFloor firstCases casesCover allFirst
end cert
end PEqualNP.Outside.L_meta_52618

open PEqualNP.Outside.L_meta_52618 in
theorem PEqualNP.Outside.L_meta_52618 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg one hf
  by_cases size : 16 ≤ gates.length
  · exact ⟨CC, 23, by simp [CC], size, fun x => (CC_f x).trans (dec_f x).symm⟩
  · have hD : PEqualNP.MetaComplexity.FanInTwo ⟨gates, o⟩ := by
      intro g h
      refine ⟨?_, (hg g h).2⟩
      rcases (hg g h).1 with e | e | e <;> simp [e]
    obtain ⟨q, u, hq, hu, st⟩ := stepsBridge ⟨gates, o⟩ hD (fun x => (hf x).trans (dec_f x))
    change q ≤ gates.length at hq
    change u ≤ countNot gates at hu
    obtain ⟨gs, out, hm, hlen, eval⟩ := compareShort (by omega) hq (hu.trans (countNotAtMostOne gates one)) st baseFloor signedImpossible
    exact ⟨gs, out, hm, hlen, fun x => (eval x).trans (dec_f x).symm⟩
