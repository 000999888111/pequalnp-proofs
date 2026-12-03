import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch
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
def conjugateStock (m : ℕ) (S : Set ℕ) : Set ℕ := (fun v => v ^^^ m) '' S

lemma inConjugate {m x : ℕ} {S : Set ℕ} (hx : x∈S) : x ^^^ m ∈ conjugateStock m S := ⟨x,hx,rfl⟩

lemma conjugateInsert (m x : ℕ) (S : Set ℕ) :
    conjugateStock m (insert x S) = insert (x ^^^ m) (conjugateStock m S) := Set.image_insert_eq

def MaskedWire (m x : ℕ) : Prop := ∀ i, m.testBit i=false → x.testBit i=false

lemma maskAnd (x m : ℕ) : MaskedWire m (x &&& m) := by
  intro i off
  simp [Nat.testBit_and,off]

lemma maskOp {m a b : ℕ} (d : Bool) (ha : MaskedWire m a) (hb : MaskedWire m b) : MaskedWire m (op d a b) := by
  intro i off
  cases d <;> simp [op_bit,ha i off,hb i off]

lemma maskNot {m a : ℕ} (ha : MaskedWire m a) : MaskedWire m (a ^^^ m) := by
  intro i off
  simp [Nat.testBit_xor,ha i off,off]

lemma negOpWithin {m a b : ℕ} (d : Bool) (ha : MaskedWire m a) (hb : MaskedWire m b) :
    op d a b ^^^ m = op (!d) (a ^^^ m) (b ^^^ m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases h : m.testBit i with
  | false => cases d <;> simp [op_bit,Nat.testBit_xor,h,ha i h,hb i h]
  | true => cases d <;> cases x : a.testBit i <;> cases y : b.testBit i <;> simp [op_bit,Nat.testBit_xor,h,x,y]

lemma Sol.conjugate {m T q : ℕ} {S : Set ℕ} (h : Sol Z0 m T q S) :
    (∀ x∈S, MaskedWire m x) → Sol Z0 m (T ^^^ m) q (conjugateStock m S) := by
  induction h with
  | done present => exact fun _ => .done (inConjugate present)
  | @un q S a present _ ih =>
    intro bound
    apply Sol.un (a:=a ^^^ m) (inConjugate present)
    rw [←conjugateInsert]
    apply ih
    rintro x (rfl | hx)
    · exact maskNot (bound a present)
    · exact bound x hx
  | @bi q S d a b ha hb _ _ ih =>
    intro bound
    apply Sol.bi (d:=!d) (a:=a ^^^ m) (b:=b ^^^ m) (inConjugate ha) (inConjugate hb) (al0 _ _ _)
    rw [←negOpWithin d (bound a ha) (bound b hb),←conjugateInsert]
    apply ih
    rintro x (rfl | hx)
    · exact maskOp d (bound a ha) (bound b hb)
    · exact bound x hx

lemma Sol.appendInverter {m T q : ℕ} {S : Set ℕ} (h : Sol Z0 m T q S) : Sol Z0 m (T ^^^ m) (q+1) S := by
  induction h with
  | done present => exact .un present (.done (Set.mem_insert _ _))
  | un present _ ih => exact .un present ih
  | bi ha hb ok _ ih => exact .bi ha hb ok ih

inductive PositiveTrace (T : ℕ) : ℕ → Set ℕ → Prop
  | stop {q S} : T∈S → PositiveTrace T q S
  | gate {q S} (d : Bool) (a b : ℕ) : a∈S → b∈S → PositiveTrace T q (insert (op d a b) S) → PositiveTrace T (q+1) S

lemma PositiveTrace.enlarge {T q : ℕ} {S : Set ℕ} (h : PositiveTrace T q S) :
    ∀ {U : Set ℕ}, S⊆U → PositiveTrace T q U := by
  induction h with
  | stop present => exact fun sub => .stop (sub present)
  | gate d a b ha hb _ ih => exact fun sub => .gate d a b (sub ha) (sub hb) (ih (Set.insert_subset_insert sub))

lemma PositiveTrace.live {m T q : ℕ} {S : Set ℕ} (h : PositiveTrace T q S) :
    ∃ k≤q, ∃ U : Finset ℕ, (U : Set ℕ) ⊆ S ∧ Live Z0 m T k 0 U := by
  induction h with
  | stop present => exact ⟨0,by omega,{T},by simpa using present,.stop⟩
  | @gate q S d a b ha hb _ ih =>
    obtain ⟨k,hk,U,sub,trace⟩ := ih
    by_cases used : op d a b ∈ U
    · by_cases equal : a=b
      · subst b; rw [op_self] at sub
        exact ⟨k,by omega,U,fun x hx => (sub hx).elim (fun e => e ▸ ha) id,trace⟩
      refine ⟨k+1,by omega,insert a (insert b (U.erase (op d a b))),?_,.bi equal (al0 d a b) (by rwa [Finset.insert_erase used])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨member,different⟩
      · exact ha
      · exact hb
      · exact (sub member).resolve_left different
    · exact ⟨k,by omega,U,fun x hx => (sub hx).resolve_left (fun e => used (e ▸ hx)),trace⟩

lemma Live.orderedBits {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) :
    t=0 → ∀ i j, (∀ w∈S, w.testBit i=true → w.testBit j=true) → T.testBit i=true → T.testBit j=true := by
  induction h with
  | stop => exact fun _ i j larger => larger T (Finset.mem_singleton_self _)
  | un _ _ => intro h; omega
  | @bi k t d a b U _ _ _ ih =>
    intro pure i j larger
    apply ih pure i j
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hu
    · have left := larger a (by simp)
      have right := larger b (by simp)
      cases d <;> simp [op_bit] <;> tauto
    · exact larger w (by simp [hu])

lemma uniqueChangingWire {m T k q lo hi : ℕ} {U : Finset ℕ} (hl : Live Z0 m T k 0 (insert q U))
    (down : T.testBit lo=true) (up : T.testBit hi=false)
    (others : ∀ w∈U, w.testBit lo=false ∧ w.testBit hi=true) : q=T := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases hq : q.testBit i <;> cases hT : T.testBit i
  · rfl
  · have order := hl.orderedBits rfl i hi (by
      intro w member atI
      rcases Finset.mem_insert.mp member with rfl | hu
      · simp [hq] at atI
      · exact (others w hu).2) hT
    simp [up] at order
  · have order := hl.orderedBits rfl lo i (by
      intro w member atLo
      rcases Finset.mem_insert.mp member with rfl | hu
      · exact hq
      · simp [(others w hu).1] at atLo) down
    simp [hT] at order
  · rfl

lemma Live.oneInversionPredecessor {m T k t lo hi : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (down : T.testBit lo=true) (up : T.testBit hi=false) :
    t=1 → (∀ w∈S, MaskedWire m w ∧ w.testBit lo=false ∧ w.testBit hi=true) →
    ∃ q, q+1≤k ∧ PositiveTrace T q (conjugateStock m (S : Set ℕ)) := by
  induction hl with
  | stop => intro h; omega
  | @un k t a U rest _ =>
    intro h bounds
    have zero : t=0 := by omega
    subst t
    have equal := uniqueChangingWire rest down up (fun w hw => (bounds w (by simp [hw])).2)
    exact ⟨0,by omega,.stop (equal ▸ inConjugate (m:=m) (x:=a) (S:=((insert a U : Finset ℕ) : Set ℕ)) (by simp))⟩
  | @bi k t d a b U _ _ _ ih =>
    intro one bounds
    have left := bounds a (by simp)
    have right := bounds b (by simp)
    obtain ⟨q,hq,plan⟩ := ih one (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hu
      · exact ⟨maskOp d left.1 right.1,by cases d <;> simp [op_bit,left.2.1,right.2.1],by cases d <;> simp [op_bit,left.2.2,right.2.2]⟩
      · exact bounds x (by simp [hu]))
    refine ⟨q+1,by omega,.gate (!d) (a^^^m) (b^^^m) (inConjugate (by simp)) (inConjugate (by simp)) (plan.enlarge ?_)⟩
    rintro v ⟨x,hx,rfl⟩
    rcases Finset.mem_insert.mp hx with rfl | hu
    · exact Or.inl (negOpWithin d left.1 right.1)
    · exact Or.inr (inConjugate (by simp [hu]))

def orientWire (m : ℕ) (positive : Bool) (x : ℕ) : ℕ := bif positive then x else x ^^^ m
def orientedInputs (m : ℕ) (sign : ℕ → Bool) (S : Set ℕ) : Set ℕ := (fun x => orientWire m (sign x) x) '' S

lemma orientGate {m a b : ℕ} (d s : Bool) (ha : MaskedWire m a) (hb : MaskedWire m b) :
    orientWire m s (op d a b) = op (bif s then d else !d) (orientWire m s a) (orientWire m s b) := by
  cases s with
  | false => exact negOpWithin d ha hb
  | true => rfl

lemma Min.orientedTree {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (minimum : Min R m T k t S) :
    (∀ w∈S, MaskedWire m w) → S.card+t=k+1 → ∃ sign : ℕ → Bool, PositiveTrace T (k-t) (orientedInputs m sign (S : Set ℕ)) := by
  obtain ⟨trace,least⟩ := minimum
  induction trace with
  | stop =>
    intro _ _
    exact ⟨fun _ => true,.stop ⟨T,by simp,rfl⟩⟩
  | @un k t a U trace ih =>
    intro bounded tight
    obtain ⟨outside,_,tailTight,tailMin⟩ := un_tight trace least tight
    obtain ⟨sign,plan⟩ := ih tailMin.2 (by
      intro x member
      rcases Finset.mem_insert.mp member with rfl | hx
      · exact maskNot (bounded a (by simp))
      · exact bounded x (by simp [hx])) tailTight
    let fresh := fun x => if x=a then !(sign (a ^^^ m)) else sign x
    have atA : orientWire m (fresh a) a = orientWire m (sign (a ^^^ m)) (a ^^^ m) := by
      simp only [fresh,if_pos rfl]
      cases sign (a ^^^ m) <;> simp [orientWire,Nat.xor_assoc]
    refine ⟨fresh,?_⟩
    rw [show k+1-(t+1)=k-t by omega]
    apply plan.enlarge
    rintro _ ⟨w,hw,rfl⟩
    rcases Finset.mem_insert.mp hw with rfl | hu
    · exact ⟨a,by simp,atA⟩
    · have ne : w≠a := fun eq => outside (eq ▸ hu)
      exact ⟨w,by simp [hu],by simp [fresh,ne]⟩
  | @bi k t d a b U distinct ok trace ih =>
    intro bounded tight
    obtain ⟨outA,outB,_,tailTight,tailMin⟩ := bi_tight distinct ok trace least tight
    have ha := bounded a (by simp)
    have hb := bounded b (by simp)
    obtain ⟨sign,plan⟩ := ih tailMin.2 (by
      intro x member
      rcases Finset.mem_insert.mp member with rfl | hx
      · exact maskOp d ha hb
      · exact bounded x (by simp [hx])) tailTight
    let s := sign (op d a b)
    let fresh := fun x => if x=a ∨ x=b then s else sign x
    let q := bif s then d else !d
    have tk := tailMin.size.2
    refine ⟨fresh,?_⟩
    rw [show k+1-t=(k-t)+1 by omega]
    apply PositiveTrace.gate q (orientWire m s a) (orientWire m s b)
    · exact ⟨a,by simp,by simp [fresh]⟩
    · exact ⟨b,by simp,by simp [fresh]⟩
    apply plan.enlarge
    rintro _ ⟨w,hw,rfl⟩
    rcases Finset.mem_insert.mp hw with rfl | hu
    · exact Or.inl (orientGate d s ha hb)
    · have na : w≠a := fun eq => outA (eq ▸ hu)
      have nb : w≠b := fun eq => outB (eq ▸ hu)
      exact Or.inr ⟨w,by simp [hu],by simp [fresh,na,nb]⟩

lemma PositiveTrace.signedSolution {m T k : ℕ} {S : Set ℕ} (h : PositiveTrace T k S) : Sol Z0 m T k S := by
  induction h with
  | stop mem => exact .done mem
  | gate d a b ha hb _ ih => exact .bi ha hb (al0 d a b) ih

lemma addInputNegations {m T : ℕ} (U : Finset ℕ) : ∀ {q : ℕ} {S : Set ℕ}, (U : Set ℕ)⊆S →
    Sol Z0 m T q (S ∪ conjugateStock m (U : Set ℕ)) → Sol Z0 m T (q+U.card) S := by
  induction U using Finset.induction_on with
  | empty =>
    intro q S _ h
    simpa [conjugateStock] using h
  | @insert a U fresh ih =>
    intro q S members h
    rw [Finset.card_insert_of_notMem fresh,←Nat.add_assoc]
    apply Sol.un (a:=a) (members (by simp))
    apply ih (fun x hx => Or.inr (members (by simp [hx])))
    apply h.mono le_rfl
    rintro x (hs | ⟨v,hv,rfl⟩)
    · exact Or.inl (Or.inr hs)
    · rcases Finset.mem_insert.mp hv with rfl | hu
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨v,hu,rfl⟩

lemma Min.readOnceSignedBudget {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (minimum : Min R m T k t S)
    (bounded : ∀ w∈S, MaskedWire m w) (tight : S.card+t=k+1) :
    ∃ sign : ℕ → Bool, PositiveTrace T (k-t) (orientedInputs m sign (S : Set ℕ)) ∧
      t≤(S.filter (fun w => sign w=false)).card ∧ t≤(S.filter (fun w => ¬sign w=false)).card+1 := by
  obtain ⟨sign,tree⟩ := minimum.orientedTree bounded tight
  let negative := S.filter (fun w => sign w=false)
  let positive := S.filter (fun w => ¬sign w=false)
  have negSub : (negative : Set ℕ)⊆S := fun _ h => (Finset.mem_filter.mp h).1
  have posSub : (positive : Set ℕ)⊆S := fun _ h => (Finset.mem_filter.mp h).1
  have a : Sol Z0 m T ((k-t)+negative.card) (S : Set ℕ) := by
    apply addInputNegations negative negSub
    apply tree.signedSolution.mono le_rfl
    rintro _ ⟨w,hw,rfl⟩
    cases h : sign w with
    | true => exact Or.inl (by simpa [orientWire,h] using hw)
    | false => exact Or.inr ⟨w,Finset.mem_filter.mpr ⟨hw,h⟩,by simp [orientWire,h]⟩
  have b : Sol Z0 m (T ^^^ m) ((k-t)+positive.card) (S : Set ℕ) := by
    apply addInputNegations positive posSub
    have other := (tree.signedSolution (m:=m)).conjugate (by
      rintro _ ⟨w,hw,rfl⟩
      cases h : sign w <;> simp only [orientWire,h,Bool.cond_true,Bool.cond_false]
      · exact maskNot (bounded w hw)
      · exact bounded w hw)
    apply other.mono le_rfl
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    cases h : sign w with
    | false => exact Or.inl (by simpa [orientWire,h,Nat.xor_assoc] using hw)
    | true => exact Or.inr ⟨w,Finset.mem_filter.mpr ⟨hw,by simp [h]⟩,by simp [orientWire,h]⟩
  have b' : Sol Z0 m T ((k-t)+positive.card+1) (S : Set ℕ) := by simpa [Nat.xor_assoc] using b.appendInverter
  have minSize {q : ℕ} (h : Sol Z0 m T q (S : Set ℕ)) : k≤q := by
    by_contra small
    exact minimum.2 q (by omega) (h.mono le_rfl (sub_C _ _))
  have first := minSize a
  have second := minSize b'
  have tk := minimum.size.2
  exact ⟨sign,tree,by change t≤negative.card;omega,by change t≤positive.card+1;omega⟩

lemma Min.readOnceInverters {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (minimum : Min R m T k t S)
    (bounded : ∀ w∈S, MaskedWire m w) (tight : S.card+t=k+1) : t+t≤S.card+1 := by
  obtain ⟨sign,_,first,second⟩ := minimum.readOnceSignedBudget bounded tight
  have total := Finset.card_filter_add_card_filter_not (s:=S) (fun w => sign w=false)
  omega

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
def bigNat_0 : Nat := (((((((((0x1ffbff5ffadbff5ffd*2^72+0x6d5ffadaffeadaaabf)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5577fbb)*2^72+0xaf5eebdb75edbb6dff)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^18)-1)*2^128)
def bigNat_1 : Nat := ((((0x400801400a480*2^72+0x1400525400a4a002a4)*2^72+0xaaa80200a00a001500)*2^72+0x500a48802928044955)*(1<<<381))
def bigNat_2 : Nat := ((((0x8044*2^72+0x50a114248a12449200)*2^72+0x201112000048000140)*2^72+0x88a000044480001)*2^146)
def bigNat_3 : Nat := ((((((((((((((((((0x16bbd716ba5bd7135d*2^72+0x2d56ba5afaea5aaaaa)*2^72+0xeeb89bafb716dc57a5)*2^72+0xba5e96abdcb5577f83)*2^72+0xa05ee81b75edbb6dff)*2^72+0xdfe0ec000037fffe80)*2^72+0x775ffffbbb7ffff)*2^18)-1)*2^128)*2^72+0xffc00006ffc0004)*2^72+0x31000063ff88622200)*2^72+0x3fe0003ffc5ff00086)*2^72+0xe00018ff70c45ca606)*2^72+0x8039a024c392649297)*2^72+0x2c81b294a24a53aa52)*2^72+0xb08cc2958e664a5659)*2^72+0x4acbaaaaaaaaaaaaaa)*2^72+0xaaaaaaaaaaaaaaaaaa)
def bigNat_4 : Nat := ((((((((((((((((((0x1b5aeb5f58caeb5fad*2^72+0x655f58ca9d6acaaab5)*2^72+0x6b5af58feb456d6dac)*2^72+0xbbb632b5dd95577fb8)*2^72+0x2f40ebdb740dbb6dff)*2^72+0xdfee0dffffb00000bf)*2^72+0xfff77400003bb7ffff)*2^18)-1)*2^128)*2^72+0x7fe300007ff1)*2^72+0x847fe3080023088800)*2^72+0x3fe3ffd0001fe30)*2^72+0xeff8c20076111c5a60)*2^72+0x1d0287495024a9216b)*2^72+0x1b181161dcc58a502c)*2^72+0x6755516360aa858da8)*2^72+0xb1b5cccccccccccccc)*2^72+0xcccccccccccccccccc)
def bigNat_5 : Nat := ((((((((((((((((((0x1ceb1d1cea139d5474*2^72+0x6c1cea12f3a0d8283b)*2^72+0xace8dea93d16f55a8d)*2^72+0x8b7a84af45b0517fbb)*2^72+0x805e0bc305e1830c00)*2^72+0x1feee0000037fffebf)*2^72+0xfff075ffff83b00001)*2^18)-1)*2^128)*2^72+0x7fe0007fe80ffd0001)*2^72+0xb07fe80bff8360a0ff)*2^72+0x8003fe80001ff40036)*2^72+0xffa02ff06c1416cea)*2^72+0x1582b0c15860c35b0)*2^72+0x55ba85b92a96ecbab7)*2^72+0x5bc195bab60cd6eac2)*2^72+0xdd5ef0f0f0f0f0f0f0)*2^72+0xf0f0f0f0f0f0f0f0f0)
def bigNat_6 : Nat := ((((((((((((((((0xeb9d72cb841d72f5c*2^72+0xa00eb96c52e06d401e)*2^72+0xe7b97384e723bcb794)*2^72+0x9de5b1b44da813fdd)*2^72+0xd78005ec02f601b000)*2^72+0xff776ffffc000005f)*2^72+0xfffb82ffffdc1bffff)*2^147)*2^72+0x7feffd00000ffd7ff4)*2^72+0x7feb6000036a00ff)*2^72+0xbfe80000001ff5fe80)*2^72+0xffad80006d401b8ae)*2^72+0xac002d6016b00d86e0)*2^72+0x672ba6ee3c1bb0d2dd)*2^72+0x9d5816ecfac0dbb3b3)*2^72+0x7670ff00ff00ff00ff)*2^72+0xff00ff00ff00ff00)
def bigNat_7 : Nat := (((((((((((((((((0x3b4768bb45b6*2^72+0x6831a0103b45b5ed14)*2^72+0x20007d1f45f45be8af)*2^72+0x20e40207b16d763840)*2^72+0xff775ebdc0000bdb)*2^72+0x7000003fdddbffff6f)*2^72+0xfffc0000000bffff77)*2^153)*2^72+0x7feffd7feb6000)*2^72+0x7feb6bffa800)*2^72+0xffbfebfebffd4000)*2^72+0xffadaff700001)*2^72+0xceecb56b80001736e0)*2^72+0x73279bb373fcedcff)*2^72+0x18e7e180173f3cee1c)*2^72+0xfcc39f98ffff0000ff)*2^72+0xff0000ffff0000ffff)*2^16)
def bigNat_8 : Nat := (((((((((((((((((((0x1dc3b*2^72+0x85dc2dbb85ee16d59c)*2^72+0x80c70080003f0fc2f)*2^72+0xc2df857e17c2dbbe02)*2^72+0x3c0100007fbbaf5ee)*2^72+0xbdb70000000001feee)*2^72+0xdffffb7fffebffff77)*2^134)*2^72+0x7f)*2^72+0xeffd7feb6ffd7ff5b5)*2^72+0xffbf)*2^72+0xebfebffd5ff5feb6e0)*2^72+0x1f2ceb9)*2^72+0x73ae6dc0000007c27e)*2^72+0x33b7cff0df3fe2f9fe)*2^72+0x1dc7cfc0001f3f03e7)*2^72+0xe0ffffffff00000001)*2^32)-1)*2^32)
def bigNat_9 : Nat := ((((((((((((((((0x780f01780b6f017c05*2^72+0xb5780b6be02b6aaa00)*2^72+0x380000000000)*2^72+0x80000000400011feee)*2^72+0xbd7baf6dd7b6edb7ff)*(1<<<279))*2^72+0x3ff7febff5b7febf)*2^72+0xfadabff5b5ffd5b555)*2^80)*2^72+0xfe77)*2^72+0x5ebd97b6cbdb66dbfe)*2^72+0x3f8000fe0007f)*2^17)*2^72+0x7f000001fc003f801)*2^64)-1)*2^64)
def bigNat_10 : Nat := ((((((((0x7feffd7feb6ffd7ff5*2^72+0xb57feb6bffab6aaaff)*2^72+0xbfebfebffd5ff5feb6)*2^72+0xeffadaff76d55dfeee)*2^72+0xbd7baf6dd7b6edb7ff)*2^72+0x7fbbb7fffedffffaff)*2^72+0xffddd7fffeeedffffb)*2^72+0xffff13573777577777)*2^72+0x77135f377f577f777f)
def bigNat_11 : Nat := ((((((((0x5aeffc5ae96ffc4d74*2^72+0xb55ae96bffa96aaaab)*2^72+0xbfe26ebffc5ff15e96)*2^72+0xe97a5aff72d55dfe0e)*2^72+0x817ba06dd7b6edb7ff)*2^72+0x7f83b294a2dffffa52)*2^72+0xb09dd7fffeeedffffb)*2^72+0xffffaaaaaaaaaaaaaa)*2^72+0xaaaaaaaaaaaaaaaaaa)
def bigNat_12 : Nat := ((((((((0x6d6bad7fe32bad7ff5*2^72+0x957fe32a75ab2aaad5)*2^72+0xad6bfe3ffd15b5feb2)*2^72+0xeff8cad776555dfee0)*2^72+0xbd03af6dd036edb7ff)*2^72+0x7fb837fffec58a52ff)*2^72+0xffddd16360eedffffb)*2^72+0xffffcccccccccccccc)*2^72+0xcccccccccccccccccc)
def bigNat_13 : Nat := ((((((((0x7fec747fe84ffd51d1*2^72+0xb07fe84bff8360a0ff)*2^72+0xb3a3fea4f45ff56a36)*2^72+0x2ffa12ff16c145feee)*2^72+0x1782f0c17860c35b0)*2^72+0x7fbb85b92adffffaff)*2^72+0xffc1d7fffe0ed6eac3)*2^72+0xfffff0f0f0f0f0f0f0)*2^72+0xf0f0f0f0f0f0f0f0f0)
def bigNat_14 : Nat := ((((((((0x7feffd65c20ffd7ff5*2^72+0x7feb6297036a00ff)*2^72+0xbfeb9c27391ff5fea0)*2^72+0x4ffad8da26d409feee)*2^72+0xbc002f6017b00d86e0)*2^72+0x7fbbb7fffe1bb0d2ff)*2^72+0xffdc17fffee0dffffb)*2^72+0x7670ff00ff00ff00ff)*2^72+0xff00ff00ff00ff00)
def bigNat_15 : Nat := ((((((((0x7feffd7feb6cd06340*2^72+0x207feb6bffa84000ff)*2^72+0xbfebfebffd5e41c804)*2^72+0xffadaff708001feee)*2^72+0xbd7b800017b6e00732)*2^72+0x7fbbb7fffedffff8e7)*2^72+0xe18017fffeee1cfcc3)*2^72+0x9f98ffff0000ffff00)*2^72+0xffff0000ffff0000)
def bigNat_16 : Nat := (((((((((0x7feffd7feb*2^72+0x6ffd7ff5b56702031c)*2^72+0x20000ffbfebfebffd)*2^72+0x5ff5feb6ef8080f004)*2^72+0x1feeebd7baf6dc0)*2^72+0x7c27fbbb7fffe)*2^72+0xdffffaffffddc7cfc0)*2^72+0x1f3f03e7e0ffffff)*2^72+0xff00000000ffffffff)*2^32)
def bigNat_17 : Nat := ((((((((((0xffdffaffd6dffaffeb*2^72+0x6affd6d7ff56d55400)*2^72+0x700000000001)*2^15)*2^72+0x400011feeebd7b)*2^72+0xaf6dd7b6edb7ff0000)*2^72+0x7f0001fc000fe0000)*2^72+0x7f000001fc003f801)*2^64)-1)*2^64)
def bigNat_18 : Nat := ((((((((0x7fe0a17feb00a17ff1*2^72+0x847feb0814230888ff)*2^72+0x850bfe81210485fe30)*2^72+0xffac25006110158e8)*2^72+0x3d420f491424892568)*2^72+0x533a07fffe95ac50ff)*2^72+0xffd1156a708895a9a2)*2^72+0xb53455555555555555)*2^72+0x555555555555555555)
def bigNat_19 : Nat := ((((((((0x7feffd02886ffd0144*2^72+0x31028863ff886222ff)*2^72+0xbfe82880505ff44886)*2^72+0x12218ff00c441a48e)*2^72+0xa07928248792449694)*2^72+0x64a3a69e221ffffad3)*2^72+0x988887fffe445a7253)*2^72+0x4e4a33333333333333)*2^72+0x333333333333333333)
def bigNat_20 : Nat := ((((((((0xc4ffd0c4361887ff4*2^72+0x50c436031280a0a11)*2^72+0x3fe8843ffd4421fe80)*2^72+0xe210d84270141c9204)*2^72+0xbc238461c230e187ff)*2^72+0x2a0137fffe49134048)*2^72+0xa41c424548e21ffff9)*2^72+0x22a10f0f0f0f0f0f0f)*2^72+0xf0f0f0f0f0f0f0f0f)
def bigNat_21 : Nat := ((((((((0xa21447feb61440511*2^72+0xb50a200bffa800aa08)*2^72+0x8223febffd42104236)*2^72+0xe10802ff70015c4640)*2^72+0x117b820dc106e037ff)*2^72+0x18901111c2dffff822)*2^72+0x6285c113042e044c4b)*2^72+0xffff00ff00ff00ff00)*2^72+0xff00ff00ff00ff00ff)
def bigNat_22 : Nat := ((((((((0x9612c09600ffd7ff5*2^72+0xb509600025836aaa05)*2^72+0x816016082c1ff5feb6)*2^72+0xe098001306d55c3002)*2^72+0x8102f6dc0800db7ff)*2^72+0x60080c0300300e2ff)*2^72+0xffddc0c0c200dffffb)*2^72+0xffff0000ffff0000ff)*2^72+0xff0000ffff0000ffff)
def bigNat_23 : Nat := ((((((((0x8e11c08e0011c0470*2^72+0x7feb6bffab6aaa03)*2^72+0x80e00e081c00700e00)*2^72+0xffadaff76d55c0c20)*2^72+0x408010017b6edb7ff)*2^72+0x18800300e00c01806)*2^72+0x1c017fffeeedffffb)*2^72+0xffff00000000ffffff)*2^72+0xff00000000ffffffff)
def bigNat_24 : Nat := ((((((((((0x1f83f01f8003f00fc*2^72+0x1f80007e000003f)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5570080)*2^72+0x20001000080000)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^18)-1)*2^56)*2^72+0xffffffffffffffff)
def NN : Nat := 648
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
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
def tstBase (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def tightInverterOK (m t e : Nat) (v : List W) : Bool :=
  if Nat.beq v.length e && Nat.blt (v.length+1) (t+t) then
    !(v.all (fun w => Nat.beq (Nat.land w.s m) w.s))
  else true
def tst (m t : Nat) (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  bif Nat.beq (cov d l v) l then (bif tightInverterOK m t e v then tstBase d l e v F else false) else false

def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst m s (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst m s (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst m t (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst m t (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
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
def segsX : List (ℕ × ℕ) := ([(377,381), (381,383), (383,385), (385,387), (387,389), (389,392), (392,395), (395,399), (399,408), (408,410), (410,413), (413,416), (416,418), (418,428), (428,432), (432,435), (435,438), (438,440), (440,449), (449,451), (451,461), (461,463), (463,465), (465,478), (478,480), (480,490), (490,492), (492,502), (502,512), (512,514), (514,516), (516,518), (518,520), (520,522), (522,524), (524,527), (527,530), (530,532), (532,534), (534,546), (546,548), (548,551), (551,554), (554,556), (556,567), (567,569), (569,571), (571,574), (574,577), (577,579), (579,591), (591,593), (593,604), (604,607), (607,610), (610,612), (612,623), (623,625), (625,636), (636,647)] : List (ℕ × ℕ))
def segsY : List (ℕ × ℕ) := ([(127,146), (146,165), (165,168), (168,172), (172,176), (176,195), (195,197), (197,201), (201,205), (205,224), (224,226), (226,245), (245,248), (248,267), (267,270), (270,274), (274,278), (278,287), (287,299), (299,302), (302,305), (305,308), (308,312), (312,315), (315,318), (318,323), (323,325), (325,329), (329,332), (332,335), (335,340), (340,342), (342,346), (346,351), (351,353), (353,358), (358,360), (360,364), (364,368), (368,377)] : List (ℕ × ℕ))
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
lemma initial_cover {k k' t z : ℕ} {v : List W} {S : Finset ℕ}
    (hs : StOk P T l k z v S) (hl : Live R m T k' t S) : Nat.beq (cov (pos' t) l v) l = true := by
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
  exact hcov
lemma tstBase_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tstBase (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tstBase (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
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
omit X in
lemma tightInverterOK_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ}
    (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k'≤k) :
    tightInverterOK m t (k+1-t) v=true := by
  by_cases condition : (Nat.beq v.length (k+1-t) && Nat.blt (v.length+1) (t+t))=true
  · have components := condition
    simp only [Bool.and_eq_true] at components
    obtain ⟨lengths,bad⟩ := components
    have exactLength := Nat.eq_of_beq_eq_true lengths
    have tooMany : v.length+1<t+t := by simpa only [Nat.blt_eq] using bad
    have rejects : v.all (fun w => Nat.beq (Nat.land w.s m) w.s)=false := by
      apply Bool.eq_false_iff.2
      intro allMasked
      have inside : ∀ w∈S, MaskedWire m w := by
        intro w hw
        obtain ⟨a,ha,rfl⟩ := hs.rep.mem.mp hw
        have h := Nat.eq_of_beq_eq_true ((List.all_eq_true.mp allMasked) a ha)
        have boxed := maskAnd a.s m
        rw [show a.s &&& m=a.s from h] at boxed
        exact boxed
      obtain ⟨size,count⟩ := hm.size
      have card := hs.rep.card
      have tight : S.card+t=k'+1 := by omega
      have limit := hm.readOnceInverters inside tight
      omega
    simp only [tightInverterOK,if_pos condition,rejects,Bool.not_false]
  · simp only [tightInverterOK,if_neg condition]

lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst m t (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  obtain ⟨y,h,why⟩ := tstBase_sound X hs hm hk
  have complete := initial_cover X hs hm.1
  have allowed := tightInverterOK_sound hs hm hk
  exact ⟨y,fun F => by simpa only [tst,complete,allowed,cond_true] using h F,why⟩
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
  have : Std.Symm (fun a c : PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst m s (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst m s (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst m s (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst m s (pos s) l (k - 1 - s) v (fun y =>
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
    {go : (PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch.X → PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch.X → Bool) → List PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch.X → Bool}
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
        have : a.s = c.s := congrArg PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch.X.s e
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
    change (Bool.rec (motive := fun _ => Bool) (tst m t (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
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
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch.X → PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch.X → Bool) → List PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch.X → Bool,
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
    change (Bool.rec (motive := fun _ => Bool) (tst m t (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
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
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch.X.s e))
end sound
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 128 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_10
def cutMasks : List ℕ := [bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15, bigNat_16, bigNat_17, bigNat_18, bigNat_19, bigNat_20, bigNat_21, bigNat_22, bigNat_23, bigNat_24]
def exclusions : List ℕ := []
def kz (Z : ℕ) : ℕ := if Z < 16384 then (List.range 14).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (cutMasks.getD i 0) else x) 0 else exclusions.getD (Z - 16384) 0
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
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun c h => bif Nat.beq c l then h [] else false)
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 113
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def mvWith (chosen : List W) (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst m s (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst m s (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v chosen)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst m t (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (mvWith (v.filter (fun w => hb H w.s)) (look l m g K) l m g k t z v y) true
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
  | nil =>
    intro c h hc hh r hr covers
    have empty : r=[] := List.sublist_nil.1 hr
    subst r
    have same : c=l := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases hci : c.testBit i with
      | true => exact (hc i hci).symm
      | false =>
        cases hli : l.testBit i with
        | false => rfl
        | true =>
          rcases covers i hli with one | two
          · simp [hci] at one
          · simp [cov] at two
    subst c
    simpa [anySub] using hh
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
noncomputable def testUnary (f : ℕ → ℕ → List W → Bool) (m g e n z q : ℕ) (v : List W) (a : W) : Bool :=
  ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q)))
lemma notsAny (f : ℕ → ℕ → List W → Bool) (m g e n z q : ℕ) (v r : List W) :
    nots f m g e n z q v r = r.any (testUnary f m g e n z q v) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (testUnary f m g e n z q v a) =
      (testUnary f m g e n z q v a || r.any (testUnary f m g e n z q v))
    rw [ih]
    cases testUnary f m g e n z q v a <;> rfl
lemma mvCovered {M : List (ℕ × ℕ)} {F : ℕ → ℕ → ℕ → List W → Bool} {l m g k t z y : ℕ} {v : List W}
    (cover : ∀ a : ℕ, ∃ p ∈ M, hb p.1 a=true)
    (allParts : ∀ p ∈ M, mvWith (v.filter (fun w => hb p.1 w.s)) F l m g k t z v y=false) :
    mv F l m g k t z v y=false := by
  change mvWith v F l m g k t z v y=false
  cases binary : node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsN with
  | true =>
    obtain ⟨p,hp,_⟩ := cover 0
    have bad := allParts p hp
    simp only [mvWith,bR,binary,Bool.cond_true] at bad
    exact False.elim (Bool.false_ne_true bad.symm)
  | false =>
    simp only [mvWith,bR,binary,Bool.cond_false] at allParts ⊢
    cases t with
    | zero => rfl
    | succ s =>
      simp only [prd,notsAny] at allParts ⊢
      apply Bool.eq_false_iff.2
      intro yes
      obtain ⟨w,hw,ok⟩ := List.any_eq_true.mp yes
      obtain ⟨p,hp,hashed⟩ := cover w.s
      have rejected := allParts p hp
      exact Bool.false_ne_true (rejected.symm.trans (List.any_eq_true.mpr ⟨w,List.mem_filter.mpr ⟨hw,hashed⟩,ok⟩))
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
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst m t (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mvWith (v.filter (fun w => hb p.1 w.s)) (look l m g K) l m g k t z v y) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst m t (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mvWith (v.filter (fun w => hb p.1 w.s)) (look l m g K) l m g k t z v y) true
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
  · apply mvCovered (M := M)
    · intro a
      obtain ⟨p,hp,hash⟩ := hM1 (a % MM) (Nat.mod_lt _ (by decide))
      exact ⟨p,hp,(hb_mod p.1 a).trans hash⟩
    · exact fun p hp => (or_false' X (un2 p hp)).2
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch.X.s e)) hpb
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
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
lemma anySub_complete {d : Bool} {l : ℕ} (v : List W) : ∀ (c : ℕ) (h : List W → Bool),
    (∀ r, r.Sublist v → c ||| cov d l r = l → h r=false) → anySub d l v c h=false := by
  induction v with
  | nil =>
    intro c h complete
    by_cases same : c=l
    · have base := complete [] (List.Sublist.refl _) (by simpa [cov] using same)
      simp [anySub,same,base]
    · simp [anySub,show Nat.beq c l=false from Bool.eq_false_iff.2 (fun e => same (Nat.eq_of_beq_eq_true e))]
  | cons w v ih =>
    intro c h complete
    have includeHead := ih (Nat.lor c (sp d l w.s)) (fun r => h (w::r)) (by
      intro r sub coverage
      apply complete (w::r) (sub.cons_cons w)
      change c ||| (sp d l w.s ||| cov d l r)=l
      simpa [Nat.or_assoc] using coverage)
    have omitHead := ih c h (fun r sub cover => complete r (sub.cons w) cover)
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun b => anySub d l v b fun r => h (w :: r))=false
    simp only [bR,st_eq,includeHead,omitHead,Bool.cond_false]
    cases Nat.beq (Nat.lor c (cov d l v)) l <;> rfl

def wholeStock (d : Bool) (l : ℕ) (v : List W) : Bool :=
  v.sublists.all fun r => !Nat.beq (cov d l r) l || Nat.beq r.length v.length

noncomputable def stockCheck (l m g K H ph t z : ℕ) (v : List W) : Bool :=
  bif Nat.ble v.length (Nat.sub (Nat.succ K) t) then
    bif Nat.beq (Nat.land z g) g then topC l m g K H ph K t z v else false
  else false

lemma root_from_stock (Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) (v : List W)
    (stock : avl (PZ Q) (mz Z) (rawL [])=v)
    (whole : wholeStock (pos t) (lz Z) v=true)
    (h : stockCheck (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K H ph t
      (Nat.sub (pL (Q.map fun e => 16+(K-e.2))) (sumc v)) v=false) : chk [] Q Z K t H ph=false := by
  simp only [chk,frc_eq,st_eq,stock]
  apply anySub_complete
  intro r sub coverage
  rw [Nat.zero_or] at coverage
  have sameLength := (List.all_eq_true.mp whole) r (List.mem_sublists.mpr sub)
  rw [coverage,Nat.beq_refl] at sameLength
  have same := sub.eq_of_length (Nat.eq_of_beq_eq_true (by simpa using sameLength))
  subst r
  cases allowed : hasP (pwr [] Z) v with
  | false => simp only [startv,bR,allowed,Bool.cond_false]
  | true => simpa only [startv,child,st_eq,bR,allowed,Bool.cond_true,stockCheck] using h

def invertedRawInputs : List ℕ := rawP.map (fun w => w ^^^ mz 0)
namespace Inverted
def rawP : List ℕ := invertedRawInputs
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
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
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of_live {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15)
    (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : False := by
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => hmin q' hq' (hs.mono le_rfl hCS)⟩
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
  obtain ⟨M, hMf, hchk⟩ := hb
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
  refine hmin q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
end Inverted
lemma negationCountLe {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ}
    (hl : Live R m T k t S) : t ≤ k := by
  induction hl with
  | stop => exact Nat.le_refl _
  | un _ ih => omega
  | bi _ _ _ ih => omega

lemma flipIntoInverted {Z : ℕ} (submask : mz Z &&& mz 0=mz Z) :
    conjugateStock (mz Z) (C (mz Z) (WZ [] Z)) ⊆ C (mz Z) (Inverted.WZ [] Z) := by
  rintro _ ⟨v,hv,rfl⟩
  rcases hv with ⟨w,hw,rfl⟩ | hc
  · have hraw : w ∈ rawP := by simpa [rawL] using hw
    refine Or.inl ⟨w ^^^ mz 0,?_,(and_neg submask w).symm⟩
    have : w ^^^ mz 0 ∈ Inverted.rawP := List.mem_map.mpr ⟨w,hraw,rfl⟩
    simpa [Inverted.rawL] using this
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl <;> exact Or.inr (by simp)

lemma flipFromInverted {Z : ℕ} (submask : mz Z &&& mz 0=mz Z) :
    conjugateStock (mz Z) (C (mz Z) (Inverted.WZ [] Z)) ⊆ C (mz Z) (WZ [] Z) := by
  rintro _ ⟨v,hv,rfl⟩
  rcases hv with ⟨w,hw,rfl⟩ | hc
  · have hi : w∈Inverted.rawP := by simpa [Inverted.rawL] using hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    refine Or.inl ⟨x,by simpa [rawL] using hx,?_⟩
    rw [and_neg submask x];simp [Nat.xor_assoc]
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl <;> exact Or.inr (by simp)

lemma convertNegativeSolution {Z q : ℕ} (submask : mz Z &&& mz 0=mz Z)
    (h : Sol Z0 (mz Z) (tz Z) q (C (mz Z) (Inverted.WZ [] Z))) :
    Sol Z0 (mz Z) (tz Z) (q+1) (C (mz Z) (WZ [] Z)) := by
  have dual := h.conjugate (by
    rintro v (⟨w,hw,rfl⟩ | hc)
    · exact maskAnd w (mz Z)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl
      · intro i _;simp
      · exact fun i off => off)
  have forward := (dual.mono le_rfl (flipFromInverted submask)).appendInverter
  simpa [Nat.xor_assoc] using forward

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootRawExtremes : rawP.all (fun w => !w.testBit 0 && w.testBit 127)=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootExtremes : (mz 0).testBit 0=true ∧ (mz 0).testBit 127=true ∧ (tz 0).testBit 0=true ∧ (tz 0).testBit 127=false := by decide +kernel

set_option maxRecDepth 100000 in
lemma noMonotoneRoot {k : ℕ} {S : Finset ℕ} (stock : (S : Set ℕ)⊆C (mz 0) (WZ [] 0))
    (trace : Live Z0 (mz 0) (tz 0) k 0 S) : False := by
  obtain ⟨bottom,top,down,up⟩ := rootExtremes
  have contradiction := trace.orderedBits rfl 0 127 (by
    intro w hw atZero
    rcases stock hw with ⟨v,hv,rfl⟩ | hc
    · have mem : v∈rawP := by simpa [rawL] using hv
      have bounds := List.all_eq_true.mp rootRawExtremes v mem
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at bounds
      rw [Nat.testBit_and,bounds.1] at atZero
      contradiction
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl
      · simp at atZero
      · exact top) down
  exact Bool.false_ne_true (up.symm.trans contradiction)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oneInversionCase {L k : ℕ} {S : Finset ℕ} {Q : List (ℕ × ℕ)} (limit : L≤15)
    (ok : pOk 0 Q=true) (facts : ∀ e ∈ Q, Inverted.Imp [] e.1 e.2)
    (checked : ∃ M : List (ℕ × ℕ), mFull M=true ∧ ∀ p∈M, Inverted.chk [] Q 0 (L-1-1) 0 p.1 p.2=false)
    (hk : k<L) (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0)) (hl : Live Z0 (mz 0) (tz 0) k 1 S)
    (smaller : ∀ j<k, ¬Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  have minTrace : Min Z0 (mz 0) (tz 0) k 1 S := ⟨hl,by
    intro j less hs
    apply smaller j less (hs.mono le_rfl ?_)
    rintro v (hv | hc)
    · exact hS hv
    · exact Or.inr hc⟩
  have bounds : ∀ w∈S, w &&& mz 0=w := by
    intro w hw
    rcases hS hw with ⟨v,hv,rfl⟩ | hc
    · rw [Nat.and_assoc,Nat.and_self]
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl <;> simp
  obtain ⟨low,high⟩ := minTrace.proper (by decide +kernel) (by decide +kernel) (by decide +kernel) bounds
  obtain ⟨bottom,top,down,up⟩ := rootExtremes
  have starts : ∀ w∈S, MaskedWire (mz 0) w ∧ w.testBit 0=false ∧ w.testBit 127=true := by
    intro w hw
    rcases hS hw with ⟨v,hv,rfl⟩ | hc
    · have mem : v∈rawP := by simpa [rawL] using hv
      have endpoints := List.all_eq_true.mp rootRawExtremes v mem
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at endpoints
      refine ⟨maskAnd _ _,?_,?_⟩
      · rw [Nat.testBit_and,endpoints.1,bottom]; rfl
      · rw [Nat.testBit_and,endpoints.2,top]; rfl
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl
      · exact False.elim (low hw)
      · exact False.elim (high hw)
  obtain ⟨q,hq,plan⟩ := hl.oneInversionPredecessor down up rfl starts
  obtain ⟨j,hj,V,hV,pure⟩ := plan.live (m:=mz 0)
  have submask : mz 0 &&& mz 0=mz 0 := Nat.and_self _
  have valid : (V : Set ℕ) ⊆ C (mz 0) (Inverted.WZ [] 0) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := hV hw
    exact flipIntoInverted submask ⟨v,hS hv,rfl⟩
  exact Inverted.imp_of_live (L:=L-1) (Or.inl rfl) ok (by omega) facts (by omega) valid pure
    (fun v less hs => smaller (v+1) (by omega) (convertNegativeSolution submask hs)) (Or.inr checked)

lemma excludeTraceCases {L : ℕ}
    (each : ∀ t<L, ∀ k (S : Finset ℕ), k<L → (S : Set ℕ)⊆C (mz 0) (WZ [] 0) →
      Live Z0 (mz 0) (tz 0) k t S → (∀ j<k, ¬Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) → False) : Imp [] 0 L := by
  classical
  intro q cost sol
  have ex : ∃ v, Sol Z0 (mz 0) (tz 0) v (C (mz 0) (WZ [] 0)) := ⟨q,sol⟩
  have small := Nat.find_min' ex sol
  obtain ⟨k,hk,t,S,hs,hl⟩ := (Nat.find_spec ex).live
  have bound := negationCountLe hl
  exact each t (by omega) k S (by omega) hs hl (fun j hj => Nat.find_min ex (by omega))

theorem inversionProjectionChecked {Z L : ℕ} {Q : List (ℕ × ℕ)} (ok : pOk Z Q = true)
    (limit : L ≤ 15) (facts : ∀ c ∈ Q, Inverted.Imp [] c.1 c.2)
    (checks : ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧
      ∀ p ∈ M, Inverted.chk [] Q Z (L-1) t p.1 p.2 = false) : Inverted.Imp [] Z L := by
  classical
  intro q hq hs
  have ex : ∃ j, Sol Z0 (mz Z) (tz Z) j (C (mz Z) (Inverted.WZ [] Z)) := ⟨q,hs⟩
  have best := Nat.find_min' ex hs
  obtain ⟨k,hk,t,S,hs,hl⟩ := (Nat.find_spec ex).live
  have count := negationCountLe hl
  exact Inverted.imp_of_live (Or.inl rfl) ok limit facts (by omega) hs hl
    (fun j hj => Nat.find_min ex (by omega)) (Or.inr (checks t (by omega)))

lemma inversionWhole {Z L : ℕ} {Q : List (ℕ × ℕ)}
    (ok : (List.range L).all (fun t => !Inverted.chk [] Q Z (L-1) t FF 1) = true) :
    ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧
      ∀ p ∈ M, Inverted.chk [] Q Z (L-1) t p.1 p.2 = false := by
  intro t ht
  refine ⟨[(FF,1)], ffull, ?_⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  simpa only [Bool.not_eq_true'] using (List.all_eq_true.mp ok) t (List.mem_range.mpr ht)

def invCuts2624 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound2624 : Inverted.Imp [] 2624 6 := by
  apply inversionProjectionChecked (Q:=invCuts2624) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts2624] at he
  · apply inversionWhole
    decide +kernel

def invCuts5184 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound5184 : Inverted.Imp [] 5184 6 := by
  apply inversionProjectionChecked (Q:=invCuts5184) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts5184] at he
  · apply inversionWhole
    decide +kernel

def invCuts10752 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound10752 : Inverted.Imp [] 10752 6 := by
  apply inversionProjectionChecked (Q:=invCuts10752) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts10752] at he
  · apply inversionWhole
    decide +kernel

def invCuts13312 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound13312 : Inverted.Imp [] 13312 6 := by
  apply inversionProjectionChecked (Q:=invCuts13312) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts13312] at he
  · apply inversionWhole
    decide +kernel

def invCuts65 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound65 : Inverted.Imp [] 65 4 := by
  apply inversionProjectionChecked (Q:=invCuts65) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts65] at he
  · apply inversionWhole
    decide +kernel

def invCuts66 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound66 : Inverted.Imp [] 66 4 := by
  apply inversionProjectionChecked (Q:=invCuts66) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts66] at he
  · apply inversionWhole
    decide +kernel

def invCuts68 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound68 : Inverted.Imp [] 68 4 := by
  apply inversionProjectionChecked (Q:=invCuts68) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts68] at he
  · apply inversionWhole
    decide +kernel

def invCuts72 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound72 : Inverted.Imp [] 72 4 := by
  apply inversionProjectionChecked (Q:=invCuts72) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts72] at he
  · apply inversionWhole
    decide +kernel

def invCuts80 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound80 : Inverted.Imp [] 80 6 := by
  apply inversionProjectionChecked (Q:=invCuts80) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts80] at he
  · apply inversionWhole
    decide +kernel

def invCuts96 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound96 : Inverted.Imp [] 96 6 := by
  apply inversionProjectionChecked (Q:=invCuts96) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts96] at he
  · apply inversionWhole
    decide +kernel

def invCuts160 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound160 : Inverted.Imp [] 160 6 := by
  apply inversionProjectionChecked (Q:=invCuts160) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts160] at he
  · apply inversionWhole
    decide +kernel

def invCuts192 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound192 : Inverted.Imp [] 192 6 := by
  apply inversionProjectionChecked (Q:=invCuts192) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts192] at he
  · apply inversionWhole
    decide +kernel

def invCuts272 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound272 : Inverted.Imp [] 272 6 := by
  apply inversionProjectionChecked (Q:=invCuts272) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts272] at he
  · apply inversionWhole
    decide +kernel

def invCuts320 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound320 : Inverted.Imp [] 320 6 := by
  apply inversionProjectionChecked (Q:=invCuts320) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts320] at he
  · apply inversionWhole
    decide +kernel

def invCuts576 : List (ℕ × ℕ) := [(2624, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound576 : Inverted.Imp [] 576 7 := by
  apply inversionProjectionChecked (Q:=invCuts576) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts576, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact invBound2624
  · apply inversionWhole
    decide +kernel

def invCuts1088 : List (ℕ × ℕ) := [(5184, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound1088 : Inverted.Imp [] 1088 7 := by
  apply inversionProjectionChecked (Q:=invCuts1088) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts1088, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact invBound5184
  · apply inversionWhole
    decide +kernel

def invCuts2080 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound2080 : Inverted.Imp [] 2080 6 := by
  apply inversionProjectionChecked (Q:=invCuts2080) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts2080] at he
  · apply inversionWhole
    decide +kernel

def invCuts2112 : List (ℕ × ℕ) := [(2624, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound2112 : Inverted.Imp [] 2112 7 := by
  apply inversionProjectionChecked (Q:=invCuts2112) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts2112, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact invBound2624
  · apply inversionWhole
    decide +kernel

def invCuts2176 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound2176 : Inverted.Imp [] 2176 6 := by
  apply inversionProjectionChecked (Q:=invCuts2176) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts2176] at he
  · apply inversionWhole
    decide +kernel

def invCuts2560 : List (ℕ × ℕ) := [(2624, 6), (10752, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound2560 : Inverted.Imp [] 2560 6 := by
  apply inversionProjectionChecked (Q:=invCuts2560) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts2560, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact invBound2624
    · exact invBound10752
  · apply inversionWhole
    decide +kernel

def invCuts4112 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound4112 : Inverted.Imp [] 4112 6 := by
  apply inversionProjectionChecked (Q:=invCuts4112) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts4112] at he
  · apply inversionWhole
    decide +kernel

def invCuts4160 : List (ℕ × ℕ) := [(5184, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound4160 : Inverted.Imp [] 4160 7 := by
  apply inversionProjectionChecked (Q:=invCuts4160) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts4160, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact invBound5184
  · apply inversionWhole
    decide +kernel

def invCuts4352 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound4352 : Inverted.Imp [] 4352 6 := by
  apply inversionProjectionChecked (Q:=invCuts4352) (by decide +kernel) (by decide)
  · intro e he
    simp [invCuts4352] at he
  · apply inversionWhole
    decide +kernel

def invCuts5120 : List (ℕ × ℕ) := [(5184, 6), (13312, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound5120 : Inverted.Imp [] 5120 6 := by
  apply inversionProjectionChecked (Q:=invCuts5120) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts5120, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact invBound5184
    · exact invBound13312
  · apply inversionWhole
    decide +kernel

def invCuts8704 : List (ℕ × ℕ) := [(10752, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound8704 : Inverted.Imp [] 8704 7 := by
  apply inversionProjectionChecked (Q:=invCuts8704) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts8704, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact invBound10752
  · apply inversionWhole
    decide +kernel

def invCuts9216 : List (ℕ × ℕ) := [(13312, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound9216 : Inverted.Imp [] 9216 7 := by
  apply inversionProjectionChecked (Q:=invCuts9216) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts9216, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact invBound13312
  · apply inversionWhole
    decide +kernel

def invCuts10240 : List (ℕ × ℕ) := [(10752, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound10240 : Inverted.Imp [] 10240 7 := by
  apply inversionProjectionChecked (Q:=invCuts10240) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts10240, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact invBound10752
  · apply inversionWhole
    decide +kernel

def invCuts12288 : List (ℕ × ℕ) := [(13312, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound12288 : Inverted.Imp [] 12288 7 := by
  apply inversionProjectionChecked (Q:=invCuts12288) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts12288, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact invBound13312
  · apply inversionWhole
    decide +kernel

def invCuts1 : List (ℕ × ℕ) := [(65, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound1 : Inverted.Imp [] 1 4 := by
  apply inversionProjectionChecked (Q:=invCuts1) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts1, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact invBound65
  · apply inversionWhole
    decide +kernel

def invCuts2 : List (ℕ × ℕ) := [(66, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound2 : Inverted.Imp [] 2 4 := by
  apply inversionProjectionChecked (Q:=invCuts2) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts2, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact invBound66
  · apply inversionWhole
    decide +kernel

def invCuts4 : List (ℕ × ℕ) := [(68, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound4 : Inverted.Imp [] 4 6 := by
  apply inversionProjectionChecked (Q:=invCuts4) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts4, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact invBound68
  · apply inversionWhole
    decide +kernel

def invCuts8 : List (ℕ × ℕ) := [(72, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound8 : Inverted.Imp [] 8 6 := by
  apply inversionProjectionChecked (Q:=invCuts8) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts8, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact invBound72
  · apply inversionWhole
    decide +kernel

def invCuts16 : List (ℕ × ℕ) := [(80, 6), (272, 6), (4112, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound16 : Inverted.Imp [] 16 7 := by
  apply inversionProjectionChecked (Q:=invCuts16) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts16, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact invBound80
    · exact invBound272
    · exact invBound4112
  · apply inversionWhole
    decide +kernel

def invCuts32 : List (ℕ × ℕ) := [(96, 6), (160, 6), (2080, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound32 : Inverted.Imp [] 32 7 := by
  apply inversionProjectionChecked (Q:=invCuts32) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts32, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact invBound96
    · exact invBound160
    · exact invBound2080
  · apply inversionWhole
    decide +kernel

def invCuts64 : List (ℕ × ℕ) := [(65, 4), (66, 4), (68, 4), (72, 4), (80, 6), (96, 6), (192, 6), (320, 6), (576, 7), (1088, 7), (2112, 7), (4160, 7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv64Case0 : Inverted.chk [] invCuts64 64 10 0 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv64Case1 : Inverted.chk [] invCuts64 64 10 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv64Case2 : Inverted.chk [] invCuts64 64 10 2 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv64Case3 : Inverted.chk [] invCuts64 64 10 3 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv64Case4 : Inverted.chk [] invCuts64 64 10 4 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv64Case5 : Inverted.chk [] invCuts64 64 10 5 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv64Case6 : Inverted.chk [] invCuts64 64 10 6 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv64Case7 : Inverted.chk [] invCuts64 64 10 7 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv64Case8 : Inverted.chk [] invCuts64 64 10 8 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv64Case9 : Inverted.chk [] invCuts64 64 10 9 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv64Case10 : Inverted.chk [] invCuts64 64 10 10 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound64 : Inverted.Imp [] 64 11 := by
  apply inversionProjectionChecked (Q:=invCuts64) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts64, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact invBound65
    · exact invBound66
    · exact invBound68
    · exact invBound72
    · exact invBound80
    · exact invBound96
    · exact invBound192
    · exact invBound320
    · exact invBound576
    · exact invBound1088
    · exact invBound2112
    · exact invBound4160
  · intro t ht
    refine ⟨[(FF,1)], ffull, ?_⟩
    intro e he
    obtain rfl := List.mem_singleton.mp he
    interval_cases t
    · exact inv64Case0
    · exact inv64Case1
    · exact inv64Case2
    · exact inv64Case3
    · exact inv64Case4
    · exact inv64Case5
    · exact inv64Case6
    · exact inv64Case7
    · exact inv64Case8
    · exact inv64Case9
    · exact inv64Case10

def invCuts128 : List (ℕ × ℕ) := [(160, 6), (192, 6), (2176, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound128 : Inverted.Imp [] 128 7 := by
  apply inversionProjectionChecked (Q:=invCuts128) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts128, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact invBound160
    · exact invBound192
    · exact invBound2176
  · apply inversionWhole
    decide +kernel

def invCuts256 : List (ℕ × ℕ) := [(272, 6), (320, 6), (4352, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound256 : Inverted.Imp [] 256 7 := by
  apply inversionProjectionChecked (Q:=invCuts256) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts256, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact invBound272
    · exact invBound320
    · exact invBound4352
  · apply inversionWhole
    decide +kernel

def invCuts512 : List (ℕ × ℕ) := [(2624, 6), (10752, 6), (576, 7), (2560, 6), (8704, 7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound512 : Inverted.Imp [] 512 7 := by
  apply inversionProjectionChecked (Q:=invCuts512) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts512, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact invBound2624
    · exact invBound10752
    · exact invBound576
    · exact invBound2560
    · exact invBound8704
  · apply inversionWhole
    decide +kernel

def invCuts1024 : List (ℕ × ℕ) := [(5184, 6), (13312, 6), (1088, 7), (5120, 6), (9216, 7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound1024 : Inverted.Imp [] 1024 7 := by
  apply inversionProjectionChecked (Q:=invCuts1024) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts1024, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact invBound5184
    · exact invBound13312
    · exact invBound1088
    · exact invBound5120
    · exact invBound9216
  · apply inversionWhole
    decide +kernel

def invCuts2048 : List (ℕ × ℕ) := [(2624, 6), (10752, 6), (2080, 6), (2112, 7), (2176, 6), (2560, 6), (10240, 7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound2048 : Inverted.Imp [] 2048 9 := by
  apply inversionProjectionChecked (Q:=invCuts2048) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts2048, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact invBound2624
    · exact invBound10752
    · exact invBound2080
    · exact invBound2112
    · exact invBound2176
    · exact invBound2560
    · exact invBound10240
  · apply inversionWhole
    decide +kernel

def invCuts4096 : List (ℕ × ℕ) := [(5184, 6), (13312, 6), (4112, 6), (4160, 7), (4352, 6), (5120, 6), (12288, 7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound4096 : Inverted.Imp [] 4096 9 := by
  apply inversionProjectionChecked (Q:=invCuts4096) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts4096, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact invBound5184
    · exact invBound13312
    · exact invBound4112
    · exact invBound4160
    · exact invBound4352
    · exact invBound5120
    · exact invBound12288
  · apply inversionWhole
    decide +kernel

def invCuts8192 : List (ℕ × ℕ) := [(10752, 6), (13312, 6), (8704, 7), (9216, 7), (10240, 7), (12288, 7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma invBound8192 : Inverted.Imp [] 8192 10 := by
  apply inversionProjectionChecked (Q:=invCuts8192) (by decide +kernel) (by decide)
  · intro e he
    simp only [invCuts8192, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact invBound10752
    · exact invBound13312
    · exact invBound8704
    · exact invBound9216
    · exact invBound10240
    · exact invBound12288
  · apply inversionWhole
    decide +kernel

def predecessorSources : List (ℕ × ℕ) := ([(1,5), (2,5), (4,7), (8,7), (16,8), (32,8), (64,12), (80,7), (96,7), (128,8), (160,7), (192,7), (256,8), (272,7), (320,7), (512,8), (576,8), (1024,8), (1088,8), (2048,10), (2080,7), (2112,8), (2176,7), (2560,7), (2624,7), (4096,10), (4112,7), (4160,8), (4352,7), (5120,7), (5184,7), (8192,11), (8704,8), (9216,8), (10240,8), (10752,7), (12288,8), (13312,7)] : List (ℕ × ℕ))
def predecessorCuts : List (ℕ × ℕ) := predecessorSources.map (fun e => (e.1,e.2-1))
lemma predecessorValid : ∀ e∈predecessorCuts, Inverted.Imp [] e.1 e.2 := by
  intro e he
  change e ∈ [(1,4),(2,4),(4,6),(8,6),(16,7),(32,7),(64,11),(80,6),(96,6),(128,7),(160,6),(192,6),(256,7),(272,6),(320,6),(512,7),(576,7),(1024,7),(1088,7),(2048,9),(2080,6),(2112,7),(2176,6),(2560,6),(2624,6),(4096,9),(4112,6),(4160,7),(4352,6),(5120,6),(5184,6),(8192,10),(8704,7),(9216,7),(10240,7),(10752,6),(12288,7),(13312,6)] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact invBound1
  · exact invBound2
  · exact invBound4
  · exact invBound8
  · exact invBound16
  · exact invBound32
  · exact invBound64
  · exact invBound80
  · exact invBound96
  · exact invBound128
  · exact invBound160
  · exact invBound192
  · exact invBound256
  · exact invBound272
  · exact invBound320
  · exact invBound512
  · exact invBound576
  · exact invBound1024
  · exact invBound1088
  · exact invBound2048
  · exact invBound2080
  · exact invBound2112
  · exact invBound2176
  · exact invBound2560
  · exact invBound2624
  · exact invBound4096
  · exact invBound4112
  · exact invBound4160
  · exact invBound4352
  · exact invBound5120
  · exact invBound5184
  · exact invBound8192
  · exact invBound8704
  · exact invBound9216
  · exact invBound10240
  · exact invBound10752
  · exact invBound12288
  · exact invBound13312

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorOK : pOk 0 predecessorCuts = true := by decide +kernel
namespace Inverted
lemma root_from_stock (Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) (v : List W)
    (stock : avl (PZ Q) (mz Z) (rawL [])=v)
    (whole : wholeStock (pos t) (lz Z) v=true)
    (h : stockCheck (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K H ph t
      (Nat.sub (pL (Q.map fun e => 16+(K-e.2))) (sumc v)) v=false) : chk [] Q Z K t H ph=false := by
  simp only [chk,frc_eq,st_eq,stock]
  apply anySub_complete
  intro r sub coverage
  rw [Nat.zero_or] at coverage
  have sameLength := (List.all_eq_true.mp whole) r (List.mem_sublists.mpr sub)
  rw [coverage,Nat.beq_refl] at sameLength
  have same := sub.eq_of_length (Nat.eq_of_beq_eq_true (by simpa using sameLength))
  subst r
  cases allowed : hasP (pwr [] Z) v with
  | false => simp only [startv,bR,allowed,Bool.cond_false]
  | true => simpa only [startv,child,st_eq,bR,allowed,Bool.cond_true,stockCheck] using h

def predecessorWires : List W := [⟨((((((((((((((((0x2500a1*2^72+0x250200a13281002502)*2^72+0x1402000054050990)*2^72+0x1210484a020068080)*2^72+0x5004000000e03c000f)*2^58)*2^72+0xe01ffff8000003ffff)*2^206)*2^72+0x7fe0017feb00017ff1)*2^72+0x847feb0800230888ff)*2^72+0x800bfe80010005fe30)*2^72+0xffac20006110158e8)*2^72+0x3d420f491424892568)*2^72+0x533a056b5c95ac50ad)*2^72+0x4f51156a708895a9a2)*2^72+0xb53455555555555555)*2^72+0x555555555555555555),(0x20000000000000421*2^45),0x1,(0x4000000000*2^72+0x84200000000001),0x3⟩,⟨((((((((((((((((((0x2508a*2^72+0x51088a0028040051)*2^72+0x83140080005425005)*2^72+0x100a09480900802442)*2^72+0x50010000001c00f00)*2^72+0xf0000000000070)*2^72+0x3ffff00000001)*2^18)-1)*2^177)*2^72+0x7feffd00086ffd0004)*2^72+0x31000863ff886222ff)*2^72+0xbfe80080005ff40086)*2^72+0x218ff00c441a48e)*2^72+0xa07928248792449694)*2^72+0x64a3a69e221a75aad3)*2^72+0x9888869c9e445a7253)*2^72+0x4e4a33333333333333)*2^72+0x333333333333333333),((0x100*2^72+0x421)*2^60),0x20,(0x100000000000000000*2^72+0x421000000000000020),0x3⟩,⟨(((((((((((((((((0x621c48621*2^72+0x90c417120286219018)*2^72+0x940505088624420d84)*2^72+0x82104a406108642130)*2^72+0xa0c00005e01c030e0)*2^72+0x1870c3ff80001bffff)*2^30)*2^72+0x38000001c03ffff)*2^147)*2^72+0xffd000360007ff4)*2^72+0x500036000280a0a00)*2^72+0x3fe8003ffd4001fe80)*2^72+0xe000d80070141c9204)*2^72+0xbc238461c230e1824f)*2^72+0x2a013246d449134048)*2^72+0xa41c424548e2091539)*2^72+0x22a10f0f0f0f0f0f0f)*2^72+0xf0f0f0f0f0f0f0f0f),((0x10002000*2^72+0x210000000021)*2^75),0x400,((0x80010000*2^72+0x1080000000108)*2^72+0x400),0x3⟩,⟨(((((((((((((((((0xa21441a2961440510*2^72+0xb50a200968a800aa08)*2^72+0x82206298c442104216)*2^72+0xa10802255001540000)*2^72+0x17b800dc006e037ff)*2^16)*2^72+0xdffff8000001)*2^72+0xc000000e000003ffff)*2^128)*2^72+0x7feb60000001)*2^72+0xb500000bffa800aa00)*2^72+0x3febffd40000036)*2^72+0xe00002ff70015c4640)*2^72+0x117b820dc106e0311f)*2^72+0x18901111c2c44f2822)*2^72+0x6285c113042e044c48)*2^72+0x898f00ff00ff00ff00)*2^72+0xff00ff00ff00ff00ff),((0x20000200042*2^72+0x42000)*2^72+0x0),0x8000,((0x20000200042*2^72+0x42000)*2^72+0x8000),0x3⟩,⟨(((((((((((((((((0x2584b025800cb*2^72+0x472d654258000960ca)*2^72+0xaa81605805820b006d)*2^72+0xdacb8260004c19557)*2^34)*2^72+0x2f6dc0000db7ff0000)*2^72+0x2ffffdd)*2^72+0xc0000000dffffbffff)*2^128)*2^72+0xffd7ff5)*2^72+0xb500000000036aaa00)*2^72+0x1ff5feb6)*2^72+0xe000000006d55c3002)*2^72+0x8102f6dc0800db0cd)*2^72+0x60080c0300300e218)*2^72+0x1e5dc0c0c200c30338)*2^72+0x60670000ffff0000ff)*2^72+0xff0000ffff0000ffff),((0x108*2^72+0x2108421)*2^95),((0x4000000000*2^72+0x200000008001)*2^20),(((0x840*2^72+0x4010842108)*2^72+0x200000008001)*2^20),0x3⟩,⟨(((((((((((((((0x8e11c08e0011c0470*2^72+0x18e968e3a96aaa03)*2^72+0x80e00e081c00700e00)*2^72+0x7a5a0f72d55c0000)*2^72+0x17b6edb7ff)*2^88)*2^72+0x17fffeeedffffbffff)*2^191)*2^72+0x3ff5b5ffd5b555)*2^81)*2^72+0xffadaff76d55c0c20)*2^72+0x408010017b6edb03d)*2^72+0x18800300e00c01806)*2^72+0x1c010303eeec0c0f8)*2^72+0x181f00000000ffffff)*2^72+0xff00000000ffffffff),(0x1080000002108421*2^125),((0x8*2^72+0x2008001)*2^25),(((0x10800*2^72+0x21084210000008)*2^72+0x2008001)*2^25),0x3⟩,⟨(((((((((((((((((0x1f83f01f8003f*2^72+0xfc0001f80007e000)*2^72+0x3feffaffa1ff57fd)*2^72+0x7fad9bfeb6bfcdb553)*2^88)*2^72+0x1feeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^18)-1)*(1<<<263))*2^72+0x7fdff5ff5ffeaffaff)*2^72+0x5b77fd6d7fbb6aae01)*2^25)*2^72+0x800040002000037fbb)*2^72+0xb00ffec03ffa01ffdd)*2^72+0xd00ffeeec03ff807ff)*2^56)*2^72+0xffffffffffffffff),(0x42108421*2^155),((0x1000200040008*2^72+0x1004010002000421)*2^30),(((0x842*2^72+0x108421000200040008)*2^72+0x1004010002000421)*2^30),0x3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorWiresOK : avl (PZ predecessorCuts) (mz 0) (rawL []) = predecessorWires := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorL : lz 0 = (((((((((0x1ffbff5ffadbff5ffd*2^72+0x6d5ffadaffeadaaabf)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5577fbb)*2^72+0xaf5eebdb75edbb6dff)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^18)-1)*2^128) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorM : mz 0 = ((((((((((((((((((0x1ffbff5ffadbff5ffd*2^72+0x6d5ffadaffeadaaabf)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5577fbb)*2^72+0xaf5eebdb75edbb6dff)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^18)-1)*2^126)*2^72+0x1ffbff5ffadbff5ffd)*2^72+0x6d5ffadaffeadaaabf)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5577fbb)*2^72+0xaf5eebdb75edbb6dff)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^146)-1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorG : pL (predecessorCuts.map (fun _ => 16)) = ((0x210842108421*2^72+0x84210842108421084)*2^72+0x210842108421084210) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorB : Nat.sub (pL (predecessorCuts.map (fun e => 16+(12-e.2)))) (sumc predecessorWires) = ((0x2739ce738ce9*2^72+0x49d253a527494e93a5)*2^72+0x294a5294a4294ad6f7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorWhole : ∀ d : Bool, wholeStock d (((((((((0x1ffbff5ffadbff5ffd*2^72+0x6d5ffadaffeadaaabf)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5577fbb)*2^72+0xaf5eebdb75edbb6dff)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^18)-1)*2^128) predecessorWires = true := by decide +kernel
lemma predecessorFrom (t H ph : ℕ)
    (verified : stockCheck (((((((((0x1ffbff5ffadbff5ffd*2^72+0x6d5ffadaffeadaaabf)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5577fbb)*2^72+0xaf5eebdb75edbb6dff)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^18)-1)*2^128) ((((((((((((((((((0x1ffbff5ffadbff5ffd*2^72+0x6d5ffadaffeadaaabf)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5577fbb)*2^72+0xaf5eebdb75edbb6dff)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^18)-1)*2^126)*2^72+0x1ffbff5ffadbff5ffd)*2^72+0x6d5ffadaffeadaaabf)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5577fbb)*2^72+0xaf5eebdb75edbb6dff)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^146)-1) ((0x210842108421*2^72+0x84210842108421084)*2^72+0x210842108421084210) 12 H ph t ((0x2739ce738ce9*2^72+0x49d253a527494e93a5)*2^72+0x294a5294a4294ad6f7) predecessorWires=false) :
    chk [] predecessorCuts 0 12 t H ph=false := by
  apply root_from_stock predecessorCuts 0 12 t H ph predecessorWires predecessorWiresOK
  · rw [predecessorL]; exact predecessorWhole (pos t)
  · simpa only [predecessorL,predecessorM,predecessorG,predecessorB] using verified
end Inverted
def predecessorMask0 : ℕ := 0x2
def predecessorMask1 : ℕ := 0x100
def predecessorMask2 : ℕ := 0x40000
def predecessorMask3 : ℕ := 0x800000
def predecessorMask4 : ℕ := 0x8000000
def predecessorMask5 : ℕ := 0x10000000000
def predecessorMask6 : ℕ := 0x4000000000000
def predecessorMask7 : ℕ := 0x20000000000000
def predecessorMask8 : ℕ := 0x80000000000000
def predecessorMask9 : ℕ := 0x800000000000000
def predecessorMask10 : ℕ := 0x1000000000000000
def predecessorMask11 : ℕ := 0x20000000000000000
def predecessorMask12 : ℕ := 0x200000000000000000
def predecessorMask13 : ℕ := 0x8000000000000000000
def predecessorMask14 : ℕ := 0x80000000000000000000
def predecessorMask15 : ℕ := 2^84
def predecessorMask16 : ℕ := 2^85
def predecessorMask17 : ℕ := 2^95
def predecessorMask18 : ℕ := 2^105
def predecessorMask19 : ℕ := 2^110
def predecessorMask20 : ℕ := 2^111
def predecessorMask21 : ℕ := (0x13dff7fcf77*2^72+0xdde75bfefff77bfefd)
def predecessorParts : List (ℕ × ℕ) := [(predecessorMask0,1),(predecessorMask1,0),(predecessorMask2,0),(predecessorMask3,0),(predecessorMask4,0),(predecessorMask5,0),(predecessorMask6,0),(predecessorMask7,0),(predecessorMask8,0),(predecessorMask9,0),(predecessorMask10,0),(predecessorMask11,0),(predecessorMask12,0),(predecessorMask13,0),(predecessorMask14,0),(predecessorMask15,0),(predecessorMask16,0),(predecessorMask17,0),(predecessorMask18,0),(predecessorMask19,0),(predecessorMask20,0),(predecessorMask21,0)]
lemma predecessorFull : mFull predecessorParts = true := by decide +kernel
namespace RootPieces
noncomputable def splitTop (f : ℕ → List W → Bool) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst m t (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (mvWith (v.filter (fun w => hb H w.s)) (look l m g K) l m g k t z v y) true
      (node f (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)

noncomputable def splitStock (f : ℕ → List W → Bool) (l m g K H ph t z : ℕ) (v : List W) : Bool :=
  bif Nat.ble v.length (Nat.sub (Nat.succ K) t) then
    bif Nat.beq (Nat.land z g) g then splitTop f l m g K H ph K t z v else false
  else false

lemma splitStock_eq (l m g H ph z : ℕ) (v : List W) :
    stockCheck l m g 12 H ph 0 z v =
      splitStock (look1 l m g 12 12 11 0) l m g 12 H ph 0 z v := rfl

def seed (i : ℕ) : W := Inverted.predecessorWires.getD i ⟨0,0,0,0,0⟩
def merged (d : Bool) (i j : ℕ) : W :=
  let p := seed i
  let q := seed j
  let a := if d then p.a &&& q.a else p.a ||| q.a
  let b := if d then p.b ||| q.b else p.b &&& q.b
  ⟨(if d then p.s ||| q.s else p.s &&& q.s), a, b, a ||| b, 0⟩
def bandL : ℕ := (((((((((0x1ffbff5ffadbff5ffd*2^72+0x6d5ffadaffeadaaabf)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5577fbb)*2^72+0xaf5eebdb75edbb6dff)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^18)-1)*2^128)
def bandM : ℕ := ((((((((((((((((((0x1ffbff5ffadbff5ffd*2^72+0x6d5ffadaffeadaaabf)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5577fbb)*2^72+0xaf5eebdb75edbb6dff)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^18)-1)*2^126)*2^72+0x1ffbff5ffadbff5ffd)*2^72+0x6d5ffadaffeadaaabf)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5577fbb)*2^72+0xaf5eebdb75edbb6dff)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^146)-1)
def bandG : ℕ := ((0x210842108421*2^72+0x84210842108421084)*2^72+0x210842108421084210)
def bandZ : ℕ := ((0x2739ce738ce9*2^72+0x49d253a527494e93a5)*2^72+0x294a5294a4294ad6f7)
noncomputable def descend := look1 bandL bandM bandG 12 12 11 0
noncomputable def deeper (A B : ℕ → ℕ → ℕ → List W → Bool) (z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst bandM 0 (pos 0) bandL 12 v (fun y =>
       Bool.rec (motive := fun _ => Bool) (mv B bandL bandM bandG 11 0 z v y) true
         (node (A 10 0) (pos 0) bandL bandM bandG (11-y) v.length z v pairsS)))
    true (Nat.ble v.length 1)
lemma descend_deeper (z : ℕ) (v : List W) : descend z v =
    deeper (look1 bandL bandM bandG 12 11) (look bandL bandM bandG 12) z v := rfl
end RootPieces
open RootPieces
namespace DeepCuts
def code (z : ℕ) (ws : List W) := ws.foldl (fun n w => n*13 + w.s%127) (z%127)
def slice (i : ℕ) (A : ℕ → ℕ → ℕ → List W → Bool)
    (k t z : ℕ) (ws : List W) : Bool := if code z ws % 4 == i then A k t z ws else false
noncomputable def group (A B : ℕ → ℕ → ℕ → List W → Bool) (i z : ℕ) (v : List W) :=
  deeper (slice i A) (slice i B) z v
noncomputable def four (A B : ℕ → ℕ → ℕ → List W → Bool) (z : ℕ) (v : List W) :=
  group A B 0 z v || group A B 1 z v || group A B 2 z v || group A B 3 z v
lemma boolBranch (a b : Bool) : (Bool.rec a true b : Bool) = (b || a) := by cases b <;> rfl
noncomputable def job := group (look1 bandL bandM bandG 12 11) (look bandL bandM bandG 12)
lemma joined (z : ℕ) (v : List W)
    (distribute : ∀ A B, deeper A B z v = four A B z v)
    (h0 : job 0 z v=false) (h1 : job 1 z v=false) (h2 : job 2 z v=false) (h3 : job 3 z v=false) :
    descend z v=false := by
  rw [descend_deeper,distribute]
  change (job 0 z v || job 1 z v || job 2 z v || job 3 z v)=false
  rw [h0,h1,h2,h3]
  rfl
end DeepCuts
open DeepCuts

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch0 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask0 1=false := Inverted.predecessorFrom 0 predecessorMask0 1 (by decide +kernel)
def rootState1_0 : List W := [merged true 0 4, seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6]
def cost1_0 : ℕ := ((0x27394a738ce9*2^72+0x49ca529ca538ce93a5)*2^72+0x2549ce7494292ad6f5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch1_0 : descend cost1_0 rootState1_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState1_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6, merged false 0 4]
def cost1_1 : ℕ := ((0x2738c6738ce9*2^72+0x49ce5194a3284e93a5)*2^72+0x27494a549c293ad6f6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch1_1 : descend cost1_1 rootState1_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape1 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask1 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost1_0 rootState1_0) true (F cost1_1 rootState1_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch1 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask1 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask1 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape1 descend).trans (by rw [rootSearch1_0, rootSearch1_1])
def rootState2_0 : List W := [merged true 0 2, seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6]
def cost2_0 : ℕ := ((0x27394e728ce9*2^72+0x49d2529ce7494e929d)*2^72+0x2949ce74a4294acef5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch2_0 : descend cost2_0 rootState2_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState2_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6, merged false 0 2]
def cost2_1 : ℕ := ((0x2738ce718ce9*2^72+0x49d25194a7494e9195)*2^72+0x29494a54a4294ad2f6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch2_1 : descend cost2_1 rootState2_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape2 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask2 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost2_0 rootState2_0) true (F cost2_1 rootState2_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch2 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask2 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask2 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape2 descend).trans (by rw [rootSearch2_0, rootSearch2_1])
def rootState3_0 : List W := [merged true 0 5, seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6]
def cost3_0 : ℕ := ((0x2529ce738ca7*2^72+0x394e33a4e7294e93a5)*2^72+0x2949ca72a4254ad6f5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch3_0 : descend cost3_0 rootState3_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState3_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6, merged false 0 5]
def cost3_1 : ℕ := ((0x2319ce738c65*2^72+0x28ca13a4a7394e93a5)*2^72+0x29494a53a4274ad6f6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch3_1 : descend cost3_1 rootState3_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape3 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask3 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost3_0 rootState3_0) true (F cost3_1 rootState3_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch3 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask3 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask3 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape3 descend).trans (by rw [rootSearch3_0, rootSearch3_1])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch4 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask4 0=false := Inverted.predecessorFrom 0 predecessorMask4 0 (by decide +kernel)
def rootState5_0 : List W := [seed 0, seed 1, seed 2, merged true 3 4, seed 3, seed 4, seed 5, seed 6]
def cost5_0 : ℕ := ((0x25394a538ca7*2^72+0x49ca529ce538ca73a5)*2^72+0x254a5294942929d6f7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch5_0 : descend cost5_0 rootState5_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState5_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, merged false 3 4, seed 6]
def cost5_1 : ℕ := ((0x2338c6338c65*2^72+0x49ce5194a3284653a5)*2^72+0x274a52949c293a56f7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch5_1 : descend cost5_1 rootState5_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape5 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask5 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost5_0 rootState5_0) true (F cost5_1 rootState5_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch5 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask5 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask5 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape5 descend).trans (by rw [rootSearch5_0, rootSearch5_1])
def rootState6_0 : List W := [seed 0, seed 1, merged true 2 3, seed 2, seed 3, seed 4, seed 5, seed 6]
def cost6_0 : ℕ := ((0x25394e528ca7*2^72+0x49d2529d27494a729d)*2^72+0x294a5294a42949cef7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch6_0 : descend cost6_0 rootState6_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState6_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, merged false 2 3, seed 6]
def cost6_1 : ℕ := ((0x2338ce318c65*2^72+0x49d251952749465195)*2^72+0x294a5294a4294a52f7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch6_1 : descend cost6_1 rootState6_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape6 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask6 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost6_0 rootState6_0) true (F cost6_1 rootState6_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch6 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask6 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask6 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape6 descend).trans (by rw [rootSearch6_0, rootSearch6_1])
def rootState7_0 : List W := [merged true 0 1, seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6]
def cost7_0 : ℕ := ((0x2739ce738ce9*2^72+0x39d253a4e7494e93a4)*2^72+0xe739ce74a4294ad6b5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch7_0 : descend cost7_0 rootState7_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState7_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6, merged false 0 1]
def cost7_1 : ℕ := ((0x2739ce738ce9*2^72+0x29d253a4a7494e93a4)*2^72+0xa5294a54a4294ad6d6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch7_1 : descend cost7_1 rootState7_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape7 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask7 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost7_0 rootState7_0) true (F cost7_1 rootState7_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch7 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask7 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask7 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape7 descend).trans (by rw [rootSearch7_0, rootSearch7_1])
def rootState8_0 : List W := [seed 0, seed 1, seed 2, merged true 3 5, seed 3, seed 4, seed 5, seed 6]
def cost8_0 : ℕ := ((0x2329ce538c65*2^72+0x394e33a527294a73a5)*2^72+0x294a4a92a42549d6f7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch8_0 : descend cost8_0 rootState8_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState8_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, merged false 3 5, seed 6]
def cost8_1 : ℕ := ((0x2319ce338c65*2^72+0x28ca13a527394653a5)*2^72+0x294a4e93a4274a56f7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch8_1 : descend cost8_1 rootState8_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape8 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask8 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost8_0 rootState8_0) true (F cost8_1 rootState8_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch8 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask8 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask8 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape8 descend).trans (by rw [rootSearch8_0, rootSearch8_1])
def rootState9_0 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, merged false 3 6]
def cost9_0 : ℕ := ((0x25294a5284a5*2^72+0x49d253a527494a53a5)*2^72+0x294a5294a4294a56f7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch9_0 : descend cost9_0 rootState9_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape9 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask9 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec false true (F cost9_0 rootState9_0)))))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch9 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask9 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask9 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape9 descend).trans (by rw [rootSearch9_0])
def rootState10_0 : List W := [seed 0, seed 1, merged true 2 4, seed 2, seed 3, seed 4, seed 5, seed 6]
def cost10_0 : ℕ := ((0x2738ca728ce9*2^72+0x49ca5194e538ce929d)*2^72+0x254a529494292acef7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch10_0 : descend cost10_0 rootState10_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState10_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, merged false 2 4, seed 6]
def cost10_1 : ℕ := ((0x2738c6718ce9*2^72+0x49ce5194a3284e9195)*2^72+0x274a52949c293ad2f7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch10_1 : descend cost10_1 rootState10_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape10 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask10 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost10_0 rootState10_0) true (F cost10_1 rootState10_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch10 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask10 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask10 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape10 descend).trans (by rw [rootSearch10_0, rootSearch10_1])
def rootState11_0 : List W := [seed 0, seed 1, seed 2, seed 3, merged true 4 5, seed 4, seed 5, seed 6]
def cost11_0 : ℕ := ((0x25294a738ca7*2^72+0x394a329ce528ce93a5)*2^72+0x254a4a9294252ad6f7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch11_0 : descend cost11_0 rootState11_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState11_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, merged false 4 5, seed 6]
def cost11_1 : ℕ := ((0x2318c6738c65*2^72+0x28ca1194a3284e93a5)*2^72+0x274a4e939c273ad6f7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch11_1 : descend cost11_1 rootState11_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape11 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask11 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost11_0 rootState11_0) true (F cost11_1 rootState11_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch11 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask11 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask11 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape11 descend).trans (by rw [rootSearch11_0, rootSearch11_1])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch12 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask12 0=false := Inverted.predecessorFrom 0 predecessorMask12 0 (by decide +kernel)
def rootState13_0 : List W := [seed 0, seed 1, merged true 2 5, seed 2, seed 3, seed 4, seed 5, seed 6]
def cost13_0 : ℕ := ((0x25294e728ca7*2^72+0x394e329d27294e929d)*2^72+0x294a4a92a4254acef7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch13_0 : descend cost13_0 rootState13_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState13_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, merged false 2 5, seed 6]
def cost13_1 : ℕ := ((0x2318ce718c65*2^72+0x28ca119527394e9195)*2^72+0x294a4e93a4274ad2f7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch13_1 : descend cost13_1 rootState13_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape13 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask13 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost13_0 rootState13_0) true (F cost13_1 rootState13_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch13 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask13 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask13 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape13 descend).trans (by rw [rootSearch13_0, rootSearch13_1])
def rootState14_0 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, merged false 2 6]
def cost14_0 : ℕ := ((0x25294a5284e9*2^72+0x49d2529527494e9295)*2^72+0x294a5294a4294ad2f7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch14_0 : descend cost14_0 rootState14_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape14 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask14 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec false true (F cost14_0 rootState14_0)))))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch14 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask14 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask14 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape14 descend).trans (by rw [rootSearch14_0])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch15 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask15 0=false := Inverted.predecessorFrom 0 predecessorMask15 0 (by decide +kernel)
def rootState16_0 : List W := [seed 0, merged true 1 3, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6]
def cost16_0 : ℕ := ((0x2539ce538ca7*2^72+0x39d253a527494a73a4)*2^72+0xe73a5294a42949d6b7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch16_0 : descend cost16_0 rootState16_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState16_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6, merged false 1 3]
def cost16_1 : ℕ := ((0x2339ce338c65*2^72+0x29d253a527494653a4)*2^72+0xa52a5294a4294a56d7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch16_1 : descend cost16_1 rootState16_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape16 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask16 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost16_0 rootState16_0) true (F cost16_1 rootState16_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch16 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask16 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask16 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape16 descend).trans (by rw [rootSearch16_0, rootSearch16_1])
def rootState17_0 : List W := [seed 0, merged true 1 4, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6]
def cost17_0 : ℕ := ((0x27394a738ce9*2^72+0x39ca529ce538ce93a4)*2^72+0xe53a529494292ad6b7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch17_0 : descend cost17_0 rootState17_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState17_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6, merged false 1 4]
def cost17_1 : ℕ := ((0x2738c6738ce9*2^72+0x29ce5194a3284e93a4)*2^72+0xa52a52949c293ad6d7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch17_1 : descend cost17_1 rootState17_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape17 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask17 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost17_0 rootState17_0) true (F cost17_1 rootState17_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch17 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask17 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask17 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape17 descend).trans (by rw [rootSearch17_0, rootSearch17_1])
def rootState18_0 : List W := [seed 0, merged true 1 2, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6]
def cost18_0 : ℕ := ((0x27394e728ce9*2^72+0x39d2529d27494e929c)*2^72+0xe73a5294a4294aceb7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch18_0 : descend cost18_0 rootState18_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState18_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6, merged false 1 2]
def cost18_1 : ℕ := ((0x2738ce718ce9*2^72+0x29d2519527494e9194)*2^72+0xa52a5294a4294ad2d7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch18_1 : descend cost18_1 rootState18_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape18 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask18 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost18_0 rootState18_0) true (F cost18_1 rootState18_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch18 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask18 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask18 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape18 descend).trans (by rw [rootSearch18_0, rootSearch18_1])
def rootState19_0 : List W := [seed 0, merged true 1 5, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6]
def cost19_0 : ℕ := ((0x2529ce738ca7*2^72+0x294e33a527294e93a4)*2^72+0xe73a4a92a4254ad6b7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch19_0 : descend cost19_0 rootState19_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState19_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6, merged false 1 5]
def cost19_1 : ℕ := ((0x2319ce738c65*2^72+0x28ca13a527394e93a4)*2^72+0xa52a4e93a4274ad6d7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch19_1 : descend cost19_1 rootState19_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape19 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask19 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost19_0 rootState19_0) true (F cost19_1 rootState19_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch19 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask19 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask19 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape19 descend).trans (by rw [rootSearch19_0, rootSearch19_1])
def rootState20_0 : List W := [merged true 0 3, seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6]
def cost20_0 : ℕ := ((0x2539ce538ca7*2^72+0x49d253a4e7494a73a5)*2^72+0x2949ce74a42949d6f5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch20_0 : descend cost20_0 rootState20_0=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
def rootState20_1 : List W := [seed 0, seed 1, seed 2, seed 3, seed 4, seed 5, seed 6, merged false 0 3]
def cost20_1 : ℕ := ((0x2339ce338c65*2^72+0x49d253a4a7494653a5)*2^72+0x29494a54a4294a56f6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSearch20_1 : descend cost20_1 rootState20_1=false := by
  apply joined
  · intro A B
    reduce
    simp only [boolBranch, Bool.or_false, Bool.false_or]
    ac_rfl
  all_goals decide +kernel
set_option maxRecDepth 100000 in
lemma rootShape20 (F : ℕ → List W → Bool) :
    splitStock F bandL bandM bandG 12 predecessorMask20 0 0 bandZ Inverted.predecessorWires =
    Bool.rec false true (Bool.rec false true (Bool.rec false true (Bool.rec (F cost20_0 rootState20_0) true (F cost20_1 rootState20_1)))) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch20 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask20 0=false := by
  apply Inverted.predecessorFrom
  exact (splitStock_eq bandL bandM bandG predecessorMask20 0 bandZ Inverted.predecessorWires).trans <|
    (rootShape20 descend).trans (by rw [rootSearch20_0, rootSearch20_1])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma predecessorBranch21 : Inverted.chk [] predecessorCuts 0 12 0 predecessorMask21 0=false := Inverted.predecessorFrom 0 predecessorMask21 0 (by decide +kernel)
lemma predecessorComplete : ∃ M : List (ℕ × ℕ), mFull M=true ∧ ∀ p∈M, Inverted.chk [] predecessorCuts 0 12 0 p.1 p.2=false := by
  refine ⟨predecessorParts,predecessorFull,?_⟩
  intro p hp
  simp only [predecessorParts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact predecessorBranch0
  · exact predecessorBranch1
  · exact predecessorBranch2
  · exact predecessorBranch3
  · exact predecessorBranch4
  · exact predecessorBranch5
  · exact predecessorBranch6
  · exact predecessorBranch7
  · exact predecessorBranch8
  · exact predecessorBranch9
  · exact predecessorBranch10
  · exact predecessorBranch11
  · exact predecessorBranch12
  · exact predecessorBranch13
  · exact predecessorBranch14
  · exact predecessorBranch15
  · exact predecessorBranch16
  · exact predecessorBranch17
  · exact predecessorBranch18
  · exact predecessorBranch19
  · exact predecessorBranch20
  · exact predecessorBranch21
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
def f (x : Fin 7 → Bool) : Bool := (((324482935 * 2^48 + 96170617017183) * 2^48 + 61020068345727) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def EF : ℕ := TG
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma maskWidth : mz 0 < 2 ^ (2*NN) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finiteBits : ∀ k : Fin (2*NN), (mz 0).testBit k.val = true →
    EF.testBit k.val = f (fun v : Fin 7 => (rawP.getD v.val 0).testBit k.val) := by decide +kernel
lemma f_bit (k : ℕ) (active : (mz 0).testBit k = true) :
    EF.testBit k = f (fun v : Fin 7 => (rawP.getD v.val 0).testBit k) := by
  have hk : k < 2*NN := by
    by_contra h
    have sm : mz 0 < 2^k := lt_of_lt_of_le maskWidth (Nat.pow_le_pow_right (by omega) (by omega))
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow sm).symm.trans active)
  exact finiteBits ⟨k,hk⟩ active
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
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
end PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch

namespace PEqualNP.Outside.V_meta_96799__k14_aux.PairedValueTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

def rcStep (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate) : List Gate × List (Bool ⊕ ℕ) :=
  let out := st.1
  let env := st.2
  match g.op with
  | GateOp.not =>
    match g.inputs with
    | [] => (out, env ++ [Sum.inl true])
    | i :: _ =>
      match env.getD i (Sum.inl false) with
      | Sum.inl b => (out, env ++ [Sum.inl (!b)])
      | Sum.inr w' => (out ++ [{ op := GateOp.not, inputs := [w'] }], env ++ [Sum.inr (nOut + out.length)])
  | GateOp.and =>
    if g.inputs.any (fun i => match env.getD i (Sum.inl false) with | Sum.inl false => true | _ => false) then
      (out, env ++ [Sum.inl false])
    else
      let ws' := g.inputs.filterMap (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none)
      match ws' with
      | [] => (out, env ++ [Sum.inl true])
      | [w'] => (out, env ++ [Sum.inr w'])
      | _ => (out ++ [{ op := GateOp.and, inputs := ws' }], env ++ [Sum.inr (nOut + out.length)])
  | GateOp.or =>
    if g.inputs.any (fun i => match env.getD i (Sum.inl false) with | Sum.inl true => true | _ => false) then
      (out, env ++ [Sum.inl true])
    else
      let ws' := g.inputs.filterMap (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none)
      match ws' with
      | [] => (out, env ++ [Sum.inl false])
      | [w'] => (out, env ++ [Sum.inr w'])
      | _ => (out ++ [{ op := GateOp.or, inputs := ws' }], env ++ [Sum.inr (nOut + out.length)])
  | _ => (out, env ++ [Sum.inl false])

def rcCircuit (nOut : ℕ) (env0 : List (Bool ⊕ ℕ)) (gs : List Gate) (o : ℕ) : List Gate × ℕ :=
  let res := gs.foldl (rcStep nOut) ([], env0)
  match res.2.getD o (Sum.inl false) with
  | Sum.inr w' => (res.1, w')
  | Sum.inl false => (res.1, nOut + res.1.length)
  | Sum.inl true => (res.1 ++ [{ op := GateOp.not, inputs := [] }], nOut + res.1.length)

lemma list_filterMap_len_le {α β : Type} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih => cases h : f a <;> simp [h] <;> omega

lemma list_filterMap_len_lt {α β : Type} (f : α → Option β) (l : List α)
    (x : α) (hx : x ∈ l) (hnone : f x = none) :
    (l.filterMap f).length < l.length := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · simp only [List.filterMap_cons, hnone, List.length_cons]
      have := list_filterMap_len_le f t; omega
    · have hlt := ih hxt
      cases h : f a with
      | none => simp only [List.filterMap_cons, h, List.length_cons]; omega
      | some b => simp only [List.filterMap_cons, h, List.length_cons]; omega

lemma wfold_len (gs : List Gate) (xs : List Bool) :
    (gs.foldl step xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.length_cons, ih, step, List.length_append, List.length_nil]; omega

lemma rcStep_env_len (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate) :
    (rcStep nOut st g).2.length = st.2.length + 1 := by
  rcases st with ⟨out, env⟩
  cases h : g.op
  · simp only [rcStep, h]; split_ifs
    · simp
    · cases g.inputs.filterMap _ with
      | nil => simp
      | cons a t => cases t <;> simp
  · simp only [rcStep, h]; split_ifs
    · simp
    · cases g.inputs.filterMap _ with
      | nil => simp
      | cons a t => cases t <;> simp
  · simp only [rcStep, h]
    cases g.inputs with
    | nil => simp
    | cons i _ =>
      dsimp only
      cases env.getD i (Sum.inl false) <;> simp
  · simp [rcStep, h]
  · simp [rcStep, h]

lemma rcStep_legal (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate)
    (h1 : ∀ g' ∈ st.1, legal g') (hg : legal g) :
    ∀ g' ∈ (rcStep nOut st g).1, legal g' := by
  rcases st with ⟨out, env⟩
  dsimp only at h1 ⊢
  obtain ⟨hop, hlen⟩ := hg
  change g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not at hop
  rcases hop with hop | hop | hop
  · simp only [rcStep, hop]
    split_ifs
    · exact h1
    · cases hins : g.inputs.filterMap _ with
      | nil => exact h1
      | cons a t =>
        cases t with
        | nil => exact h1
        | cons b t2 =>
          intro g' hg'
          simp only [List.mem_append, List.mem_singleton] at hg'
          rcases hg' with h | rfl
          · exact h1 g' h
          · have hl := list_filterMap_len_le (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) g.inputs
            rw [hins] at hl
            exact ⟨by simp, hl.trans hlen⟩
  · simp only [rcStep, hop]
    split_ifs
    · exact h1
    · cases hins : g.inputs.filterMap _ with
      | nil => exact h1
      | cons a t =>
        cases t with
        | nil => exact h1
        | cons b t2 =>
          intro g' hg'
          simp only [List.mem_append, List.mem_singleton] at hg'
          rcases hg' with h | rfl
          · exact h1 g' h
          · have hl := list_filterMap_len_le (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) g.inputs
            rw [hins] at hl
            exact ⟨by simp, hl.trans hlen⟩
  · simp only [rcStep, hop]
    cases g.inputs with
    | nil => exact h1
    | cons i _ =>
      dsimp only
      cases env.getD i (Sum.inl false) with
      | inl b => exact h1
      | inr w' =>
        intro g' hg'
        simp only [List.mem_append, List.mem_singleton] at hg'
        rcases hg' with h | rfl
        · exact h1 g' h
        · exact ⟨by simp, by simp⟩

lemma rcFold_legal (nOut : ℕ) (gs : List Gate) (st : List Gate × List (Bool ⊕ ℕ))
    (h1 : ∀ g' ∈ st.1, legal g') (hM : ∀ g ∈ gs, legal g) :
    ∀ g' ∈ (gs.foldl (rcStep nOut) st).1, legal g' := by
  induction gs generalizing st with
  | nil => exact h1
  | cons g rest ih =>
    simp only [List.foldl_cons]
    exact ih (rcStep nOut st g) (rcStep_legal nOut st g h1 (hM g List.mem_cons_self))
      (fun g' hg' => hM g' (List.mem_cons_of_mem _ hg'))

lemma binaryCost_append_one (gs : List Gate) (g : Gate) :
    binaryCost (gs ++ [g]) = binaryCost gs + (if isBinary g then 1 else 0) := by
  unfold binaryCost
  rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  cases isBinary g <;> simp

lemma rcStep_binCost_le (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate) :
    binaryCost (rcStep nOut st g).1 ≤ binaryCost st.1 + (if isBinary g then 1 else 0) := by
  rcases st with ⟨out, env⟩
  dsimp only
  cases h : g.op
  · simp only [rcStep, h, isBinary, ite_true]
    split_ifs
    · dsimp only; omega
    · cases g.inputs.filterMap _ with
      | nil => dsimp only; omega
      | cons a t =>
        cases t with
        | nil => dsimp only; omega
        | cons b t2 => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
  · simp only [rcStep, h, isBinary, ite_true]
    split_ifs
    · dsimp only; omega
    · cases g.inputs.filterMap _ with
      | nil => dsimp only; omega
      | cons a t =>
        cases t with
        | nil => dsimp only; omega
        | cons b t2 => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
  · simp only [rcStep, h, isBinary, Bool.false_eq_true, ite_false, Nat.add_zero]
    cases g.inputs with
    | nil => dsimp only; exact le_refl _
    | cons i _ =>
      dsimp only
      cases env.getD i (Sum.inl false) with
      | inl b => dsimp only; exact le_refl _
      | inr w' => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
  · simp [rcStep, h, isBinary]
  · simp [rcStep, h, isBinary]

lemma rcFold_binCost_le (nOut : ℕ) (gs : List Gate) (st : List Gate × List (Bool ⊕ ℕ)) :
    binaryCost (gs.foldl (rcStep nOut) st).1 ≤ binaryCost st.1 + binaryCost gs := by
  induction gs generalizing st with
  | nil => simp [binaryCost]
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have h1 := ih (rcStep nOut st g)
    have h2 := rcStep_binCost_le nOut st g
    have h3 : binaryCost (g :: rest) = binaryCost rest + (if isBinary g then 1 else 0) := by
      unfold binaryCost; rw [List.filter_cons]; cases isBinary g <;> simp
    omega

lemma rcFold_eval_inv (nOut : ℕ) (gs : List Gate) (ys : List Bool) (hyl : ys.length = nOut)
    (hM : ∀ g ∈ gs, legal g) (ws : List Bool) (st : List Gate × List (Bool ⊕ ℕ))
    (hlen_ws : ws.length = st.2.length)
    (hinv : ∀ i, match st.2.getD i (Sum.inl false) with
      | Sum.inl b => ws.getD i false = b
      | Sum.inr w' => w' < nOut + st.1.length ∧ ws.getD i false = (st.1.foldl step ys).getD w' false) :
    let ws' := gs.foldl step ws
    let st' := gs.foldl (rcStep nOut) st
    ws'.length = st'.2.length ∧
    ∀ i, match st'.2.getD i (Sum.inl false) with
      | Sum.inl b => ws'.getD i false = b
      | Sum.inr w' => w' < nOut + st'.1.length ∧ ws'.getD i false = (st'.1.foldl step ys).getD w' false := by
  induction gs generalizing ws st with
  | nil => exact ⟨hlen_ws, hinv⟩
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hg := hM g List.mem_cons_self
    rcases st with ⟨out, env⟩
    dsimp only at hlen_ws hinv
    have hws'_len : (step ws g).length = env.length + 1 := by simp [step, hlen_ws]
    have hget_old : ∀ i < env.length, (step ws g).getD i false = ws.getD i false := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp [step]; omega), List.getD_eq_getElem _ _ (by omega)]
      simp [step, List.getElem_append_left (by omega : i < ws.length)]
    have hget_last : (step ws g).getD env.length false = g.op.eval (g.inputs.map fun i => ws.getD i false) := by
      rw [← hlen_ws, List.getD_eq_getElem _ _ (by simp [step])]; simp [step]
    have hget_hi : ∀ i, env.length + 1 ≤ i → (step ws g).getD i false = false := fun i hi =>
      List.getD_eq_default _ _ (by omega)
    have hstep_inv :
        (step ws g).length = (rcStep nOut (out, env) g).2.length ∧
        ∀ i, match (rcStep nOut (out, env) g).2.getD i (Sum.inl false) with
          | Sum.inl b => (step ws g).getD i false = b
          | Sum.inr w' => w' < nOut + (rcStep nOut (out, env) g).1.length ∧
              (step ws g).getD i false = ((rcStep nOut (out, env) g).1.foldl step ys).getD w' false := by
      constructor
      · rw [rcStep_env_len]; exact hws'_len
      · have hfold_app : ∀ (gnew : Gate),
            ((out ++ [gnew]).foldl step ys) = step (out.foldl step ys) gnew := fun gnew => by
          rw [List.foldl_append]; rfl
        have hkeep_old : ∀ (x : Bool ⊕ ℕ) (i : ℕ) (hi : i < env.length),
            match (env ++ [x]).getD i (Sum.inl false) with
            | Sum.inl b => (step ws g).getD i false = b
            | Sum.inr w' => w' < nOut + out.length ∧ (step ws g).getD i false = (out.foldl step ys).getD w' false := by
          intro x i hi
          have h1 : (env ++ [x]).getD i (Sum.inl false) = env.getD i (Sum.inl false) := by
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi]
            simp [List.getElem_append_left hi]
          rw [h1, hget_old i hi]; exact hinv i
        have hkeep_old_app : ∀ (x : Bool ⊕ ℕ) (gnew : Gate) (i : ℕ) (hi : i < env.length),
            match (env ++ [x]).getD i (Sum.inl false) with
            | Sum.inl b => (step ws g).getD i false = b
            | Sum.inr w' => w' < nOut + (out ++ [gnew]).length ∧
                (step ws g).getD i false = ((out ++ [gnew]).foldl step ys).getD w' false := by
          intro x gnew i hi
          have hk := hkeep_old x i hi
          cases hm : (env ++ [x]).getD i (Sum.inl false) with
          | inl b => rw [hm] at hk; exact hk
          | inr w' =>
            rw [hm] at hk; dsimp only at hk
            have hw' : w' < nOut + out.length := hk.1
            refine ⟨by simp; omega, ?_⟩
            rw [hk.2, hfold_app gnew]
            have hlen_out : (out.foldl step ys).length = nOut + out.length := by rw [wfold_len, hyl]
            have hlen_w : (step (out.foldl step ys) gnew).length = nOut + out.length + 1 := by simp [step, hlen_out]
            rw [List.getD_eq_getElem _ _ (by omega : w' < (out.foldl step ys).length),
                List.getD_eq_getElem _ _ (by omega : w' < (step (out.foldl step ys) gnew).length)]
            simp [step, List.getElem_append_left (by omega : w' < (out.foldl step ys).length)]
        have hkeep_hi : ∀ (x : Bool ⊕ ℕ) (i : ℕ) (hi : env.length + 1 ≤ i),
            (env ++ [x]).getD i (Sum.inl false) = Sum.inl false := fun x i hi =>
          List.getD_eq_default _ _ (by simp; omega)
        have hget_env_last : ∀ (x : Bool ⊕ ℕ), (env ++ [x]).getD env.length (Sum.inl false) = x := fun x => by
          rw [List.getD_eq_getElem _ _ (by simp)]; simp
        have hmem_bound : ∀ w' ∈ g.inputs.filterMap (fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none),
            w' < nOut + out.length := by
          intro w' hw'
          obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hw'
          have hij := hinv j
          cases hm : env.getD j (Sum.inl false) with
          | inl b => rw [hm] at hj; cases hj
          | inr w0 =>
            rw [hm] at hj hij; dsimp only at hij
            cases hj; exact hij.1
        have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := hg.1
        rcases hop with hop | hop | hop
        ·
          simp only [rcStep, hop]
          split_ifs with hany
          · intro i
            by_cases hi : i < env.length
            · exact hkeep_old (Sum.inl false) i hi
            · by_cases heq : i = env.length
              · subst heq
                rw [hget_env_last (Sum.inl false), hget_last, hop]
                simp only [GateOp.eval, List.all_eq_false, id_eq]
                rw [List.any_eq_true] at hany
                obtain ⟨j, hj, hjf⟩ := hany
                have hj' := hinv j
                cases hm : env.getD j (Sum.inl false) with
                | inl b =>
                  rw [hm] at hjf hj'; dsimp only at hj'
                  cases b with
                  | false => exact ⟨ws.getD j false, List.mem_map.mpr ⟨j, hj, rfl⟩, by rw [hj']; decide⟩
                  | true => simp at hjf
                | inr w' => rw [hm] at hjf; simp at hjf
              · rw [hkeep_hi (Sum.inl false) i (by omega)]; exact hget_hi i (by omega)
          · have hand_eq : (g.inputs.map fun j => ws.getD j false).all id =
                ((g.inputs.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).map
                  fun w' => (out.foldl step ys).getD w' false).all id := by
              have hnof : ∀ j ∈ g.inputs, env.getD j (Sum.inl false) ≠ Sum.inl false := by
                intro j hj heqf
                apply hany; rw [List.any_eq_true]; exact ⟨j, hj, by rw [heqf]⟩
              have hlist : ∀ l : List ℕ, (∀ j ∈ l, env.getD j (Sum.inl false) ≠ Sum.inl false) →
                  (l.map fun j => ws.getD j false).all id =
                  ((l.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).map
                    fun w' => (out.foldl step ys).getD w' false).all id := by
                intro l
                induction l with
                | nil => intro _; rfl
                | cons a t iht =>
                  intro hnf
                  have ha := hnf a List.mem_cons_self
                  have hia := hinv a
                  have ht := iht (fun j hj => hnf j (List.mem_cons_of_mem _ hj))
                  cases hm : env.getD a (Sum.inl false) with
                  | inl b =>
                    cases b with
                    | false => exact absurd hm ha
                    | true =>
                      rw [hm] at hia; dsimp only at hia
                      simp only [List.filterMap_cons, hm, List.map_cons, List.all_cons, id_eq, hia, Bool.true_and, ht]
                  | inr w' =>
                    rw [hm] at hia; dsimp only at hia
                    simp only [List.filterMap_cons, hm, List.map_cons, List.all_cons, id_eq, hia.2, ht]
              exact hlist g.inputs hnof
            cases hins : g.inputs.filterMap (fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) with
            | nil =>
              rw [hins] at hand_eq
              intro i
              by_cases hi : i < env.length
              · exact hkeep_old (Sum.inl true) i hi
              · by_cases heq : i = env.length
                · subst heq; rw [hget_env_last (Sum.inl true), hget_last, hop]; simpa [GateOp.eval] using hand_eq
                · rw [hkeep_hi (Sum.inl true) i (by omega)]; exact hget_hi i (by omega)
            | cons a t =>
              cases t with
              | nil =>
                rw [hins] at hand_eq
                intro i
                by_cases hi : i < env.length
                · exact hkeep_old (Sum.inr a) i hi
                · by_cases heq : i = env.length
                  · subst heq
                    rw [hget_env_last (Sum.inr a)]
                    refine ⟨hmem_bound a (by rw [hins]; simp), ?_⟩
                    rw [hget_last, hop]; simpa [GateOp.eval] using hand_eq
                  · rw [hkeep_hi (Sum.inr a) i (by omega)]; exact hget_hi i (by omega)
              | cons b t2 =>
                rw [hins] at hand_eq
                intro i
                by_cases hi : i < env.length
                · exact hkeep_old_app (Sum.inr (nOut + out.length)) _ i hi
                · by_cases heq : i = env.length
                  · subst heq
                    rw [hget_env_last (Sum.inr (nOut + out.length))]
                    refine ⟨by simp, ?_⟩
                    rw [hget_last, hop, hfold_app]
                    have hlen_out : (out.foldl step ys).length = nOut + out.length := by rw [wfold_len, hyl]
                    rw [← hlen_out, List.getD_eq_getElem _ _ (by simp [step])]
                    simp only [step, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
                    simpa [GateOp.eval] using hand_eq
                  · rw [hkeep_hi (Sum.inr (nOut + out.length)) i (by omega)]; exact hget_hi i (by omega)
        ·
          simp only [rcStep, hop]
          split_ifs with hany
          · intro i
            by_cases hi : i < env.length
            · exact hkeep_old (Sum.inl true) i hi
            · by_cases heq : i = env.length
              · subst heq
                rw [hget_env_last (Sum.inl true), hget_last, hop]
                simp only [GateOp.eval, List.any_eq_true, id_eq]
                rw [List.any_eq_true] at hany
                obtain ⟨j, hj, hjt⟩ := hany
                have hj' := hinv j
                cases hm : env.getD j (Sum.inl false) with
                | inl b =>
                  rw [hm] at hjt hj'; dsimp only at hj'
                  cases b with
                  | true => exact ⟨ws.getD j false, List.mem_map.mpr ⟨j, hj, rfl⟩, hj'⟩
                  | false => simp at hjt
                | inr w' => rw [hm] at hjt; simp at hjt
              · rw [hkeep_hi (Sum.inl true) i (by omega)]; exact hget_hi i (by omega)
          · have hor_eq : (g.inputs.map fun j => ws.getD j false).any id =
                ((g.inputs.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).map
                  fun w' => (out.foldl step ys).getD w' false).any id := by
              have hnot : ∀ j ∈ g.inputs, env.getD j (Sum.inl false) ≠ Sum.inl true := by
                intro j hj heqt
                apply hany; rw [List.any_eq_true]; exact ⟨j, hj, by rw [heqt]⟩
              have hlist : ∀ l : List ℕ, (∀ j ∈ l, env.getD j (Sum.inl false) ≠ Sum.inl true) →
                  (l.map fun j => ws.getD j false).any id =
                  ((l.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).map
                    fun w' => (out.foldl step ys).getD w' false).any id := by
                intro l
                induction l with
                | nil => intro _; rfl
                | cons a t iht =>
                  intro hnt
                  have ha := hnt a List.mem_cons_self
                  have hia := hinv a
                  have ht := iht (fun j hj => hnt j (List.mem_cons_of_mem _ hj))
                  cases hm : env.getD a (Sum.inl false) with
                  | inl b =>
                    cases b with
                    | true => exact absurd hm ha
                    | false =>
                      rw [hm] at hia; dsimp only at hia
                      simp only [List.filterMap_cons, hm, List.map_cons, List.any_cons, id_eq, hia, Bool.false_or, ht]
                  | inr w' =>
                    rw [hm] at hia; dsimp only at hia
                    simp only [List.filterMap_cons, hm, List.map_cons, List.any_cons, id_eq, hia.2, ht]
              exact hlist g.inputs hnot
            cases hins : g.inputs.filterMap (fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) with
            | nil =>
              rw [hins] at hor_eq
              intro i
              by_cases hi : i < env.length
              · exact hkeep_old (Sum.inl false) i hi
              · by_cases heq : i = env.length
                · subst heq; rw [hget_env_last (Sum.inl false), hget_last, hop]; simpa [GateOp.eval] using hor_eq
                · rw [hkeep_hi (Sum.inl false) i (by omega)]; exact hget_hi i (by omega)
            | cons a t =>
              cases t with
              | nil =>
                rw [hins] at hor_eq
                intro i
                by_cases hi : i < env.length
                · exact hkeep_old (Sum.inr a) i hi
                · by_cases heq : i = env.length
                  · subst heq
                    rw [hget_env_last (Sum.inr a)]
                    refine ⟨hmem_bound a (by rw [hins]; simp), ?_⟩
                    rw [hget_last, hop]; simpa [GateOp.eval] using hor_eq
                  · rw [hkeep_hi (Sum.inr a) i (by omega)]; exact hget_hi i (by omega)
              | cons b t2 =>
                rw [hins] at hor_eq
                intro i
                by_cases hi : i < env.length
                · exact hkeep_old_app (Sum.inr (nOut + out.length)) _ i hi
                · by_cases heq : i = env.length
                  · subst heq
                    rw [hget_env_last (Sum.inr (nOut + out.length))]
                    refine ⟨by simp, ?_⟩
                    rw [hget_last, hop, hfold_app]
                    have hlen_out : (out.foldl step ys).length = nOut + out.length := by rw [wfold_len, hyl]
                    rw [← hlen_out, List.getD_eq_getElem _ _ (by simp [step])]
                    simp only [step, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
                    simpa [GateOp.eval] using hor_eq
                  · rw [hkeep_hi (Sum.inr (nOut + out.length)) i (by omega)]; exact hget_hi i (by omega)
        ·
          simp only [rcStep, hop]
          cases hgi : g.inputs with
          | nil =>
            intro i
            by_cases hi : i < env.length
            · exact hkeep_old (Sum.inl true) i hi
            · by_cases heq : i = env.length
              · subst heq; rw [hget_env_last (Sum.inl true), hget_last, hop, hgi]; rfl
              · rw [hkeep_hi (Sum.inl true) i (by omega)]; exact hget_hi i (by omega)
          | cons j rest_i =>
            dsimp only
            cases hm : env.getD j (Sum.inl false) with
            | inl b =>
              dsimp only
              have hj' := hinv j; rw [hm] at hj'; dsimp only at hj'
              intro i
              by_cases hi : i < env.length
              · exact hkeep_old (Sum.inl (!b)) i hi
              · by_cases heq : i = env.length
                · subst heq; rw [hget_env_last (Sum.inl (!b)), hget_last, hop, hgi]; simpa [GateOp.eval] using hj'
                · rw [hkeep_hi (Sum.inl (!b)) i (by omega)]; exact hget_hi i (by omega)
            | inr w' =>
              dsimp only
              have hj' := hinv j; rw [hm] at hj'; dsimp only at hj'
              intro i
              by_cases hi : i < env.length
              · exact hkeep_old_app (Sum.inr (nOut + out.length)) _ i hi
              · by_cases heq : i = env.length
                · subst heq
                  rw [hget_env_last (Sum.inr (nOut + out.length))]
                  refine ⟨by simp, ?_⟩
                  rw [hget_last, hop, hgi, hfold_app]
                  have hlen_out : (out.foldl step ys).length = nOut + out.length := by rw [wfold_len, hyl]
                  rw [← hlen_out, List.getD_eq_getElem _ _ (by simp [step])]
                  simp only [step, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
                  simpa [GateOp.eval] using hj'.2
                · rw [hkeep_hi (Sum.inr (nOut + out.length)) i (by omega)]; exact hget_hi i (by omega)
    exact ih (fun g' hg' => hM g' (List.mem_cons_of_mem _ hg')) (step ws g) (rcStep nOut (out, env) g)
      hstep_inv.1 hstep_inv.2

lemma rcFold_inr_agree (nOut : ℕ) (gs : List Gate) (hM : ∀ g ∈ gs, legal g)
    (wx wy : List Bool) (st : List Gate × List (Bool ⊕ ℕ))
    (hxlen : wx.length = st.2.length) (hylen : wy.length = st.2.length)
    (heq_cost : binaryCost (gs.foldl (rcStep nOut) st).1 = binaryCost st.1 + binaryCost gs)
    (hagree : ∀ i w', st.2.getD i (Sum.inl false) = Sum.inr w' → wx.getD i false = wy.getD i false) :
    ∀ i w', (gs.foldl (rcStep nOut) st).2.getD i (Sum.inl false) = Sum.inr w' →
      (gs.foldl step wx).getD i false = (gs.foldl step wy).getD i false := by
  induction gs generalizing wx wy st with
  | nil => exact hagree
  | cons g rest ih =>
    simp only [List.foldl_cons] at heq_cost ⊢
    have hg := hM g List.mem_cons_self
    have h1 := rcFold_binCost_le nOut rest (rcStep nOut st g)
    have h2 := rcStep_binCost_le nOut st g
    have h3 : binaryCost (g :: rest) = binaryCost rest + (if isBinary g then 1 else 0) := by
      unfold binaryCost; rw [List.filter_cons]; cases isBinary g <;> simp
    have hstep_cost : binaryCost (rcStep nOut st g).1 = binaryCost st.1 + (if isBinary g then 1 else 0) := by omega
    have hrest_cost : binaryCost (rest.foldl (rcStep nOut) (rcStep nOut st g)).1 =
        binaryCost (rcStep nOut st g).1 + binaryCost rest := by omega
    rcases st with ⟨out, env⟩
    dsimp only at hxlen hylen hagree hstep_cost
    refine ih (fun g' hg' => hM g' (List.mem_cons_of_mem _ hg')) (step wx g) (step wy g)
      (rcStep nOut (out, env) g) (by rw [rcStep_env_len]; simp [step, hxlen])
      (by rw [rcStep_env_len]; simp [step, hylen]) hrest_cost ?_
    have hget_old_x : ∀ i < env.length, (step wx g).getD i false = wx.getD i false := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp [step]; omega), List.getD_eq_getElem _ _ (by omega)]
      simp [step, List.getElem_append_left (by omega : i < wx.length)]
    have hget_old_y : ∀ i < env.length, (step wy g).getD i false = wy.getD i false := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp [step]; omega), List.getD_eq_getElem _ _ (by omega)]
      simp [step, List.getElem_append_left (by omega : i < wy.length)]
    have hget_last_x : (step wx g).getD env.length false = g.op.eval (g.inputs.map fun j => wx.getD j false) := by
      rw [← hxlen, List.getD_eq_getElem _ _ (by simp [step])]; simp [step]
    have hget_last_y : (step wy g).getD env.length false = g.op.eval (g.inputs.map fun j => wy.getD j false) := by
      rw [← hylen, List.getD_eq_getElem _ _ (by simp [step])]; simp [step]
    have hall_inr_of_len2 :
        (g.inputs.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).length ≥ 2 →
        ∀ j ∈ g.inputs, ∃ w0, env.getD j (Sum.inl false) = Sum.inr w0 := by
      intro hl2 j hj
      cases hm : env.getD j (Sum.inl false) with
      | inr w0 => exact ⟨w0, rfl⟩
      | inl b =>
        exfalso
        have hlt := list_filterMap_len_lt (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none)
          g.inputs j hj (by rw [hm])
        have hcap := hg.2
        omega
    have hstep_env_old : ∀ (x : Bool ⊕ ℕ) (i : ℕ) (hi : i < env.length),
        (env ++ [x]).getD i (Sum.inl false) = env.getD i (Sum.inl false) := fun x i hi => by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi]
      simp [List.getElem_append_left hi]
    have hstep_env_hi : ∀ (x : Bool ⊕ ℕ) (i : ℕ) (hi : env.length + 1 ≤ i),
        (env ++ [x]).getD i (Sum.inl false) = Sum.inl false := fun x i hi =>
      List.getD_eq_default _ _ (by simp; omega)
    have hstep_env_last : ∀ (x : Bool ⊕ ℕ), (env ++ [x]).getD env.length (Sum.inl false) = x := fun x => by
      rw [List.getD_eq_getElem _ _ (by simp)]; simp
    intro i w' hiw'
    by_cases hi : i < env.length
    · have h1 : (rcStep nOut (out, env) g).2.getD i (Sum.inl false) = env.getD i (Sum.inl false) := by
        cases h : g.op
        · simp only [rcStep, h]; split_ifs
          · exact hstep_env_old _ i hi
          · cases g.inputs.filterMap _ with | nil => exact hstep_env_old _ i hi | cons a t => cases t <;> exact hstep_env_old _ i hi
        · simp only [rcStep, h]; split_ifs
          · exact hstep_env_old _ i hi
          · cases g.inputs.filterMap _ with | nil => exact hstep_env_old _ i hi | cons a t => cases t <;> exact hstep_env_old _ i hi
        · simp only [rcStep, h]; cases g.inputs with
          | nil => exact hstep_env_old _ i hi
          | cons j _ => dsimp only; cases env.getD j (Sum.inl false) <;> exact hstep_env_old _ i hi
        · simp only [rcStep, h]; exact hstep_env_old _ i hi
        · simp only [rcStep, h]; exact hstep_env_old _ i hi
      rw [h1] at hiw'
      rw [hget_old_x i hi, hget_old_y i hi]
      exact hagree i w' hiw'
    · by_cases heq : i = env.length
      · subst heq
        rw [hget_last_x, hget_last_y]
        have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := hg.1
        rcases hop with hop | hop | hop
        · simp only [rcStep, hop, isBinary, ite_true] at hstep_cost
          split_ifs at hstep_cost with hany
          · dsimp only at hstep_cost; omega
          · cases hins : g.inputs.filterMap (fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) with
            | nil => rw [hins] at hstep_cost; dsimp only at hstep_cost; omega
            | cons a t =>
              cases t with
              | nil => rw [hins] at hstep_cost; dsimp only at hstep_cost; omega
              | cons b t2 =>
                have hl2 : (g.inputs.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).length ≥ 2 := by
                  rw [hins]; simp
                congr 1; apply List.map_congr_left
                intro j hj
                obtain ⟨w0, hw0⟩ := hall_inr_of_len2 hl2 j hj
                exact hagree j w0 hw0
        · simp only [rcStep, hop, isBinary, ite_true] at hstep_cost
          split_ifs at hstep_cost with hany
          · dsimp only at hstep_cost; omega
          · cases hins : g.inputs.filterMap (fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) with
            | nil => rw [hins] at hstep_cost; dsimp only at hstep_cost; omega
            | cons a t =>
              cases t with
              | nil => rw [hins] at hstep_cost; dsimp only at hstep_cost; omega
              | cons b t2 =>
                have hl2 : (g.inputs.filterMap fun j => match env.getD j (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).length ≥ 2 := by
                  rw [hins]; simp
                congr 1; apply List.map_congr_left
                intro j hj
                obtain ⟨w0, hw0⟩ := hall_inr_of_len2 hl2 j hj
                exact hagree j w0 hw0
        · simp only [rcStep, hop] at hiw'
          cases hgi : g.inputs with
          | nil =>
            rw [hgi] at hiw'; dsimp only at hiw'; rw [hstep_env_last] at hiw'; cases hiw'
          | cons j rest_i =>
            rw [hgi] at hiw'; dsimp only at hiw'
            cases hm : env.getD j (Sum.inl false) with
            | inl b => rw [hm] at hiw'; dsimp only at hiw'; rw [hstep_env_last] at hiw'; cases hiw'
            | inr w0 =>
              rw [hop]
              simp only [GateOp.eval, List.map_cons, List.headD_cons, hagree j w0 hm]
      · exfalso
        have hlen_st : (rcStep nOut (out, env) g).2.length = env.length + 1 := rcStep_env_len nOut (out, env) g
        rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'

lemma rcCircuit_props (nIn nOut : ℕ) (env0 : List (Bool ⊕ ℕ)) (hlen0 : env0.length = nIn)
    (gs : List Gate) (o : ℕ) (hM : ∀ g ∈ gs, legal g) :
    let res := rcCircuit nOut env0 gs o
    (∀ g ∈ res.1, legal g) ∧
    binaryCost res.1 ≤ binaryCost gs ∧
    (∀ (xs ys : List Bool), xs.length = nIn → ys.length = nOut →
      (∀ i < nIn, match env0.getD i (Sum.inl false) with
        | Sum.inl b => xs.getD i false = b
        | Sum.inr w' => w' < nOut ∧ xs.getD i false = ys.getD w' false) →
      Circuit.eval ⟨res.1, res.2⟩ ys = Circuit.eval ⟨gs, o⟩ xs) := by
  dsimp only [rcCircuit]
  have hfold_leg := rcFold_legal nOut gs ([], env0) (by intro g h; cases h) hM
  have hfold_bc : binaryCost (gs.foldl (rcStep nOut) ([], env0)).1 ≤ binaryCost gs := by
    have := rcFold_binCost_le nOut gs ([], env0); simpa [binaryCost] using this
  have hcore_eval : ∀ (xs ys : List Bool), xs.length = nIn → ys.length = nOut →
      (∀ i < nIn, match env0.getD i (Sum.inl false) with
        | Sum.inl b => xs.getD i false = b
        | Sum.inr w' => w' < nOut ∧ xs.getD i false = ys.getD w' false) →
      ∀ i, match (gs.foldl (rcStep nOut) ([], env0)).2.getD i (Sum.inl false) with
        | Sum.inl b => (gs.foldl step xs).getD i false = b
        | Sum.inr w' => w' < nOut + (gs.foldl (rcStep nOut) ([], env0)).1.length ∧
            (gs.foldl step xs).getD i false = ((gs.foldl (rcStep nOut) ([], env0)).1.foldl step ys).getD w' false := by
    intro xs ys hxl hyl hinit
    have hinit' : ∀ i, match (([] : List Gate), env0).2.getD i (Sum.inl false) with
        | Sum.inl b => xs.getD i false = b
        | Sum.inr w' => w' < nOut + (([] : List Gate), env0).1.length ∧ xs.getD i false = ((([] : List Gate), env0).1.foldl step ys).getD w' false := by
      intro i
      by_cases hi : i < nIn
      · simpa using hinit i hi
      · dsimp only
        rw [List.getD_eq_default _ _ (by omega)]
        exact List.getD_eq_default _ _ (by omega)
    exact (rcFold_eval_inv nOut gs ys hyl hM xs ([], env0) (by simp [hlen0, hxl]) hinit').2
  cases hm : (gs.foldl (rcStep nOut) ([], env0)).2.getD o (Sum.inl false) with
  | inr w' =>
    refine ⟨hfold_leg, hfold_bc, ?_⟩
    intro xs ys hxl hyl hinit
    have h := hcore_eval xs ys hxl hyl hinit o
    rw [hm] at h; exact h.2.symm
  | inl b =>
    cases b with
    | false =>
      refine ⟨hfold_leg, hfold_bc, ?_⟩
      intro xs ys hxl hyl hinit
      have h := hcore_eval xs ys hxl hyl hinit o
      rw [hm] at h
      change ((gs.foldl (rcStep nOut) ([], env0)).1.foldl step ys).getD (nOut + (gs.foldl (rcStep nOut) ([], env0)).1.length) false =
        (gs.foldl step xs).getD o false
      rw [h, List.getD_eq_default _ _ (by rw [wfold_len, hyl])]
    | true =>
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with h | rfl
        · exact hfold_leg g h
        · exact ⟨by simp, by decide⟩
      · rw [binaryCost_append_one]; simp [isBinary]; exact hfold_bc
      · intro xs ys hxl hyl hinit
        have h := hcore_eval xs ys hxl hyl hinit o
        rw [hm] at h
        change (((gs.foldl (rcStep nOut) ([], env0)).1 ++ [({ op := GateOp.not, inputs := [] } : Gate)]).foldl step ys).getD
            (nOut + (gs.foldl (rcStep nOut) ([], env0)).1.length) false =
          (gs.foldl step xs).getD o false
        rw [h, List.foldl_append]
        change (step ((gs.foldl (rcStep nOut) ([], env0)).1.foldl step ys) ({ op := GateOp.not, inputs := [] } : Gate)).getD
            (nOut + (gs.foldl (rcStep nOut) ([], env0)).1.length) false = true
        have hlen : ((gs.foldl (rcStep nOut) ([], env0)).1.foldl step ys).length =
            nOut + (gs.foldl (rcStep nOut) ([], env0)).1.length := by rw [wfold_len, hyl]
        rw [← hlen, List.getD_eq_getElem _ _ (by simp [step])]
        simp [step, GateOp.eval]

lemma rcCircuit_binCost_lt (n k : ℕ) (hk : k < n) (val : Bool) (gs : List Gate) (o : ℕ) (hM : ∀ g ∈ gs, legal g)
    (x1 x2 : List Bool) (hx1l : x1.length = n) (hx2l : x2.length = n)
    (hagree_xy : ∀ i < n, i ≠ k → x1.getD i false = x2.getD i false)
    (hdiff_xy : Circuit.eval ⟨gs, o⟩ x1 ≠ Circuit.eval ⟨gs, o⟩ x2)
    (z1 z2 : List Bool) (hz1l : z1.length = n) (hz2l : z2.length = n)
    (hz1k : z1.getD k false = val) (hz2k : z2.getD k false = val)
    (hdiff_zz : Circuit.eval ⟨gs, o⟩ z1 ≠ Circuit.eval ⟨gs, o⟩ z2) :
    let env0 : List (Bool ⊕ ℕ) := List.ofFn fun i : Fin n => if i.val = k then Sum.inl val else Sum.inr i.val
    binaryCost (rcCircuit n env0 gs o).1 + 1 ≤ binaryCost gs := by
  intro env0
  have hle_fold : binaryCost (gs.foldl (rcStep n) ([], env0)).1 ≤ binaryCost gs := by
    have := rcFold_binCost_le n gs ([], env0); simpa [binaryCost] using this
  have hbc_rc : binaryCost (rcCircuit n env0 gs o).1 = binaryCost (gs.foldl (rcStep n) ([], env0)).1 := by
    dsimp only [rcCircuit]
    cases (gs.foldl (rcStep n) ([], env0)).2.getD o (Sum.inl false) with
    | inr w' => rfl
    | inl b => cases b with
      | false => rfl
      | true => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
  rw [hbc_rc]
  by_contra hlt
  have hzero : binaryCost ([] : List Gate) = 0 := rfl
  have heq_cost : binaryCost (gs.foldl (rcStep n) ([], env0)).1 = binaryCost ([] : List Gate) + binaryCost gs := by
    rw [hzero, Nat.zero_add]; omega
  cases hm : (gs.foldl (rcStep n) ([], env0)).2.getD o (Sum.inl false) with
  | inr w' =>
    have hinit : ∀ i w0, (([] : List Gate), env0).2.getD i (Sum.inl false) = Sum.inr w0 → x1.getD i false = x2.getD i false := by
      intro i w0 hiw
      by_cases hi : i < n
      · dsimp only at hiw
        rw [List.getD_eq_getElem env0 _ (by simp [env0, hi])] at hiw
        change (List.ofFn fun j : Fin n => if j.val = k then Sum.inl val else Sum.inr j.val)[i]'(by simp [hi]) = Sum.inr w0 at hiw
        rw [List.getElem_ofFn] at hiw
        by_cases hik : i = k
        · simp [hik] at hiw
        · exact hagree_xy i hi hik
      · dsimp only at hiw
        rw [List.getD_eq_default env0 _ (by simp [env0]; omega)] at hiw; cases hiw
    have hsame := rcFold_inr_agree n gs hM x1 x2 ([], env0) (by simp [env0, hx1l]) (by simp [env0, hx2l])
      heq_cost hinit o w' hm
    exact hdiff_xy hsame
  | inl b =>
    have hinit_z : ∀ (z : List Bool), z.length = n → z.getD k false = val →
        ∀ i, match (([] : List Gate), env0).2.getD i (Sum.inl false) with
          | Sum.inl b0 => z.getD i false = b0
          | Sum.inr w' => w' < n + ([] : List Gate).length ∧ z.getD i false = (([] : List Gate).foldl step z).getD w' false := by
      intro z hzl hzk i
      by_cases hi : i < n
      · dsimp only
        rw [List.getD_eq_getElem env0 _ (by simp [env0, hi])]
        change match (List.ofFn fun j : Fin n => if j.val = k then Sum.inl val else Sum.inr j.val)[i]'(by simp [hi]) with
          | Sum.inl b0 => z.getD i false = b0
          | Sum.inr w' => w' < n + 0 ∧ z.getD i false = z.getD w' false
        rw [List.getElem_ofFn]
        by_cases hik : i = k
        · subst hik; simp only [ite_true]; exact hzk
        · simp [hik, hi]
      · dsimp only
        rw [List.getD_eq_default env0 _ (by simp [env0]; omega)]
        exact List.getD_eq_default z false (by omega)
    have hz1 := (rcFold_eval_inv n gs z1 hz1l hM z1 ([], env0) (by simp [env0, hz1l]) (hinit_z z1 hz1l hz1k)).2 o
    have hz2 := (rcFold_eval_inv n gs z2 hz2l hM z2 ([], env0) (by simp [env0, hz2l]) (hinit_z z2 hz2l hz2k)).2 o
    rw [hm] at hz1 hz2
    dsimp only at hz1 hz2
    exact hdiff_zz (hz1.trans hz2.symm)

lemma rcStep_env_old_getD (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate)
    (i : ℕ) (hi : i < st.2.length) :
    (rcStep nOut st g).2.getD i (Sum.inl false) = st.2.getD i (Sum.inl false) := by
  rcases st with ⟨out, env⟩
  dsimp only at hi ⊢
  have h1 : ∀ x : Bool ⊕ ℕ, (env ++ [x]).getD i (Sum.inl false) = env.getD i (Sum.inl false) := fun x => by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi]
    simp [List.getElem_append_left hi]
  cases h : g.op
  · simp only [rcStep, h]; split_ifs
    · exact h1 _
    · cases g.inputs.filterMap _ with | nil => exact h1 _ | cons a t => cases t <;> exact h1 _
  · simp only [rcStep, h]; split_ifs
    · exact h1 _
    · cases g.inputs.filterMap _ with | nil => exact h1 _ | cons a t => cases t <;> exact h1 _
  · simp only [rcStep, h]; cases g.inputs with
    | nil => exact h1 _
    | cons j _ => dsimp only; cases env.getD j (Sum.inl false) <;> exact h1 _
  · simp only [rcStep, h]; exact h1 _
  · simp only [rcStep, h]; exact h1 _

lemma rcStep_bin_keep (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or)
    (h2 : g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', st.2.getD j (Sum.inl false) = Sum.inr w') :
    binaryCost (rcStep nOut st g).1 = binaryCost st.1 + 1 ∧
    ∃ w', (rcStep nOut st g).2.getD st.2.length (Sum.inl false) = Sum.inr w' := by
  rcases st with ⟨out, env⟩
  dsimp only at h2 ⊢
  obtain ⟨hl2, hall⟩ := h2
  rcases hins : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp [hins] at hl2
  · simp [hins] at hl2
  · obtain ⟨wa, hwa⟩ := hall a (by simp [hins])
    obtain ⟨wb, hwb⟩ := hall b (by simp [hins])
    rcases hop with hop | hop
    · simp only [rcStep, hop, hins, List.any_cons, List.any_nil, hwa, hwb, Bool.or_false, Bool.false_eq_true, ite_false,
        List.filterMap_cons, List.filterMap_nil]
      refine ⟨by rw [binaryCost_append_one]; simp [isBinary], nOut + out.length, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp)]; simp
    · simp only [rcStep, hop, hins, List.any_cons, List.any_nil, hwa, hwb, Bool.or_false, Bool.false_eq_true, ite_false,
        List.filterMap_cons, List.filterMap_nil]
      refine ⟨by rw [binaryCost_append_one]; simp [isBinary], nOut + out.length, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp)]; simp
  · simp [hins] at hl2

lemma rcStep_bin_drop (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (hcap : g.inputs.length ≤ 2)
    (hnot2 : ¬ (g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', st.2.getD j (Sum.inl false) = Sum.inr w')) :
    binaryCost (rcStep nOut st g).1 = binaryCost st.1 := by
  rcases st with ⟨out, env⟩
  dsimp only at hnot2 ⊢
  rcases hins : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · rcases hop with hop | hop <;> simp [rcStep, hop, hins]
  · rcases hop with hop | hop
    · simp only [rcStep, hop, hins, List.any_cons, List.any_nil, Bool.or_false,
        List.filterMap_cons, List.filterMap_nil]
      cases env.getD a (Sum.inl false) with
      | inl bb => cases bb <;> rfl
      | inr wa => rfl
    · simp only [rcStep, hop, hins, List.any_cons, List.any_nil, Bool.or_false,
        List.filterMap_cons, List.filterMap_nil]
      cases env.getD a (Sum.inl false) with
      | inl bb => cases bb <;> rfl
      | inr wa => rfl
  · have hex : ∃ j ∈ ([a, b] : List ℕ), ∀ w', env.getD j (Sum.inl false) ≠ Sum.inr w' := by
      by_contra hno
      apply hnot2
      refine ⟨by simp [hins], ?_⟩
      intro j hj
      rw [hins] at hj
      by_contra hno2
      exact hno ⟨j, hj, fun w' hw' => hno2 ⟨w', hw'⟩⟩
    obtain ⟨j, hj, hnj⟩ := hex
    have hflt : (([a, b] : List ℕ).filterMap fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none).length < 2 := by
      apply list_filterMap_len_lt _ [a, b] j hj
      cases hm : env.getD j (Sum.inl false) with
      | inl _ => rfl
      | inr w' => exact absurd hm (hnj w')
    rcases hop with hop | hop
    · simp only [rcStep, hop, hins]
      split_ifs
      · rfl
      · cases hf : ([a, b] : List ℕ).filterMap (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) with
        | nil => rfl
        | cons u t =>
          cases t with
          | nil => rfl
          | cons v t2 => rw [hf] at hflt; simp at hflt
    · simp only [rcStep, hop, hins]
      split_ifs
      · rfl
      · cases hf : ([a, b] : List ℕ).filterMap (fun i => match env.getD i (Sum.inl false) with | Sum.inr w' => some w' | Sum.inl _ => none) with
        | nil => rfl
        | cons u t =>
          cases t with
          | nil => rfl
          | cons v t2 => rw [hf] at hflt; simp at hflt
  · simp [hins] at hcap

lemma rcStep_bin_inr_no_kill (nOut : ℕ) (st : List Gate × List (Bool ⊕ ℕ)) (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or)
    (w' : ℕ) (hinr : (rcStep nOut st g).2.getD st.2.length (Sum.inl false) = Sum.inr w') :
    ∀ j ∈ g.inputs, ∀ b, st.2.getD j (Sum.inl false) = Sum.inl b →
      (g.op = GateOp.and → b = true) ∧ (g.op = GateOp.or → b = false) := by
  rcases st with ⟨out, env⟩
  dsimp only at hinr ⊢
  intro j hj b hjb
  rcases hop with hop | hop
  · refine ⟨(fun _ => ?_), (fun h => by rw [hop] at h; cases h)⟩
    cases b with
    | true => rfl
    | false =>
      exfalso
      have hany : g.inputs.any (fun i => match env.getD i (Sum.inl false) with | Sum.inl false => true | _ => false) = true :=
        List.any_eq_true.mpr ⟨j, hj, by rw [hjb]⟩
      simp only [rcStep, hop, hany, ite_true] at hinr
      rw [List.getD_eq_getElem _ _ (by simp)] at hinr
      simp at hinr
  · refine ⟨(fun h => by rw [hop] at h; cases h), (fun _ => ?_)⟩
    cases b with
    | false => rfl
    | true =>
      exfalso
      have hany : g.inputs.any (fun i => match env.getD i (Sum.inl false) with | Sum.inl true => true | _ => false) = true :=
        List.any_eq_true.mpr ⟨j, hj, by rw [hjb]⟩
      simp only [rcStep, hop, hany, ite_true] at hinr
      rw [List.getD_eq_getElem _ _ (by simp)] at hinr
      simp at hinr

lemma rcFold_two_elim_contra (nOut : ℕ) (gs : List Gate) (hM : ∀ g ∈ gs, legal g)
    (wx wy : List Bool) (stF stT : List Gate × List (Bool ⊕ ℕ))
    (hxlen : wx.length = stF.2.length) (hylen : wy.length = stF.2.length)
    (hlenFT : stT.2.length = stF.2.length)
    (hshape : ∀ i, (∃ b, stF.2.getD i (Sum.inl false) = Sum.inl b) ↔
                   (∃ b, stT.2.getD i (Sum.inl false) = Sum.inl b))
    (hagreeF : ∀ i w', stF.2.getD i (Sum.inl false) = Sum.inr w' → wx.getD i false = wy.getD i false)
    (hagreeT : ∀ i w', stT.2.getD i (Sum.inl false) = Sum.inr w' → wx.getD i false = wy.getD i false)
    (hsameInl : ∀ i b, stF.2.getD i (Sum.inl false) = Sum.inl b →
                       stT.2.getD i (Sum.inl false) = Sum.inl b →
                       wx.getD i false = b ∧ wy.getD i false = b)
    (hcostF : binaryCost (gs.foldl (rcStep nOut) stF).1 + 1 = binaryCost stF.1 + binaryCost gs)
    (hcostT : binaryCost (gs.foldl (rcStep nOut) stT).1 + 1 = binaryCost stT.1 + binaryCost gs) :
    (∀ i w', (gs.foldl (rcStep nOut) stF).2.getD i (Sum.inl false) = Sum.inr w' →
      (gs.foldl step wx).getD i false = (gs.foldl step wy).getD i false) ∨
    (∀ i w', (gs.foldl (rcStep nOut) stT).2.getD i (Sum.inl false) = Sum.inr w' →
      (gs.foldl step wx).getD i false = (gs.foldl step wy).getD i false) := by
  induction gs generalizing wx wy stF stT with
  | nil =>
    simp [binaryCost] at hcostF
  | cons g rest ih =>
    simp only [List.foldl_cons] at hcostF hcostT ⊢
    have hg := hM g List.mem_cons_self
    have hMrest : ∀ g' ∈ rest, legal g' := fun g' hg' => hM g' (List.mem_cons_of_mem _ hg')
    have hbc_cons : binaryCost (g :: rest) = binaryCost rest + (if isBinary g then 1 else 0) := by
      unfold binaryCost; rw [List.filter_cons]; cases isBinary g <;> simp
    have hshape_inr : ∀ i, (∃ w', stF.2.getD i (Sum.inl false) = Sum.inr w') ↔
                           (∃ w', stT.2.getD i (Sum.inl false) = Sum.inr w') := by
      intro i
      cases hF : stF.2.getD i (Sum.inl false) <;> cases hT : stT.2.getD i (Sum.inl false)
      · simp
      · exfalso; obtain ⟨b, hb⟩ := (hshape i).mp ⟨_, hF⟩; rw [hT] at hb; cases hb
      · exfalso; obtain ⟨b, hb⟩ := (hshape i).mpr ⟨_, hT⟩; rw [hF] at hb; cases hb
      · simp
    set stF' := rcStep nOut stF g with hstF'
    set stT' := rcStep nOut stT g with hstT'
    set wx' := step wx g with hwx'
    set wy' := step wy g with hwy'
    have hlenF' : stF'.2.length = stF.2.length + 1 := rcStep_env_len nOut stF g
    have hlenT' : stT'.2.length = stF.2.length + 1 := by rw [rcStep_env_len, hlenFT]
    have hxlen' : wx'.length = stF'.2.length := by rw [hwx', hlenF']; simp [step, hxlen]
    have hylen' : wy'.length = stF'.2.length := by rw [hwy', hlenF']; simp [step, hylen]
    have hget_old_x : ∀ i < stF.2.length, wx'.getD i false = wx.getD i false := fun i hi => by
      rw [hwx', List.getD_eq_getElem _ _ (by simp [step]; omega), List.getD_eq_getElem _ _ (by omega)]
      simp [step, List.getElem_append_left (by omega : i < wx.length)]
    have hget_old_y : ∀ i < stF.2.length, wy'.getD i false = wy.getD i false := fun i hi => by
      rw [hwy', List.getD_eq_getElem _ _ (by simp [step]; omega), List.getD_eq_getElem _ _ (by omega)]
      simp [step, List.getElem_append_left (by omega : i < wy.length)]
    have hget_last_x : wx'.getD stF.2.length false = g.op.eval (g.inputs.map fun j => wx.getD j false) := by
      rw [hwx', ← hxlen, List.getD_eq_getElem _ _ (by simp [step])]; simp [step]
    have hget_last_y : wy'.getD stF.2.length false = g.op.eval (g.inputs.map fun j => wy.getD j false) := by
      rw [hwy', ← hylen, List.getD_eq_getElem _ _ (by simp [step])]; simp [step]
    have hrc_oldF : ∀ i < stF.2.length, stF'.2.getD i (Sum.inl false) = stF.2.getD i (Sum.inl false) :=
      rcStep_env_old_getD nOut stF g
    have hrc_oldT : ∀ i < stF.2.length, stT'.2.getD i (Sum.inl false) = stT.2.getD i (Sum.inl false) := fun i hi =>
      rcStep_env_old_getD nOut stT g i (by omega)
    have hle_restF := rcFold_binCost_le nOut rest stF'
    have hle_restT := rcFold_binCost_le nOut rest stT'
    have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := hg.1
    rcases hop with hop | hop | hop
    · have hbin : isBinary g = true := by simp [isBinary, hop]
      by_cases h2 : g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', stF.2.getD j (Sum.inl false) = Sum.inr w'
      · have h2T : g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', stT.2.getD j (Sum.inl false) = Sum.inr w' :=
          ⟨h2.1, fun j hj => (hshape_inr j).mp (h2.2 j hj)⟩
        obtain ⟨hcF, wF, hwF⟩ := rcStep_bin_keep nOut stF g (Or.inl hop) h2
        obtain ⟨hcT, wT, hwT⟩ := rcStep_bin_keep nOut stT g (Or.inl hop) h2T
        have hlast_eq : wx'.getD stF.2.length false = wy'.getD stF.2.length false := by
          rw [hget_last_x, hget_last_y]; congr 1; apply List.map_congr_left
          intro j hj; obtain ⟨w0, hw0⟩ := h2.2 j hj; exact hagreeF j w0 hw0
        apply ih hMrest wx' wy' stF' stT' hxlen' hylen' (by omega)
        · intro i
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi, hrc_oldT i hi]; exact hshape i
          · by_cases heq : i = stF.2.length
            · subst heq; rw [hwF, ← hlenFT, hwT]; simp
            · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
        · intro i w' hiw'
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
          · by_cases heq : i = stF.2.length
            · subst heq; exact hlast_eq
            · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
        · intro i w' hiw'
          by_cases hi : i < stF.2.length
          · rw [hrc_oldT i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeT i w' hiw'
          · by_cases heq : i = stF.2.length
            · subst heq; exact hlast_eq
            · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
        · intro i b hF hT
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi] at hF; rw [hrc_oldT i hi] at hT
            rw [hget_old_x i hi, hget_old_y i hi]; exact hsameInl i b hF hT
          · by_cases heq : i = stF.2.length
            · subst heq; rw [hwF] at hF; cases hF
            · rw [List.getD_eq_default _ _ (by omega)] at hF
              cases hF
              exact ⟨List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)⟩
        · simp only [hbc_cons, hbin, ite_true] at hcostF; rw [← hstF'] at hcF; omega
        · simp only [hbc_cons, hbin, ite_true] at hcostT; rw [← hstT'] at hcT; omega
      · have hnot2T : ¬ (g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', stT.2.getD j (Sum.inl false) = Sum.inr w') :=
          fun h2T => h2 ⟨h2T.1, fun j hj => (hshape_inr j).mpr (h2T.2 j hj)⟩
        have hcF := rcStep_bin_drop nOut stF g (Or.inl hop) hg.2 h2
        have hcT := rcStep_bin_drop nOut stT g (Or.inl hop) hg.2 hnot2T
        have hrestF : binaryCost (rest.foldl (rcStep nOut) stF').1 = binaryCost stF'.1 + binaryCost rest := by
          simp only [hbc_cons, hbin, ite_true] at hcostF; rw [← hstF'] at hcF; omega
        have hrestT : binaryCost (rest.foldl (rcStep nOut) stT').1 = binaryCost stT'.1 + binaryCost rest := by
          simp only [hbc_cons, hbin, ite_true] at hcostT; rw [← hstT'] at hcT; omega
        cases hlastF : stF'.2.getD stF.2.length (Sum.inl false) with
        | inl bf =>
          left
          refine rcFold_inr_agree nOut rest hMrest wx' wy' stF' hxlen' hylen' hrestF ?_
          intro i w' hiw'
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
          · by_cases heq : i = stF.2.length
            · subst heq; rw [hlastF] at hiw'; cases hiw'
            · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
        | inr wF =>
          cases hlastT : stT'.2.getD stF.2.length (Sum.inl false) with
          | inl bt =>
            right
            refine rcFold_inr_agree nOut rest hMrest wx' wy' stT' (by omega) (by omega) hrestT ?_
            intro i w' hiw'
            by_cases hi : i < stF.2.length
            · rw [hrc_oldT i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeT i w' hiw'
            · by_cases heq : i = stF.2.length
              · subst heq; rw [hlastT] at hiw'; cases hiw'
              · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
          | inr wT =>
            left
            have hlast_eq : wx'.getD stF.2.length false = wy'.getD stF.2.length false := by
              rw [hget_last_x, hget_last_y]; congr 1; apply List.map_congr_left
              intro j hj
              cases hjF : stF.2.getD j (Sum.inl false) with
              | inr w0 => exact hagreeF j w0 hjF
              | inl bF =>
                obtain ⟨bT, hjT⟩ := (hshape j).mp ⟨bF, hjF⟩
                have hbF : bF = true := (rcStep_bin_inr_no_kill nOut stF g (Or.inl hop) wF hlastF j hj bF hjF).1 hop
                have hbT : bT = true := (rcStep_bin_inr_no_kill nOut stT g (Or.inl hop) wT (by rw [hlenFT]; exact hlastT) j hj bT hjT).1 hop
                subst hbF; subst hbT
                have hxy := hsameInl j true hjF hjT
                exact hxy.1.trans hxy.2.symm
            refine rcFold_inr_agree nOut rest hMrest wx' wy' stF' hxlen' hylen' hrestF ?_
            intro i w' hiw'
            by_cases hi : i < stF.2.length
            · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
            · by_cases heq : i = stF.2.length
              · subst heq; exact hlast_eq
              · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
    · have hbin : isBinary g = true := by simp [isBinary, hop]
      by_cases h2 : g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', stF.2.getD j (Sum.inl false) = Sum.inr w'
      · have h2T : g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', stT.2.getD j (Sum.inl false) = Sum.inr w' :=
          ⟨h2.1, fun j hj => (hshape_inr j).mp (h2.2 j hj)⟩
        obtain ⟨hcF, wF, hwF⟩ := rcStep_bin_keep nOut stF g (Or.inr hop) h2
        obtain ⟨hcT, wT, hwT⟩ := rcStep_bin_keep nOut stT g (Or.inr hop) h2T
        have hlast_eq : wx'.getD stF.2.length false = wy'.getD stF.2.length false := by
          rw [hget_last_x, hget_last_y]; congr 1; apply List.map_congr_left
          intro j hj; obtain ⟨w0, hw0⟩ := h2.2 j hj; exact hagreeF j w0 hw0
        apply ih hMrest wx' wy' stF' stT' hxlen' hylen' (by omega)
        · intro i
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi, hrc_oldT i hi]; exact hshape i
          · by_cases heq : i = stF.2.length
            · subst heq; rw [hwF, ← hlenFT, hwT]; simp
            · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
        · intro i w' hiw'
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
          · by_cases heq : i = stF.2.length
            · subst heq; exact hlast_eq
            · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
        · intro i w' hiw'
          by_cases hi : i < stF.2.length
          · rw [hrc_oldT i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeT i w' hiw'
          · by_cases heq : i = stF.2.length
            · subst heq; exact hlast_eq
            · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
        · intro i b hF hT
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi] at hF; rw [hrc_oldT i hi] at hT
            rw [hget_old_x i hi, hget_old_y i hi]; exact hsameInl i b hF hT
          · by_cases heq : i = stF.2.length
            · subst heq; rw [hwF] at hF; cases hF
            · rw [List.getD_eq_default _ _ (by omega)] at hF
              cases hF
              exact ⟨List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)⟩
        · simp only [hbc_cons, hbin, ite_true] at hcostF; rw [← hstF'] at hcF; omega
        · simp only [hbc_cons, hbin, ite_true] at hcostT; rw [← hstT'] at hcT; omega
      · have hnot2T : ¬ (g.inputs.length = 2 ∧ ∀ j ∈ g.inputs, ∃ w', stT.2.getD j (Sum.inl false) = Sum.inr w') :=
          fun h2T => h2 ⟨h2T.1, fun j hj => (hshape_inr j).mpr (h2T.2 j hj)⟩
        have hcF := rcStep_bin_drop nOut stF g (Or.inr hop) hg.2 h2
        have hcT := rcStep_bin_drop nOut stT g (Or.inr hop) hg.2 hnot2T
        have hrestF : binaryCost (rest.foldl (rcStep nOut) stF').1 = binaryCost stF'.1 + binaryCost rest := by
          simp only [hbc_cons, hbin, ite_true] at hcostF; rw [← hstF'] at hcF; omega
        have hrestT : binaryCost (rest.foldl (rcStep nOut) stT').1 = binaryCost stT'.1 + binaryCost rest := by
          simp only [hbc_cons, hbin, ite_true] at hcostT; rw [← hstT'] at hcT; omega
        cases hlastF : stF'.2.getD stF.2.length (Sum.inl false) with
        | inl bf =>
          left
          refine rcFold_inr_agree nOut rest hMrest wx' wy' stF' hxlen' hylen' hrestF ?_
          intro i w' hiw'
          by_cases hi : i < stF.2.length
          · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
          · by_cases heq : i = stF.2.length
            · subst heq; rw [hlastF] at hiw'; cases hiw'
            · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
        | inr wF =>
          cases hlastT : stT'.2.getD stF.2.length (Sum.inl false) with
          | inl bt =>
            right
            refine rcFold_inr_agree nOut rest hMrest wx' wy' stT' (by omega) (by omega) hrestT ?_
            intro i w' hiw'
            by_cases hi : i < stF.2.length
            · rw [hrc_oldT i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeT i w' hiw'
            · by_cases heq : i = stF.2.length
              · subst heq; rw [hlastT] at hiw'; cases hiw'
              · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
          | inr wT =>
            left
            have hlast_eq : wx'.getD stF.2.length false = wy'.getD stF.2.length false := by
              rw [hget_last_x, hget_last_y]; congr 1; apply List.map_congr_left
              intro j hj
              cases hjF : stF.2.getD j (Sum.inl false) with
              | inr w0 => exact hagreeF j w0 hjF
              | inl bF =>
                obtain ⟨bT, hjT⟩ := (hshape j).mp ⟨bF, hjF⟩
                have hbF : bF = false := (rcStep_bin_inr_no_kill nOut stF g (Or.inr hop) wF hlastF j hj bF hjF).2 hop
                have hbT : bT = false := (rcStep_bin_inr_no_kill nOut stT g (Or.inr hop) wT (by rw [hlenFT]; exact hlastT) j hj bT hjT).2 hop
                subst hbF; subst hbT
                have hxy := hsameInl j false hjF hjT
                exact hxy.1.trans hxy.2.symm
            refine rcFold_inr_agree nOut rest hMrest wx' wy' stF' hxlen' hylen' hrestF ?_
            intro i w' hiw'
            by_cases hi : i < stF.2.length
            · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
            · by_cases heq : i = stF.2.length
              · subst heq; exact hlast_eq
              · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
    · have hbin : isBinary g = false := by simp [isBinary, hop]
      have hcF : binaryCost stF'.1 = binaryCost stF.1 := by
        rw [hstF']
        simp only [rcStep, hop]
        cases g.inputs with
        | nil => rfl
        | cons j _ =>
          dsimp only
          cases stF.2.getD j (Sum.inl false) with
          | inl _ => rfl
          | inr _ => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
      have hcT : binaryCost stT'.1 = binaryCost stT.1 := by
        rw [hstT']
        simp only [rcStep, hop]
        cases g.inputs with
        | nil => rfl
        | cons j _ =>
          dsimp only
          cases stT.2.getD j (Sum.inl false) with
          | inl _ => rfl
          | inr _ => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
      have hlast_cases :
          ((∃ b, stF'.2.getD stF.2.length (Sum.inl false) = Sum.inl b) ↔
           (∃ b, stT'.2.getD stF.2.length (Sum.inl false) = Sum.inl b)) ∧
          ((∃ w', stF'.2.getD stF.2.length (Sum.inl false) = Sum.inr w') →
            wx'.getD stF.2.length false = wy'.getD stF.2.length false) ∧
          (∀ b, stF'.2.getD stF.2.length (Sum.inl false) = Sum.inl b →
                stT'.2.getD stF.2.length (Sum.inl false) = Sum.inl b →
                wx'.getD stF.2.length false = b ∧ wy'.getD stF.2.length false = b) := by
        cases hgi : g.inputs with
        | nil =>
          have hlF : stF'.2.getD stF.2.length (Sum.inl false) = Sum.inl true := by
            rw [hstF']; simp only [rcStep, hop, hgi]
            rw [List.getD_eq_getElem _ _ (by simp)]; simp
          have hlT : stT'.2.getD stF.2.length (Sum.inl false) = Sum.inl true := by
            rw [hstT']; simp only [rcStep, hop, hgi]
            rw [← hlenFT, List.getD_eq_getElem _ _ (by simp)]; simp
          rw [hlF, hlT]
          refine ⟨(by simp), (fun ⟨_, h⟩ => by cases h), (fun b hb _ => ?_)⟩
          cases hb
          rw [hget_last_x, hget_last_y, hop, hgi]
          exact ⟨rfl, rfl⟩
        | cons j _ =>
          cases hjF : stF.2.getD j (Sum.inl false) with
          | inl bF =>
            obtain ⟨bT, hjT⟩ := (hshape j).mp ⟨bF, hjF⟩
            have hlF : stF'.2.getD stF.2.length (Sum.inl false) = Sum.inl (!bF) := by
              rw [hstF']; simp only [rcStep, hop, hgi, hjF]
              rw [List.getD_eq_getElem _ _ (by simp)]; simp
            have hlT : stT'.2.getD stF.2.length (Sum.inl false) = Sum.inl (!bT) := by
              rw [hstT']; simp only [rcStep, hop, hgi, hjT]
              rw [← hlenFT, List.getD_eq_getElem _ _ (by simp)]; simp
            rw [hlF, hlT]
            refine ⟨(by simp), (fun ⟨_, h⟩ => by cases h), (fun b hbF hbT => ?_)⟩
            have he1 : (!bF) = b := Sum.inl.inj hbF
            have he2 : (!bT) = b := Sum.inl.inj hbT
            have hbt : bF = bT := by
              have he : (!bF) = (!bT) := he1.trans he2.symm
              cases bF <;> cases bT <;> first | rfl | cases he
            subst hbt
            have hxy := hsameInl j bF hjF hjT
            rw [hget_last_x, hget_last_y, hop, hgi]
            simp only [GateOp.eval, List.map_cons, List.headD_cons, hxy.1, hxy.2, he1, and_self]
          | inr wF =>
            obtain ⟨wT, hjT⟩ := (hshape_inr j).mp ⟨wF, hjF⟩
            have hlF : stF'.2.getD stF.2.length (Sum.inl false) = Sum.inr (nOut + stF.1.length) := by
              rw [hstF']; simp only [rcStep, hop, hgi, hjF]
              rw [List.getD_eq_getElem _ _ (by simp)]; simp
            have hlT : stT'.2.getD stF.2.length (Sum.inl false) = Sum.inr (nOut + stT.1.length) := by
              rw [hstT']; simp only [rcStep, hop, hgi, hjT]
              rw [← hlenFT, List.getD_eq_getElem _ _ (by simp)]; simp
            rw [hlF, hlT]
            refine ⟨(by simp), (fun _ => ?_), (fun _ h _ => by cases h)⟩
            rw [hget_last_x, hget_last_y, hop, hgi]
            simp only [GateOp.eval, List.map_cons, List.headD_cons, hagreeF j wF hjF]
      apply ih hMrest wx' wy' stF' stT' hxlen' hylen' (by omega)
      · intro i
        by_cases hi : i < stF.2.length
        · rw [hrc_oldF i hi, hrc_oldT i hi]; exact hshape i
        · by_cases heq : i = stF.2.length
          · subst heq; exact hlast_cases.1
          · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      · intro i w' hiw'
        by_cases hi : i < stF.2.length
        · rw [hrc_oldF i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeF i w' hiw'
        · by_cases heq : i = stF.2.length
          · subst heq; exact hlast_cases.2.1 ⟨w', hiw'⟩
          · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
      · intro i w' hiw'
        by_cases hi : i < stF.2.length
        · rw [hrc_oldT i hi] at hiw'; rw [hget_old_x i hi, hget_old_y i hi]; exact hagreeT i w' hiw'
        · by_cases heq : i = stF.2.length
          · subst heq
            have hF_inr : ∃ w0, stF'.2.getD stF.2.length (Sum.inl false) = Sum.inr w0 := by
              cases hF : stF'.2.getD stF.2.length (Sum.inl false) with
              | inr w0 => exact ⟨w0, rfl⟩
              | inl b0 =>
                exfalso; obtain ⟨b1, hb1⟩ := hlast_cases.1.mp ⟨b0, hF⟩
                rw [hiw'] at hb1; cases hb1
            exact hlast_cases.2.1 hF_inr
          · rw [List.getD_eq_default _ _ (by omega)] at hiw'; cases hiw'
      · intro i b hF hT
        by_cases hi : i < stF.2.length
        · rw [hrc_oldF i hi] at hF; rw [hrc_oldT i hi] at hT
          rw [hget_old_x i hi, hget_old_y i hi]; exact hsameInl i b hF hT
        · by_cases heq : i = stF.2.length
          · subst heq; exact hlast_cases.2.2 b hF hT
          · rw [List.getD_eq_default _ _ (by omega)] at hF
            cases hF
            exact ⟨List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)⟩
      · simp only [hbc_cons, hbin, Bool.false_eq_true, ite_false, Nat.add_zero] at hcostF; omega
      · simp only [hbc_cons, hbin, Bool.false_eq_true, ite_false, Nat.add_zero] at hcostT; omega

lemma rcCircuit_binCost_two_elim (n k : ℕ) (hk : k < n) (gs : List Gate) (o : ℕ) (hM : ∀ g ∈ gs, legal g)
    (x1 x2 : List Bool) (hx1l : x1.length = n) (hx2l : x2.length = n)
    (hagree_xy : ∀ i < n, i ≠ k → x1.getD i false = x2.getD i false)
    (hdiff_xy : Circuit.eval ⟨gs, o⟩ x1 ≠ Circuit.eval ⟨gs, o⟩ x2)
    (z1 z2 : List Bool) (hz1l : z1.length = n) (hz2l : z2.length = n)
    (hz1k : z1.getD k false = false) (hz2k : z2.getD k false = false)
    (hdiff_zz : Circuit.eval ⟨gs, o⟩ z1 ≠ Circuit.eval ⟨gs, o⟩ z2)
    (w1 w2 : List Bool) (hw1l : w1.length = n) (hw2l : w2.length = n)
    (hw1k : w1.getD k false = true) (hw2k : w2.getD k false = true)
    (hdiff_ww : Circuit.eval ⟨gs, o⟩ w1 ≠ Circuit.eval ⟨gs, o⟩ w2) :
    ∃ val : Bool,
      let env0 : List (Bool ⊕ ℕ) := List.ofFn fun i : Fin n => if i.val = k then Sum.inl val else Sum.inr i.val
      binaryCost (rcCircuit n env0 gs o).1 + 2 ≤ binaryCost gs := by
  let envF : List (Bool ⊕ ℕ) := List.ofFn fun i : Fin n => if i.val = k then Sum.inl false else Sum.inr i.val
  let envT : List (Bool ⊕ ℕ) := List.ofFn fun i : Fin n => if i.val = k then Sum.inl true else Sum.inr i.val
  have hltF : binaryCost (rcCircuit n envF gs o).1 + 1 ≤ binaryCost gs :=
    rcCircuit_binCost_lt n k hk false gs o hM x1 x2 hx1l hx2l hagree_xy hdiff_xy z1 z2 hz1l hz2l hz1k hz2k hdiff_zz
  have hltT : binaryCost (rcCircuit n envT gs o).1 + 1 ≤ binaryCost gs :=
    rcCircuit_binCost_lt n k hk true gs o hM x1 x2 hx1l hx2l hagree_xy hdiff_xy w1 w2 hw1l hw2l hw1k hw2k hdiff_ww
  by_cases h2F : binaryCost (rcCircuit n envF gs o).1 + 2 ≤ binaryCost gs
  · exact ⟨false, h2F⟩
  by_cases h2T : binaryCost (rcCircuit n envT gs o).1 + 2 ≤ binaryCost gs
  · exact ⟨true, h2T⟩
  exfalso
  have hbc_rc : ∀ env : List (Bool ⊕ ℕ),
      binaryCost (rcCircuit n env gs o).1 = binaryCost (gs.foldl (rcStep n) ([], env)).1 := fun env => by
    dsimp only [rcCircuit]
    cases (gs.foldl (rcStep n) ([], env)).2.getD o (Sum.inl false) with
    | inr w' => rfl
    | inl b => cases b with
      | false => rfl
      | true => dsimp only; rw [binaryCost_append_one]; simp [isBinary]
  have hcostF : binaryCost (gs.foldl (rcStep n) ([], envF)).1 + 1 = binaryCost ([] : List Gate) + binaryCost gs := by
    have h0 : binaryCost ([] : List Gate) = 0 := rfl
    rw [← hbc_rc envF, h0, Nat.zero_add]; omega
  have hcostT : binaryCost (gs.foldl (rcStep n) ([], envT)).1 + 1 = binaryCost ([] : List Gate) + binaryCost gs := by
    have h0 : binaryCost ([] : List Gate) = 0 := rfl
    rw [← hbc_rc envT, h0, Nat.zero_add]; omega
  have henv_at : ∀ (val : Bool) (i : ℕ),
      (List.ofFn fun j : Fin n => if j.val = k then Sum.inl val else Sum.inr j.val).getD i (Sum.inl false) =
        if i < n then (if i = k then Sum.inl val else Sum.inr i) else Sum.inl false := fun val i => by
    by_cases hi : i < n
    · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]; simp [hi]
    · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [hi]
  have hcontra := rcFold_two_elim_contra n gs hM x1 x2 ([], envF) ([], envT)
    (by simp [envF, hx1l]) (by simp [envF, hx2l]) (by simp [envF, envT])
    (by intro i; dsimp only; rw [henv_at false i, henv_at true i]; split_ifs <;> simp)
    (by intro i w' hiw'; dsimp only at hiw'; rw [henv_at false i] at hiw'
        by_cases hi : i < n
        · simp only [hi, ite_true] at hiw'
          by_cases hik : i = k
          · simp [hik] at hiw'
          · exact hagree_xy i hi hik
        · simp [hi] at hiw')
    (by intro i w' hiw'; dsimp only at hiw'; rw [henv_at true i] at hiw'
        by_cases hi : i < n
        · simp only [hi, ite_true] at hiw'
          by_cases hik : i = k
          · simp [hik] at hiw'
          · exact hagree_xy i hi hik
        · simp [hi] at hiw')
    (by intro i b hF hT; dsimp only at hF hT; rw [henv_at false i] at hF; rw [henv_at true i] at hT
        by_cases hi : i < n
        · simp only [hi, ite_true] at hF hT
          by_cases hik : i = k
          · simp only [hik, ite_true] at hF hT; cases hF; cases hT
          · simp [hik] at hF
        · simp only [hi, ite_false] at hF; cases hF
          exact ⟨List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)⟩)
    hcostF hcostT
  have hinit_val : ∀ (val : Bool) (z : List Bool), z.length = n → z.getD k false = val →
      ∀ i, match (([] : List Gate), List.ofFn fun j : Fin n => if j.val = k then Sum.inl val else Sum.inr j.val).2.getD i (Sum.inl false) with
        | Sum.inl b0 => z.getD i false = b0
        | Sum.inr w' => w' < n + ([] : List Gate).length ∧ z.getD i false = (([] : List Gate).foldl step z).getD w' false := by
    intro val z hzl hzk i
    dsimp only; rw [henv_at val i]
    by_cases hi : i < n
    · simp only [hi, ite_true]
      by_cases hik : i = k
      · subst hik; simp only [ite_true]; exact hzk
      · simp [hik, hi]
    · simp only [hi, ite_false]
      exact List.getD_eq_default z false (by omega)
  rcases hcontra with hF_ag | hT_ag
  · cases hm : (gs.foldl (rcStep n) ([], envF)).2.getD o (Sum.inl false) with
    | inr w' => exact hdiff_xy (hF_ag o w' hm)
    | inl b =>
      have hz1 := (rcFold_eval_inv n gs z1 hz1l hM z1 ([], envF) (by simp [envF, hz1l]) (hinit_val false z1 hz1l hz1k)).2 o
      have hz2 := (rcFold_eval_inv n gs z2 hz2l hM z2 ([], envF) (by simp [envF, hz2l]) (hinit_val false z2 hz2l hz2k)).2 o
      rw [hm] at hz1 hz2; dsimp only at hz1 hz2
      exact hdiff_zz (hz1.trans hz2.symm)
  · cases hm : (gs.foldl (rcStep n) ([], envT)).2.getD o (Sum.inl false) with
    | inr w' => exact hdiff_xy (hT_ag o w' hm)
    | inl b =>
      have hw1 := (rcFold_eval_inv n gs w1 hw1l hM w1 ([], envT) (by simp [envT, hw1l]) (hinit_val true w1 hw1l hw1k)).2 o
      have hw2 := (rcFold_eval_inv n gs w2 hw2l hM w2 ([], envT) (by simp [envT, hw2l]) (hinit_val true w2 hw2l hw2k)).2 o
      rw [hm] at hw1 hw2; dsimp only at hw1 hw2
      exact hdiff_ww (hw1.trans hw2.symm)

lemma fixEnv_eval (k : ℕ) (hk : k < 7) (val : Bool) (gs : List Gate) (o : ℕ) (hM : ∀ g ∈ gs, legal g)
    (x : Fin 7 → Bool) (hxk : x ⟨k, hk⟩ = val) :
    let env0 : List (Bool ⊕ ℕ) := List.ofFn fun i : Fin 7 => if i.val = k then Sum.inl val else Sum.inr i.val
    let C' := rcCircuit 7 env0 gs o
    Circuit.eval ⟨C'.1, C'.2⟩ (List.ofFn x) = Circuit.eval ⟨gs, o⟩ (List.ofFn x) := by
  intro env0 C'
  have hprops := rcCircuit_props 7 7 env0 (by simp [env0]) gs o hM
  refine hprops.2.2 (List.ofFn x) (List.ofFn x) (by simp) (by simp) ?_
  intro i hi
  rw [List.getD_eq_getElem env0 _ (by simp [env0, hi])]
  change match (List.ofFn fun j : Fin 7 => if j.val = k then Sum.inl val else Sum.inr j.val)[i]'(by simp [hi]) with
    | Sum.inl b => (List.ofFn x).getD i false = b
    | Sum.inr w' => w' < 7 ∧ (List.ofFn x).getD i false = (List.ofFn x).getD w' false
  rw [List.getElem_ofFn]
  by_cases hik : i = k
  · subst hik; simp only [ite_true]; rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]; exact hxk
  · simp [hik, hi]

end PEqualNP.Outside.V_meta_96799__k14_aux.PairedValueTransfer

namespace PEqualNP.Outside.V_meta_96799__k14_aux.AntitoneFourteen
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_96799__k14_aux.PairedValueTransfer (legal binaryCost isBinary rcCircuit rcCircuit_props rcCircuit_binCost_two_elim fixEnv_eval)

def target (x : Fin 7 → Bool) := ((0x13573777577777*2^72+0x77135f377f577f777f) : ℕ).testBit (tableIndex x)
def positive (x : Fin 7 → Bool) := ((0xeca8c888a88888*2^72+0x88eca0c880a8808880) : ℕ).testBit (tableIndex x)
def point (z : ℕ) (i : Fin 7) := z.testBit i.val
def put (b : Bool) (y : Fin 6 → Bool) : Fin 7 → Bool := ![y 0,y 1,y 2,y 3,y 4,y 5,b]
def minor (b : Bool) (y : Fin 6 → Bool) := (if b then (0x1357377757777777 : ℕ) else 0x135f377f577f777f).testBit (tableIndex y)
def BinaryFloor (b : Bool) : Prop := ∀ (gs : List Gate) (o : ℕ),
  (∀ g∈gs,legal g) → (∀ y : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn y)=minor b y) → 10 ≤ binaryCost gs
set_option maxRecDepth 18000 in
theorem exactPin : ∀ b y, target (put b y)=minor b y := by decide +kernel

theorem twoGates (low : BinaryFloor false) (high : BinaryFloor true) (gs : List Gate) (o : ℕ)
    (law : ∀ g∈gs,legal g) (ev : ∀ x : Fin 7 → Bool,Circuit.eval ⟨gs,o⟩ (List.ofFn x)=target x) :
    12 ≤ binaryCost gs := by
  obtain ⟨b,saving⟩ := rcCircuit_binCost_two_elim 7 6 (by decide) gs o law
    (List.ofFn (point 3)) (List.ofFn (point 67)) (by simp) (by simp) (by decide +kernel)
    (by rw [ev,ev]; decide +kernel)
    (List.ofFn (point 7)) (List.ofFn (point 0)) (by simp) (by simp) (by decide +kernel) (by decide +kernel)
    (by rw [ev,ev]; decide +kernel)
    (List.ofFn (point 67)) (List.ofFn (point 64)) (by simp) (by simp) (by decide +kernel) (by decide +kernel)
    (by rw [ev,ev]; decide +kernel)
  let fixed : List (Bool ⊕ ℕ) := List.ofFn fun i : Fin 7 => if i.val=6 then Sum.inl b else Sum.inr i.val
  let C := rcCircuit 7 fixed gs o
  change binaryCost C.1+2 ≤ binaryCost gs at saving
  have fok := rcCircuit_props 7 7 fixed (by simp [fixed]) gs o law
  let project : List (Bool ⊕ ℕ) := [Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inr 4,Sum.inr 5,Sum.inl b]
  let D := rcCircuit 6 project C.1 C.2
  have step := rcCircuit_props 7 6 project (by simp [project]) C.1 C.2 fok.1
  have runs (y : Fin 6 → Bool) : Circuit.eval ⟨D.1,D.2⟩ (List.ofFn y)=minor b y := by
    have he : Circuit.eval ⟨C.1,C.2⟩ (List.ofFn (put b y))=target (put b y) :=
      (fixEnv_eval 6 (by decide) b gs o law (put b y) rfl).trans (ev _)
    rw [step.2.2 (List.ofFn (put b y)) (List.ofFn y) (by simp) (by simp) ?_,he,exactPin]
    intro i hi
    interval_cases i <;> simp [project,put]
  have both : BinaryFloor b := by cases b <;> assumption
  have flo := both D.1 D.2 step.1 runs
  have cost : binaryCost D.1≤binaryCost C.1 := step.2.1
  omega

def circuit : Circuit := ⟨[⟨.or, [6,3]⟩, ⟨.or, [7,2]⟩, ⟨.and, [1,8]⟩, ⟨.and, [4,2]⟩, ⟨.or, [5,3]⟩, ⟨.and, [10,11]⟩, ⟨.or, [9,12]⟩, ⟨.and, [0,13]⟩, ⟨.and, [1,5]⟩, ⟨.and, [15,3]⟩, ⟨.or, [2,4]⟩, ⟨.and, [16,17]⟩, ⟨.or, [14,18]⟩, ⟨.not, [19]⟩],20⟩
theorem realizes : HasCircuitSize 7 target 14 := by
  refine ⟨circuit,?_,by decide +kernel,?_⟩
  · simp [FanInTwo,circuit]
  · decide +kernel

end PEqualNP.Outside.V_meta_96799__k14_aux.AntitoneFourteen

namespace PEqualNP.Outside.V_meta_96799__k14_aux.CofactorTraceRebuild
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.V_meta_96799__k14_aux.PairedValueTransfer (legal binaryCost isBinary)
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))

def observed (w : List ℕ) (i : ℕ) : List Bool := w.map (fun x => x.testBit i)

theorem locate {a : ℕ} {w : List ℕ} (h : a∈w) :
    ∃ j, ∀ i, (observed w i).getD j false=a.testBit i := by
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem h
  exact ⟨j,fun i => by simp [observed,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,hj,e]⟩

theorem firstGate (g : Gate) (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨g::gs,o⟩ x = Circuit.eval ⟨gs,o⟩ (x++[g.op.eval (g.inputs.map (fun j => x.getD j false))]) := rfl

theorem realize {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (trace : Live R m T k t S) :
    ∀ w : List ℕ, (∀ a∈S,a∈w) →
    ∃ (gs : List Gate) (o : ℕ), (∀ g∈gs,legal g) ∧ gs.length=k ∧ binaryCost gs + t=k ∧
      ∀ i, m.testBit i=true → Circuit.eval ⟨gs,o⟩ (observed w i)=T.testBit i := by
  induction trace with
  | stop =>
    intro w pool
    obtain ⟨j,read⟩ := locate (pool _ (Finset.mem_singleton_self _))
    exact ⟨[],j,by simp,rfl,rfl,fun i _ => read i⟩
  | @un k t a U sub ih =>
    intro w pool
    obtain ⟨j,read⟩ := locate (pool a (Finset.mem_insert_self _ _))
    let g : Gate := ⟨.not,[j]⟩
    have nxt : ∀ v∈insert (a ^^^ m) U, v∈w++[a ^^^ m] := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|old
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ (pool v (Finset.mem_insert_of_mem old))
    obtain ⟨gs,o,lg,len,bins,output⟩ := ih _ nxt
    have law : legal g := by simp [g,legal]
    refine ⟨g::gs,o,?_,by simp [len],?_,?_⟩
    · simpa using And.intro law lg
    · have eq : binaryCost (g::gs)=binaryCost gs := by simp [binaryCost,isBinary,g]
      omega
    · intro i mask
      rw [firstGate]
      have e : observed (w++[a ^^^ m]) i=observed w i++[g.op.eval (g.inputs.map (fun j => (observed w i).getD j false))] := by
        simp only [observed,List.map_append,List.map_singleton,Nat.testBit_xor,mask]
        change _ = _ ++ [!((observed w i).getD j false)]
        rw [read i]
        cases a.testBit i <;> rfl
      rw [←e]
      exact output i mask
  | @bi k t d a b U distinct allowed sub ih =>
    intro w pool
    obtain ⟨j,hj⟩ := locate (pool a (Finset.mem_insert_self _ _))
    obtain ⟨v,hv⟩ := locate (pool b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    let g : Gate := ⟨if d then .or else .and,[j,v]⟩
    have nxt : ∀ x∈insert (op d a b) U, x∈w++[op d a b] := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|old
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ (pool x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem old)))
    obtain ⟨gs,o,lg,len,bins,output⟩ := ih _ nxt
    have law : legal g := by cases d <;> simp [g,legal]
    refine ⟨g::gs,o,?_,by simp [len],?_,?_⟩
    · simpa using And.intro law lg
    · have eq : binaryCost (g::gs)=binaryCost gs+1 := by cases d <;> simp [binaryCost,List.filter_cons,isBinary,g]
      omega
    · intro i mask
      rw [firstGate]
      have e : observed (w++[op d a b]) i=observed w i++[g.op.eval (g.inputs.map (fun j => (observed w i).getD j false))] := by
        rw [show observed (w++[op d a b]) i=observed w i++[(op d a b).testBit i] by simp [observed]]
        have atJ := hj i
        have atV := hv i
        simp only [List.getD_eq_getElem?_getD] at atJ atV
        cases d <;> simp [g,op,GateOp.eval,atJ,atV,Nat.testBit_and,Nat.testBit_or]
      rw [←e]
      exact output i mask

theorem binaryCap {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (trace : Live R m T k t S)
    (w : List ℕ) (pool : ∀ a∈S,a∈w)
    (complete : ∀ x : Fin 7 → Bool, ∃ i, m.testBit i=true ∧ observed w i=List.ofFn x ∧
      T.testBit i=PEqualNP.Outside.V_meta_96799__k14_aux.AntitoneFourteen.target x)
    (low : PEqualNP.Outside.V_meta_96799__k14_aux.AntitoneFourteen.BinaryFloor false)
    (high : PEqualNP.Outside.V_meta_96799__k14_aux.AntitoneFourteen.BinaryFloor true) : 12+t≤k := by
  obtain ⟨gs,o,lg,_,count,rep⟩ := realize trace w pool
  have eq (x : Fin 7 → Bool) : Circuit.eval ⟨gs,o⟩ (List.ofFn x)=PEqualNP.Outside.V_meta_96799__k14_aux.AntitoneFourteen.target x := by
    obtain ⟨i,active,raw,h⟩ := complete x
    exact raw ▸ (rep i active).trans h
  have floor := PEqualNP.Outside.V_meta_96799__k14_aux.AntitoneFourteen.twoGates low high gs o lg eq
  omega

end PEqualNP.Outside.V_meta_96799__k14_aux.CofactorTraceRebuild

namespace PEqualNP.Outside.V_meta_96799__k14_aux.ArchiveRepair
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_96799__k14.ProjectedSearch
open PEqualNP.Outside.V_meta_96799__k14_aux.AntitoneFourteen (BinaryFloor)

def packedMask : ℕ := ((((((((((((((((((0x1ffbff5ffadbff5ffd*2^72+0x6d5ffadaffeadaaabf)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5577fbb)*2^72+0xaf5eebdb75edbb6dff)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^18)-1)*2^126)*2^72+0x1ffbff5ffadbff5ffd)*2^72+0x6d5ffadaffeadaaabf)*2^72+0xeffaffafff57fd7fad)*2^72+0xbbfeb6bfddb5577fbb)*2^72+0xaf5eebdb75edbb6dff)*2^72+0xdfeeedffffb7fffebf)*2^72+0xfff775ffffbbb7ffff)*2^146)-1)
def packedTarget : ℕ := ((((((((0x7feffd7feb6ffd7ff5*2^72+0xb57feb6bffab6aaaff)*2^72+0xbfebfebffd5ff5feb6)*2^72+0xeffadaff76d55dfeee)*2^72+0xbd7baf6dd7b6edb7ff)*2^72+0x7fbbb7fffedffffaff)*2^72+0xffddd7fffeeedffffb)*2^72+0xffff13573777577777)*2^72+0x77135f377f577f777f)
def packedInputs : List ℕ := [((((((((((((((((((0x16bbd716ba5bd7135d*2^72+0x2d56ba5afaea5aaaaa)*2^72+0xeeb89bafb716dc57a5)*2^72+0xba5e96abdcb5577f83)*2^72+0xa05ee81b75edbb6dff)*2^72+0xdfe0ec000037fffe80)*2^72+0x775ffffbbb7ffff)*2^18)-1)*2^128)*2^72+0xffc00006ffc0004)*2^72+0x31000063ff88622200)*2^72+0x3fe0003ffc5ff00086)*2^72+0xe00018ff70c45ca606)*2^72+0x8039a024c392649297)*2^72+0x2c81b294a24a53aa52)*2^72+0xb08cc2958e664a5659)*2^72+0x4acbaaaaaaaaaaaaaa)*2^72+0xaaaaaaaaaaaaaaaaaa),((((((((((((((((((0x1b5aeb5f58caeb5fad*2^72+0x655f58ca9d6acaaab5)*2^72+0x6b5af58feb456d6dac)*2^72+0xbbb632b5dd95577fb8)*2^72+0x2f40ebdb740dbb6dff)*2^72+0xdfee0dffffb00000bf)*2^72+0xfff77400003bb7ffff)*2^18)-1)*2^128)*2^72+0x7fe300007ff1)*2^72+0x847fe3080023088800)*2^72+0x3fe3ffd0001fe30)*2^72+0xeff8c20076111c5a60)*2^72+0x1d0287495024a9216b)*2^72+0x1b181161dcc58a502c)*2^72+0x6755516360aa858da8)*2^72+0xb1b5cccccccccccccc)*2^72+0xcccccccccccccccccc),((((((((((((((((((0x1ceb1d1cea139d5474*2^72+0x6c1cea12f3a0d8283b)*2^72+0xace8dea93d16f55a8d)*2^72+0x8b7a84af45b0517fbb)*2^72+0x805e0bc305e1830c00)*2^72+0x1feee0000037fffebf)*2^72+0xfff075ffff83b00001)*2^18)-1)*2^128)*2^72+0x7fe0007fe80ffd0001)*2^72+0xb07fe80bff8360a0ff)*2^72+0x8003fe80001ff40036)*2^72+0xffa02ff06c1416cea)*2^72+0x1582b0c15860c35b0)*2^72+0x55ba85b92a96ecbab7)*2^72+0x5bc195bab60cd6eac2)*2^72+0xdd5ef0f0f0f0f0f0f0)*2^72+0xf0f0f0f0f0f0f0f0f0),((((((((((((((((0xeb9d72cb841d72f5c*2^72+0xa00eb96c52e06d401e)*2^72+0xe7b97384e723bcb794)*2^72+0x9de5b1b44da813fdd)*2^72+0xd78005ec02f601b000)*2^72+0xff776ffffc000005f)*2^72+0xfffb82ffffdc1bffff)*2^147)*2^72+0x7feffd00000ffd7ff4)*2^72+0x7feb6000036a00ff)*2^72+0xbfe80000001ff5fe80)*2^72+0xffad80006d401b8ae)*2^72+0xac002d6016b00d86e0)*2^72+0x672ba6ee3c1bb0d2dd)*2^72+0x9d5816ecfac0dbb3b3)*2^72+0x7670ff00ff00ff00ff)*2^72+0xff00ff00ff00ff00),(((((((((((((((((0x3b4768bb45b6*2^72+0x6831a0103b45b5ed14)*2^72+0x20007d1f45f45be8af)*2^72+0x20e40207b16d763840)*2^72+0xff775ebdc0000bdb)*2^72+0x7000003fdddbffff6f)*2^72+0xfffc0000000bffff77)*2^153)*2^72+0x7feffd7feb6000)*2^72+0x7feb6bffa800)*2^72+0xffbfebfebffd4000)*2^72+0xffadaff700001)*2^72+0xceecb56b80001736e0)*2^72+0x73279bb373fcedcff)*2^72+0x18e7e180173f3cee1c)*2^72+0xfcc39f98ffff0000ff)*2^72+0xff0000ffff0000ffff)*2^16),(((((((((((((((((((0x1dc3b*2^72+0x85dc2dbb85ee16d59c)*2^72+0x80c70080003f0fc2f)*2^72+0xc2df857e17c2dbbe02)*2^72+0x3c0100007fbbaf5ee)*2^72+0xbdb70000000001feee)*2^72+0xdffffb7fffebffff77)*2^134)*2^72+0x7f)*2^72+0xeffd7feb6ffd7ff5b5)*2^72+0xffbf)*2^72+0xebfebffd5ff5feb6e0)*2^72+0x1f2ceb9)*2^72+0x73ae6dc0000007c27e)*2^72+0x33b7cff0df3fe2f9fe)*2^72+0x1dc7cfc0001f3f03e7)*2^72+0xe0ffffffff00000001)*2^32)-1)*2^32),((((((((((((((((0x780f01780b6f017c05*2^72+0xb5780b6be02b6aaa00)*2^72+0x380000000000)*2^72+0x80000000400011feee)*2^72+0xbd7baf6dd7b6edb7ff)*(1<<<279))*2^72+0x3ff7febff5b7febf)*2^72+0xfadabff5b5ffd5b555)*2^80)*2^72+0xfe77)*2^72+0x5ebd97b6cbdb66dbfe)*2^72+0x3f8000fe0007f)*2^17)*2^72+0x7f000001fc003f801)*2^64)-1)*2^64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem archiveData : packedMask=mz 0 ∧ packedTarget=tz 0 ∧ packedInputs=rawP.map (fun w => w &&& mz 0) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allInputs : ∀ x : Fin 7 → Bool,
    packedMask.testBit (tableIndex x)=true ∧ PEqualNP.Outside.V_meta_96799__k14_aux.CofactorTraceRebuild.observed packedInputs (tableIndex x)=List.ofFn x ∧
    packedTarget.testBit (tableIndex x)=PEqualNP.Outside.V_meta_96799__k14_aux.AntitoneFourteen.target x := by decide +kernel

theorem translate {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) :
    PEqualNP.Outside.V_meta_96799__k14_aux.CofactorTraceRebuild.Live R m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi ne valid _ ih => exact .bi ne valid ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap {k t : ℕ} {S : Finset ℕ} (hS : (S : Set ℕ)⊆C (mz 0) (WZ [] 0))
    (hl : Live Z0 (mz 0) (tz 0) k t S)
    (smaller : ∀ j<k, ¬Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0)))
    (low : BinaryFloor false) (high : BinaryFloor true) : 12+t≤k := by
  have minimal : Min Z0 (mz 0) (tz 0) k t S := ⟨hl,by
    intro j less hs
    apply smaller j less (hs.mono le_rfl ?_)
    rintro v (hv|hc)
    · exact hS hv
    · exact Or.inr hc⟩
  have bounds : ∀ w∈S,w &&& mz 0=w := by
    intro w hw
    rcases hS hw with ⟨v,hv,rfl⟩|hc
    · rw [Nat.and_assoc,Nat.and_self]
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
      rcases hc with rfl|rfl <;> simp
  obtain ⟨notZero,notOne⟩ := minimal.proper (by decide +kernel) (by decide +kernel) (by decide +kernel) bounds
  have supply (a : ℕ) (ha : a∈S) : a∈packedInputs := by
    rcases hS ha with ⟨v,hv,rfl⟩|hc
    · rw [archiveData.2.2]
      have mem : v∈rawP := by simpa [rawL] using hv
      exact List.mem_map.mpr ⟨v,mem,rfl⟩
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
      rcases hc with rfl|rfl
      · exact False.elim (notZero ha)
      · exact False.elim (notOne ha)
  apply PEqualNP.Outside.V_meta_96799__k14_aux.CofactorTraceRebuild.binaryCap (translate hl) packedInputs supply _ low high
  intro x
  exact ⟨tableIndex x, by simpa only [←archiveData.1,←archiveData.2.1] using allInputs x⟩

theorem narrow (low : BinaryFloor false) (high : BinaryFloor true) : Imp [] 0 14 := by
  apply excludeTraceCases
  intro t ht k S hk sub run smaller
  have upper := cap sub run smaller low high
  have small : t=0 ∨ t=1 := by omega
  rcases small with rfl|rfl
  · exact noMonotoneRoot sub run
  · exact oneInversionCase (by decide : 14≤15) predecessorOK predecessorValid predecessorComplete hk sub run smaller

theorem revisedValue (low : BinaryFloor false) (high : BinaryFloor true) :
    HasCircuitSize 7 PEqualNP.Outside.V_meta_96799__k14_aux.AntitoneFourteen.target 14 ∧
    ∀ s, HasCircuitSize 7 PEqualNP.Outside.V_meta_96799__k14_aux.AntitoneFourteen.target s → 14≤s := by
  refine ⟨PEqualNP.Outside.V_meta_96799__k14_aux.AntitoneFourteen.realizes,?_⟩
  rintro s ⟨D,legal,sz,eval⟩
  by_contra! small
  exact narrow low high D.size (by omega) (bridge D legal eval)
end PEqualNP.Outside.V_meta_96799__k14_aux.ArchiveRepair

namespace PEqualNP.Outside.V_meta_96799__k14_aux.CommonCofactor

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)
end Live

abbrev W := BitVec 60
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def goal : W := (-1 : BitVec 30) ++ (0 : BitVec 30)
abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

set_option maxRecDepth 100000 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

set_option maxRecDepth 100000 in
theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 100000 in
theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 100000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 60 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 60)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

set_option maxRecDepth 100000 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 60) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 60) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 100000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 60) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (BitVec.ofNat 60 0)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

set_option maxRecDepth 100000 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 100000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 100000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

section Fast

def nP : ℕ := 30
def fullM : ℕ := 2 ^ nP - 1
def hiM : ℕ := Nat.shiftLeft (2 ^ nP - 1) nP
def allM : ℕ := 2 ^ (nP + nP) - 1
def sp (x : ℕ) : ℕ := Nat.xor (Nat.shiftRight x nP) x
noncomputable def cutN (l : List ℕ) : ℕ := List.rec 0 (fun w _ ih => Nat.lor (Nat.xor (Nat.shiftRight w nP) w) ih) l
noncomputable def memN (z : ℕ) (l : List ℕ) : Bool := List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l
noncomputable def app (l r : List ℕ) : List ℕ := List.rec r (fun w _ ih => w :: ih) l
noncomputable def isGoal (ws : List ℕ) : Bool :=
  List.rec false (fun w t _ => List.rec (Bool.rec (Nat.beq w fullM) true (Nat.beq w hiM)) (fun _ _ _ => false) t) ws
noncomputable def anyK (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) : Bool :=
  List.rec false (fun c _ ih => Bool.rec ih true (f c.1 c.2)) l
noncomputable def hdK (l : List (ℕ × List ℕ)) : ℕ × List ℕ := List.rec (0, []) (fun c _ _ => c) l
noncomputable def dz (base z : ℕ) : ℕ := Nat.sub allM (Nat.lor (Nat.xor (Nat.shiftRight z nP) z) base)
noncomputable def keep2 (e1 a b : ℕ) (r : List ℕ) (z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Nat.rec tail (fun e2 _ => (e2, z :: a :: b :: r) :: tail) e1
noncomputable def keepB (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec (keep2 e1 a b r z tail) ((e1, z :: b :: r) :: keep2 e1 a b r z tail)
    (Nat.beq (dz (Nat.lor base (sp b)) z) 0)
noncomputable def keepA (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec (keepB e1 a b r base z tail) ((e1, z :: a :: r) :: keepB e1 a b r base z tail)
    (Nat.beq (dz (Nat.lor base (sp a)) z) 0)
noncomputable def keeps (e a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Nat.rec tail (fun e1 _ => keepA e1 a b r base z tail) e
noncomputable def cand0 (e a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec (keeps e a b r base z tail) ((e, z :: r) :: keeps e a b r base z tail) (Nat.beq (dz base z) 0)
noncomputable def cand (e thr a b : ℕ) (ws r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec tail (Bool.rec (cand0 e a b r base z tail) tail (memN z ws)) (Nat.ble thr z)
noncomputable def opsN (a b : ℕ) : List ℕ := [Nat.land a b, Nat.lor a b, Nat.xor a (Nat.land a b), Nat.xor b (Nat.land a b)]
noncomputable def pairKS (e thr a b : ℕ) (ws r : List ℕ) (base : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  cand e thr a b ws r base (Nat.land a b) (cand e thr a b ws r base (Nat.lor a b)
    (cand e thr a b ws r base (Nat.xor a (Nat.land a b)) (cand e thr a b ws r base (Nat.xor b (Nat.land a b)) tail)))
noncomputable def forceN (z : ℕ) (k : ℕ → List (ℕ × List ℕ)) : List (ℕ × List ℕ) := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
noncomputable def revK (pre acc : List ℕ) (k : List ℕ → List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  List.rec (fun acc => k acc) (fun p _ ih acc => ih (p :: acc)) pre acc
noncomputable def insK (x : ℕ) (l : List ℕ) (k : List ℕ → List (ℕ × List ℕ)) : List ℕ → List (ℕ × List ℕ) :=
  List.rec (fun pre => revK pre [x] k)
    (fun y ys ih pre => Bool.rec (ih (y :: pre)) (revK pre (x :: y :: ys) k) (Nat.ble x y)) l
noncomputable def mkR (thr : ℕ) (sk rest : List ℕ) (k : List ℕ → List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Nat.rec (revK sk rest k) (fun _ _ => revK sk rest (fun L => List.rec (k []) (fun h t _ => insK h t k []) L)) thr
noncomputable def sortK (l : List ℕ) : (List ℕ → List (ℕ × List ℕ)) → List (ℕ × List ℕ) :=
  List.rec (fun k => k []) (fun x _ ih k => ih (fun s => forceN x (fun x' => insK x' s k []))) l
noncomputable def canonMap (l : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  List.rec [] (fun c _ ih => Nat.rec
    (List.rec ih (fun z t _ => sortK t (fun s => forceN z (fun z' => (Nat.zero, z' :: s) :: ih))) c.2)
    (fun _ _ => c :: ih) c.1) l
noncomputable def prodN (z : ℕ) (l : List ℕ) : ℕ := List.rec 1 (fun w _ ih => Nat.mul ih (Nat.xor z w)) l
noncomputable def candZ (thr : ℕ) (ws r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec tail (Bool.rec (forceN z (fun z' => (Nat.zero, z' :: r) :: tail)) tail (Nat.beq (prodN z ws) 0))
    (Nat.beq (Nat.add (dz base z) (Nat.sub thr z)) 0)
noncomputable def pairZ (thr a b : ℕ) (ws r : List ℕ) (base : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  candZ thr ws r base (Nat.land a b) (candZ thr ws r base (Nat.lor a b)
    (candZ thr ws r base (Nat.xor a (Nat.land a b)) (candZ thr ws r base (Nat.xor b (Nat.land a b)) tail)))
noncomputable def pairK (e thr a b : ℕ) (ws r : List ℕ) (base : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Nat.rec (pairZ thr a b ws r base tail) (fun _ _ => pairKS e thr a b ws r base tail) e
noncomputable def flt0 (a b base : ℕ) : Bool :=
  Nat.beq (Nat.mul
    (Nat.mul (Nat.sub allM (Nat.lor (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b)) base))
      (Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (Nat.xor (Nat.shiftRight a nP) a) (Nat.xor (Nat.shiftRight b nP) b))
        (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b))) base)))
    (Nat.mul
      (Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (Nat.shiftRight a nP) a)
        (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b))) base))
      (Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (Nat.shiftRight b nP) b)
        (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b))) base)))) 0
noncomputable def fltT (_ _ _ : ℕ) : Bool := true
noncomputable def innerK (flt : ℕ → ℕ → ℕ → Bool) (e thr : ℕ) (ws : List ℕ) (a : ℕ) (post : List ℕ) :
    ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ) :=
  List.rec (fun _ _ tail => tail)
    (fun b rest ih acc sk tail =>
      Bool.rec (ih (Nat.lor acc (Nat.xor (Nat.shiftRight b nP) b)) (b :: sk) tail)
        (mkR thr sk rest (fun r => pairK e thr a b ws r (Nat.lor acc (cutN rest))
          (ih (Nat.lor acc (Nat.xor (Nat.shiftRight b nP) b)) (b :: sk) tail)))
        (flt a b (Nat.lor acc (cutN rest))))
    post
noncomputable def outerK (flt : ℕ → ℕ → ℕ → Bool) (e thr : ℕ) (ws : List ℕ) (post : List ℕ) :
    ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ) :=
  List.rec (fun _ _ tail => tail)
    (fun a post ih acc pre tail =>
      innerK flt e thr ws a post acc pre (ih (Nat.lor acc (Nat.xor (Nat.shiftRight a nP) a)) (a :: pre) tail))
    post
noncomputable def kidsG (flt : ℕ → ℕ → ℕ → Bool) (e h : ℕ) (t ws : List ℕ) : List (ℕ × List ℕ) :=
  innerK flt e 0 ws h t hiM []
    (outerK flt e h ws t (Nat.lor hiM (Nat.xor (Nat.shiftRight h nP) h)) [h] [])
noncomputable def kids (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  List.rec [] (fun h t _ => Nat.rec (kidsG flt0 e h t ws) (fun _ _ => canonMap (kidsG fltT e h t ws)) e) ws
noncomputable def kidsRoot (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  canonMap (Nat.rec (outerK flt0 e 0 ws ws hiM [] []) (fun _ _ => outerK fltT e 0 ws ws hiM [] []) e)
noncomputable def crossC (l : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (fun p q => Bool.rec (Bool.rec true false (Nat.beq q 0)) false (Nat.beq p 0))
    (fun w _ ih p q =>
      Bool.rec (Bool.rec (Bool.rec (ih (Nat.xor p (Nat.land p w)) (Nat.xor q (Nat.land q (Nat.shiftRight w nP))))
        true (ih (Nat.land p w) (Nat.land q (Nat.shiftRight w nP)))) false (Nat.beq q 0)) false (Nat.beq p 0))
    l
noncomputable def collOK (c : ℕ) (ws : List ℕ) : Bool := Nat.rec true (fun _ _ => Bool.rec true false (crossC ws fullM fullM)) c
noncomputable def node (c k : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (fun _ ws => isGoal ws)
    (fun _ ih e ws => Bool.rec (Bool.rec false (anyK ih (kids e ws)) (collOK c ws)) true (isGoal ws)) k
noncomputable def root (c k e : ℕ) (ws : List ℕ) : Bool := Bool.rec (anyK (node c k) (kidsRoot e ws)) true (isGoal ws)
noncomputable def cutFull (ws : List ℕ) : Bool := Nat.beq (Nat.sub allM (Nat.lor (cutN ws) hiM)) 0
noncomputable def searchN (c k : ℕ) (inputs : List ℕ) : Bool :=
  inputs.sublists.any fun ws => decide (ws.length ≤ k + 2) && cutFull ws && root c k (k + 2 - ws.length) ws

set_option maxRecDepth 100000 in
theorem brec_eq {α : Type} (x y : α) (c : Bool) : (Bool.rec x y c : α) = if c = true then y else x := by
  cases c <;> rfl

set_option maxRecDepth 100000 in
theorem sp_bit (x i : ℕ) : (sp x).testBit i = Bool.xor (x.testBit (nP + i)) (x.testBit i) := by
  rw [show sp x = (x >>> nP) ^^^ x from rfl, Nat.testBit_xor, Nat.testBit_shiftRight]

set_option maxRecDepth 100000 in
theorem cutN_bit (l : List ℕ) (i : ℕ) : (cutN l).testBit i = true ↔ ∃ w ∈ l, (sp w).testBit i = true := by
  induction l with
  | nil => simp [show cutN [] = 0 from rfl]
  | cons w l ih =>
    rw [show cutN (w :: l) = sp w ||| cutN l from rfl, Nat.testBit_or, Bool.or_eq_true, ih]
    simp

set_option maxRecDepth 100000 in
theorem ge_of_bits (m x : ℕ) (h : ∀ i < m, x.testBit i = true) : 2 ^ m - 1 ≤ x := by
  have e : x % 2 ^ m = 2 ^ m - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < m
    · simp [hi, h i hi]
    · simp [hi]
  rw [← e]
  exact Nat.mod_le _ _

set_option maxRecDepth 100000 in
theorem hiM_bit (i : ℕ) (h1 : nP ≤ i) (h2 : i < nP + nP) : hiM.testBit i = true := by
  rw [show hiM = (2 ^ nP - 1) <<< nP from rfl, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

set_option maxRecDepth 100000 in
theorem pass_of (base z : ℕ) (hlo : ∀ i < nP, (sp z).testBit i = true ∨ base.testBit i = true)
    (hhi : ∀ i, nP ≤ i → i < nP + nP → base.testBit i = true) : Nat.beq (dz base z) 0 = true := by
  have le : allM ≤ sp z ||| base := by
    apply ge_of_bits
    intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases c : i < nP
    · exact hlo i c
    · exact Or.inr (hhi i (by omega) hi)
  have z0 : dz base z = 0 := Nat.sub_eq_zero_of_le le
  rw [z0]
  rfl

def accOK (acc : ℕ) (sk : List ℕ) : Prop :=
  (∀ i, nP ≤ i → i < nP + nP → acc.testBit i = true) ∧
  (∀ w ∈ sk, ∀ i, (sp w).testBit i = true → acc.testBit i = true)

set_option maxRecDepth 100000 in
theorem accOK_nil : accOK hiM [] := ⟨hiM_bit, by simp⟩

set_option maxRecDepth 100000 in
theorem accOK_cons {acc : ℕ} {sk : List ℕ} (h : accOK acc sk) (b : ℕ) :
    accOK (Nat.lor acc (Nat.xor (Nat.shiftRight b nP) b)) (b :: sk) := by
  change accOK (acc ||| sp b) (b :: sk)
  refine ⟨fun i h1 h2 => ?_, fun w hw i hi => ?_⟩
  · rw [Nat.testBit_or, h.1 i h1 h2]; rfl
  · rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr hi
    · exact Or.inl (h.2 w hw i hi)

set_option maxRecDepth 100000 in
theorem forceN_eq (z : ℕ) (k : ℕ → List (ℕ × List ℕ)) : forceN z k = k z := by
  cases z <;> rfl

set_option maxRecDepth 100000 in
theorem revK_eq (k : List ℕ → List (ℕ × List ℕ)) : ∀ (pre acc : List ℕ), revK pre acc k = k (pre.reverse ++ acc) := by
  intro pre
  induction pre with
  | nil => intro acc; rfl
  | cons p pre ih =>
    intro acc
    change revK pre (p :: acc) k = k ((p :: pre).reverse ++ acc)
    rw [ih, List.reverse_cons, List.append_assoc]
    rfl

set_option maxRecDepth 100000 in
theorem insK_eq (x : ℕ) : ∀ l : List ℕ, ∃ r : List ℕ, r.Perm (x :: l) ∧
    ∀ (k : List ℕ → List (ℕ × List ℕ)) (pre : List ℕ), insK x l k pre = k (pre.reverse ++ r) := by
  intro l
  induction l with
  | nil => exact ⟨[x], List.Perm.refl _, fun k pre => revK_eq k pre [x]⟩
  | cons y ys ih =>
    obtain ⟨r, hr, hk⟩ := ih
    cases hb : Nat.ble x y
    · refine ⟨y :: r, (hr.cons y).trans (List.Perm.swap x y ys), fun k pre => ?_⟩
      change (Bool.rec (insK x ys k (y :: pre)) (revK pre (x :: y :: ys) k) (Nat.ble x y) : List (ℕ × List ℕ)) = _
      rw [hb]
      change insK x ys k (y :: pre) = _
      rw [hk, List.reverse_cons, List.append_assoc]
      rfl
    · refine ⟨x :: y :: ys, List.Perm.refl _, fun k pre => ?_⟩
      change (Bool.rec (insK x ys k (y :: pre)) (revK pre (x :: y :: ys) k) (Nat.ble x y) : List (ℕ × List ℕ)) = _
      rw [hb]
      exact revK_eq k pre _

set_option maxRecDepth 100000 in
theorem mkR_eq (thr : ℕ) (sk rest : List ℕ) : ∃ r : List ℕ, r.Perm (sk ++ rest) ∧
    ∀ k : List ℕ → List (ℕ × List ℕ), mkR thr sk rest k = k r := by
  have p0 : (sk.reverse ++ rest).Perm (sk ++ rest) := (List.reverse_perm sk).append_right rest
  cases thr with
  | zero => exact ⟨sk.reverse ++ rest, p0, fun k => revK_eq k sk rest⟩
  | succ t =>
    cases hL : sk.reverse ++ rest with
    | nil =>
      rw [hL] at p0
      refine ⟨[], p0, fun k => ?_⟩
      change revK sk rest (fun L => List.rec (k []) (fun h t _ => insK h t k []) L) = k []
      rw [revK_eq, hL]
    | cons h tl =>
      rw [hL] at p0
      obtain ⟨r, hr, hk⟩ := insK_eq h tl
      refine ⟨r, hr.trans p0, fun k => ?_⟩
      change revK sk rest (fun L => List.rec (k []) (fun h t _ => insK h t k []) L) = k r
      rw [revK_eq, hL]
      exact hk k []

set_option maxRecDepth 100000 in
theorem sortK_eq : ∀ l : List ℕ, ∃ s : List ℕ, s.Perm l ∧
    ∀ k : List ℕ → List (ℕ × List ℕ), sortK l k = k s := by
  intro l
  induction l with
  | nil => exact ⟨[], List.Perm.refl _, fun k => rfl⟩
  | cons x xs ih =>
    obtain ⟨s, hs, hk⟩ := ih
    obtain ⟨r, hr, hi⟩ := insK_eq x s
    refine ⟨r, hr.trans (hs.cons x), fun k => ?_⟩
    change sortK xs (fun s => forceN x (fun x' => insK x' s k [])) = k r
    rw [hk, forceN_eq]
    exact hi k []

set_option maxRecDepth 100000 in
theorem canonMap_hit : ∀ (l : List (ℕ × List ℕ)) (e' z : ℕ) (kept : List ℕ), (e', z :: kept) ∈ l →
    ∃ kept' : List ℕ, kept'.Perm kept ∧ (e', z :: kept') ∈ canonMap l := by
  intro l
  induction l with
  | nil => intro e' z kept h; simp at h
  | cons c l ih =>
    intro e' z kept h
    have unf : canonMap (c :: l) = (Nat.rec
        (List.rec (canonMap l) (fun z t _ => sortK t (fun s => forceN z (fun z' => (Nat.zero, z' :: s) :: canonMap l))) c.2)
        (fun _ _ => c :: canonMap l) c.1 : List (ℕ × List ℕ)) := rfl
    have mono : ∀ c', c' ∈ canonMap l → c' ∈ canonMap (c :: l) := by
      intro c' hc'
      rw [unf]
      obtain ⟨e0, ws0⟩ := c
      cases e0 with
      | zero =>
        cases ws0 with
        | nil => exact hc'
        | cons z0 t0 =>
          obtain ⟨s, _, hk⟩ := sortK_eq t0
          change c' ∈ sortK t0 (fun s => forceN z0 (fun z' => (Nat.zero, z' :: s) :: canonMap l))
          rw [hk, forceN_eq]
          exact List.mem_cons_of_mem _ hc'
      | succ e1 => exact List.mem_cons_of_mem _ hc'
    rcases List.mem_cons.mp h with hc | h
    · subst hc
      cases e' with
      | zero =>
        obtain ⟨s, hs, hk⟩ := sortK_eq kept
        refine ⟨s, hs, ?_⟩
        rw [unf]
        change (0, z :: s) ∈ sortK kept (fun s => forceN z (fun z' => (Nat.zero, z' :: s) :: canonMap l))
        rw [hk, forceN_eq]
        exact List.mem_cons_self
      | succ e1 =>
        refine ⟨kept, List.Perm.refl _, ?_⟩
        rw [unf]
        exact List.mem_cons_self
    · obtain ⟨kept', hp, hm⟩ := ih e' z kept h
      exact ⟨kept', hp, mono _ hm⟩

set_option maxRecDepth 100000 in
theorem memN_false (z : ℕ) (l : List ℕ) (h : z ∉ l) : memN z l = false := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change (Bool.rec (memN z l) true (Nat.beq z w) : Bool) = false
    cases hb : Nat.beq z w
    · exact ih (fun hm => h (List.mem_cons_of_mem _ hm))
    · exact absurd (Nat.eq_of_beq_eq_true hb) (fun e => h (e ▸ List.mem_cons_self))

set_option maxRecDepth 100000 in
theorem keep2_mono {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ keep2 e1 a b r z tail := by
  cases e1 with
  | zero => exact h
  | succ e2 => exact List.mem_cons_of_mem _ h

set_option maxRecDepth 100000 in
theorem keepB_mono {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ keepB e1 a b r base z tail := by
  unfold keepB
  rw [brec_eq]
  split
  · exact List.mem_cons_of_mem _ (keep2_mono e1 a b r z h)
  · exact keep2_mono e1 a b r z h

set_option maxRecDepth 100000 in
theorem keepA_mono {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ keepA e1 a b r base z tail := by
  unfold keepA
  rw [brec_eq]
  split
  · exact List.mem_cons_of_mem _ (keepB_mono e1 a b r base z h)
  · exact keepB_mono e1 a b r base z h

set_option maxRecDepth 100000 in
theorem keeps_mono {c : ℕ × List ℕ} (e a b : ℕ) (r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ keeps e a b r base z tail := by
  cases e with
  | zero => exact h
  | succ e1 => exact keepA_mono e1 a b r base z h

set_option maxRecDepth 100000 in
theorem cand0_mono {c : ℕ × List ℕ} (e a b : ℕ) (r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ cand0 e a b r base z tail := by
  unfold cand0
  rw [brec_eq]
  split
  · exact List.mem_cons_of_mem _ (keeps_mono e a b r base z h)
  · exact keeps_mono e a b r base z h

set_option maxRecDepth 100000 in
theorem cand_mono {c : ℕ × List ℕ} (e thr a b : ℕ) (ws r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ cand e thr a b ws r base z tail := by
  unfold cand
  rw [brec_eq, brec_eq]
  split
  · split
    · exact h
    · exact cand0_mono e a b r base z h
  · exact h

set_option maxRecDepth 100000 in
theorem cand_eq (e thr a b : ℕ) (ws r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hthr : thr ≤ z) (hfresh : z ∉ ws) :
    cand e thr a b ws r base z tail = cand0 e a b r base z tail := by
  unfold cand
  rw [Nat.ble_eq_true_of_le hthr, memN_false z ws hfresh]

set_option maxRecDepth 100000 in
theorem cand0_none (e a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hp : Nat.beq (dz base z) 0 = true) : (e, z :: r) ∈ cand0 e a b r base z tail := by
  unfold cand0
  rw [hp]
  exact List.mem_cons_self

set_option maxRecDepth 100000 in
theorem cand0_of_keeps {c : ℕ × List ℕ} (e a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (h : c ∈ keeps e a b r base z tail) : c ∈ cand0 e a b r base z tail := by
  unfold cand0
  rw [brec_eq]
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

set_option maxRecDepth 100000 in
theorem keepA_of_keepB {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (h : c ∈ keepB e1 a b r base z tail) : c ∈ keepA e1 a b r base z tail := by
  unfold keepA
  rw [brec_eq]
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

set_option maxRecDepth 100000 in
theorem keepB_of_keep2 {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (h : c ∈ keep2 e1 a b r z tail) : c ∈ keepB e1 a b r base z tail := by
  unfold keepB
  rw [brec_eq]
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

set_option maxRecDepth 100000 in
theorem cand0_a (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hp : Nat.beq (dz (Nat.lor base (sp a)) z) 0 = true) :
    (e1, z :: a :: r) ∈ cand0 (e1 + 1) a b r base z tail := by
  apply cand0_of_keeps
  change (e1, z :: a :: r) ∈ keepA e1 a b r base z tail
  unfold keepA
  rw [hp]
  exact List.mem_cons_self

set_option maxRecDepth 100000 in
theorem cand0_b (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hp : Nat.beq (dz (Nat.lor base (sp b)) z) 0 = true) :
    (e1, z :: b :: r) ∈ cand0 (e1 + 1) a b r base z tail := by
  apply cand0_of_keeps
  change (e1, z :: b :: r) ∈ keepA e1 a b r base z tail
  apply keepA_of_keepB
  unfold keepB
  rw [hp]
  exact List.mem_cons_self

set_option maxRecDepth 100000 in
theorem cand0_ab (e2 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) :
    (e2, z :: a :: b :: r) ∈ cand0 (e2 + 2) a b r base z tail := by
  apply cand0_of_keeps
  change (e2, z :: a :: b :: r) ∈ keepA (e2 + 1) a b r base z tail
  apply keepA_of_keepB
  apply keepB_of_keep2
  exact List.mem_cons_self

set_option maxRecDepth 100000 in
theorem pairKS_hit {c : ℕ × List ℕ} (e thr a b : ℕ) (ws r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hz : z ∈ opsN a b) (h : ∀ tail', c ∈ cand e thr a b ws r base z tail') :
    c ∈ pairKS e thr a b ws r base tail := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold pairKS
  rcases hz with rfl | rfl | rfl | rfl
  · exact h _
  · exact cand_mono _ _ _ _ _ _ _ _ (h _)
  · exact cand_mono _ _ _ _ _ _ _ _ (cand_mono _ _ _ _ _ _ _ _ (h _))
  · exact cand_mono _ _ _ _ _ _ _ _ (cand_mono _ _ _ _ _ _ _ _ (cand_mono _ _ _ _ _ _ _ _ (h _)))

set_option maxRecDepth 100000 in
theorem pairKS_mono {c : ℕ × List ℕ} (e thr a b : ℕ) (ws r : List ℕ) (base : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ pairKS e thr a b ws r base tail :=
  cand_mono _ _ _ _ _ _ _ _ (cand_mono _ _ _ _ _ _ _ _ (cand_mono _ _ _ _ _ _ _ _ (cand_mono _ _ _ _ _ _ _ _ h)))

set_option maxRecDepth 100000 in
theorem xor_zero_eq (z w : ℕ) (h : Nat.xor z w = 0) : z = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e := congrArg (fun y => Nat.testBit y i) h
  change (z ^^^ w).testBit i = (0 : ℕ).testBit i at e
  rw [Nat.testBit_xor, Nat.zero_testBit] at e
  revert e
  cases z.testBit i <;> cases w.testBit i <;> decide

set_option maxRecDepth 100000 in
theorem prodN_ne (z : ℕ) (l : List ℕ) (h : z ∉ l) : prodN z l ≠ 0 := by
  induction l with
  | nil => exact Nat.one_ne_zero
  | cons w l ih =>
    change Nat.mul (prodN z l) (Nat.xor z w) ≠ 0
    exact Nat.mul_ne_zero (ih (fun hm => h (List.mem_cons_of_mem _ hm)))
      (fun e0 => h (xor_zero_eq z w e0 ▸ List.mem_cons_self))

set_option maxRecDepth 100000 in
theorem candZ_mono {c : ℕ × List ℕ} (thr : ℕ) (ws r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ candZ thr ws r base z tail := by
  unfold candZ
  cases Nat.beq (Nat.add (dz base z) (Nat.sub thr z)) 0
  · exact h
  · cases Nat.beq (prodN z ws) 0
    · rw [forceN_eq]
      exact List.mem_cons_of_mem _ h
    · exact h

set_option maxRecDepth 100000 in
theorem candZ_hit (thr : ℕ) (ws r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) (hthr : thr ≤ z)
    (hfresh : z ∉ ws) (hp : Nat.beq (dz base z) 0 = true) : (0, z :: r) ∈ candZ thr ws r base z tail := by
  have e0 : Nat.add (dz base z) (Nat.sub thr z) = 0 := by
    rw [Nat.eq_of_beq_eq_true hp]
    change 0 + (thr - z) = 0
    rw [Nat.sub_eq_zero_of_le hthr]
  have e1 : Nat.beq (prodN z ws) 0 = false := by
    cases hb : Nat.beq (prodN z ws) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) (prodN_ne z ws hfresh)
  unfold candZ
  rw [e0, e1, forceN_eq]
  exact List.mem_cons_self

set_option maxRecDepth 100000 in
theorem pairZ_mono {c : ℕ × List ℕ} (thr a b : ℕ) (ws r : List ℕ) (base : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ pairZ thr a b ws r base tail :=
  candZ_mono _ _ _ _ _ (candZ_mono _ _ _ _ _ (candZ_mono _ _ _ _ _ (candZ_mono _ _ _ _ _ h)))

set_option maxRecDepth 100000 in
theorem pairZ_hit (thr a b z : ℕ) (ws r : List ℕ) (base : ℕ) (tail : List (ℕ × List ℕ)) (hz : z ∈ opsN a b)
    (hthr : thr ≤ z) (hfresh : z ∉ ws) (hp : Nat.beq (dz base z) 0 = true) :
    (0, z :: r) ∈ pairZ thr a b ws r base tail := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold pairZ
  rcases hz with rfl | rfl | rfl | rfl
  · exact candZ_hit _ _ _ _ _ _ hthr hfresh hp
  · exact candZ_mono _ _ _ _ _ (candZ_hit _ _ _ _ _ _ hthr hfresh hp)
  · exact candZ_mono _ _ _ _ _ (candZ_mono _ _ _ _ _ (candZ_hit _ _ _ _ _ _ hthr hfresh hp))
  · exact candZ_mono _ _ _ _ _ (candZ_mono _ _ _ _ _ (candZ_mono _ _ _ _ _ (candZ_hit _ _ _ _ _ _ hthr hfresh hp)))

set_option maxRecDepth 100000 in
theorem pairK_mono {c : ℕ × List ℕ} (e thr a b : ℕ) (ws r : List ℕ) (base : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ pairK e thr a b ws r base tail := by
  cases e with
  | zero => exact pairZ_mono thr a b ws r base h
  | succ e1 => exact pairKS_mono (e1 + 1) thr a b ws r base h

set_option maxRecDepth 100000 in
theorem opsN_swap {a b z : ℕ} (h : z ∈ opsN a b) : z ∈ opsN b a := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  have c1 : Nat.land b a = Nat.land a b := Nat.land_comm b a
  have c2 : Nat.lor b a = Nat.lor a b := Nat.lor_comm b a
  rw [c1, c2]
  tauto

set_option maxRecDepth 100000 in
theorem sp_xor (a b : ℕ) : sp (Nat.xor a b) = Nat.xor (sp a) (sp b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (sp (a ^^^ b)).testBit i = (sp a ^^^ sp b).testBit i
  rw [sp_bit, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, sp_bit, sp_bit]
  cases a.testBit (nP + i) <;> cases a.testBit i <;> cases b.testBit (nP + i) <;> cases b.testBit i <;> rfl

set_option maxRecDepth 100000 in
theorem lor_eq (a b : ℕ) : Nat.lor a b = Nat.xor (Nat.xor a b) (Nat.land a b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (a ||| b).testBit i = ((a ^^^ b) ^^^ (a &&& b)).testBit i
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

set_option maxRecDepth 100000 in
theorem flt0_ok (a b base z : ℕ) (hz : z ∈ opsN a b) (hp : Nat.beq (dz base z) 0 = true) :
    flt0 a b base = true := by
  have hd : dz base z = 0 := Nat.eq_of_beq_eq_true hp
  have e1 : dz base (Nat.land a b) =
      Nat.sub allM (Nat.lor (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b)) base) := rfl
  have e2 : dz base (Nat.lor a b) =
      Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (Nat.xor (Nat.shiftRight a nP) a) (Nat.xor (Nat.shiftRight b nP) b))
        (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b))) base) := by
    change Nat.sub allM (Nat.lor (sp (Nat.lor a b)) base) = Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (sp a) (sp b)) (sp (Nat.land a b))) base)
    rw [show Nat.lor a b = Nat.xor (Nat.xor a b) (Nat.land a b) from lor_eq a b, sp_xor, sp_xor]
  have e3 : dz base (Nat.xor a (Nat.land a b)) =
      Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (Nat.shiftRight a nP) a)
        (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b))) base) := by
    change Nat.sub allM (Nat.lor (sp (Nat.xor a (Nat.land a b))) base) = Nat.sub allM (Nat.lor (Nat.xor (sp a) (sp (Nat.land a b))) base)
    rw [sp_xor]
  have e4 : dz base (Nat.xor b (Nat.land a b)) =
      Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (Nat.shiftRight b nP) b)
        (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b))) base) := by
    change Nat.sub allM (Nat.lor (sp (Nat.xor b (Nat.land a b))) base) = Nat.sub allM (Nat.lor (Nat.xor (sp b) (sp (Nat.land a b))) base)
    rw [sp_xor]
  unfold flt0
  rw [← e1, ← e2, ← e3, ← e4]
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  have prod : Nat.mul (Nat.mul (dz base (Nat.land a b)) (dz base (Nat.lor a b)))
      (Nat.mul (dz base (Nat.xor a (Nat.land a b))) (dz base (Nat.xor b (Nat.land a b)))) = 0 := by
    change dz base (Nat.land a b) * dz base (Nat.lor a b) *
      (dz base (Nat.xor a (Nat.land a b)) * dz base (Nat.xor b (Nat.land a b))) = 0
    rcases hz with rfl | rfl | rfl | rfl
    · rw [hd, Nat.zero_mul, Nat.zero_mul]
    · rw [hd, Nat.mul_zero, Nat.zero_mul]
    · rw [hd, Nat.zero_mul, Nat.mul_zero]
    · rw [hd, Nat.mul_zero, Nat.mul_zero]
  rw [prod]
  rfl

def fltOK (flt : ℕ → ℕ → ℕ → Bool) (e : ℕ) : Prop :=
  ∀ a b base z, z ∈ opsN a b → (Nat.beq (dz base z) 0 = true ∨ 0 < e) → flt a b base = true

set_option maxRecDepth 100000 in
theorem innerK_mono {c : ℕ × List ℕ} (flt : ℕ → ℕ → ℕ → Bool) (e thr : ℕ) (ws : List ℕ) (a : ℕ) :
    ∀ (post : List ℕ) (acc : ℕ) (sk : List ℕ) (tail : List (ℕ × List ℕ)), c ∈ tail →
      c ∈ innerK flt e thr ws a post acc sk tail := by
  intro post
  induction post with
  | nil => intro acc sk tail h; exact h
  | cons b rest ih =>
    intro acc sk tail h
    change c ∈ (Bool.rec (innerK flt e thr ws a rest (Nat.lor acc (Nat.xor (Nat.shiftRight b nP) b)) (b :: sk) tail)
      (mkR thr sk rest (fun r => pairK e thr a b ws r (Nat.lor acc (cutN rest))
        (innerK flt e thr ws a rest (Nat.lor acc (Nat.xor (Nat.shiftRight b nP) b)) (b :: sk) tail)))
      (flt a b (Nat.lor acc (cutN rest))) : List (ℕ × List ℕ))
    rw [brec_eq]
    split
    · obtain ⟨r, _, hk⟩ := mkR_eq thr sk rest
      rw [hk]
      exact pairK_mono _ _ _ _ _ _ _ (ih _ _ _ h)
    · exact ih _ _ _ h

set_option maxRecDepth 100000 in
theorem inner_hit (flt : ℕ → ℕ → ℕ → Bool) (e thr : ℕ) (ws : List ℕ) (a b : ℕ) (Q : ℕ × List ℕ → Prop) :
    ∀ (post : List ℕ) (acc : ℕ) (sk : List ℕ) (tail : List (ℕ × List ℕ)), b ∈ post → accOK acc sk →
      (∀ sk' rest' acc', (b :: (sk' ++ rest')).Perm (sk ++ post) → accOK acc' sk' →
        flt a b (Nat.lor acc' (cutN rest')) = true ∧
        ∀ r : List ℕ, r.Perm (sk' ++ rest') →
          ∃ c, Q c ∧ ∀ tail', c ∈ pairK e thr a b ws r (Nat.lor acc' (cutN rest')) tail') →
      ∃ c, Q c ∧ c ∈ innerK flt e thr ws a post acc sk tail := by
  intro post
  induction post with
  | nil => intro acc sk tail hb; simp at hb
  | cons b0 rest ih =>
    intro acc sk tail hb hacc cb
    have unf : innerK flt e thr ws a (b0 :: rest) acc sk tail =
        (Bool.rec (innerK flt e thr ws a rest (Nat.lor acc (Nat.xor (Nat.shiftRight b0 nP) b0)) (b0 :: sk) tail)
          (mkR thr sk rest (fun r => pairK e thr a b0 ws r (Nat.lor acc (cutN rest))
            (innerK flt e thr ws a rest (Nat.lor acc (Nat.xor (Nat.shiftRight b0 nP) b0)) (b0 :: sk) tail)))
          (flt a b0 (Nat.lor acc (cutN rest))) : List (ℕ × List ℕ)) := rfl
    by_cases hbb : b = b0
    · subst hbb
      obtain ⟨hf, hall⟩ := cb sk rest acc List.perm_middle.symm hacc
      obtain ⟨r, hr, hk⟩ := mkR_eq thr sk rest
      obtain ⟨c, hq, hc⟩ := hall r hr
      refine ⟨c, hq, ?_⟩
      rw [unf, hf, hk]
      exact hc _
    · have hb' : b ∈ rest := (List.mem_cons.mp hb).resolve_left hbb
      obtain ⟨c, hq, hc⟩ := ih (Nat.lor acc (Nat.xor (Nat.shiftRight b0 nP) b0)) (b0 :: sk) tail hb'
        (accOK_cons hacc b0) (fun sk' rest' acc' hp ha => cb sk' rest' acc'
          (hp.trans (by simpa using (List.perm_middle (a := b0) (l₁ := sk) (l₂ := rest)).symm)) ha)
      refine ⟨c, hq, ?_⟩
      rw [unf, brec_eq]
      split
      · obtain ⟨r, _, hk⟩ := mkR_eq thr sk rest
        rw [hk]
        exact pairK_mono _ _ _ _ _ _ _ hc
      · exact hc

set_option maxRecDepth 100000 in
theorem outer_hit (flt : ℕ → ℕ → ℕ → Bool) (e thr : ℕ) (ws : List ℕ) (a b : ℕ) (Q : ℕ × List ℕ → Prop) :
    ∀ (post : List ℕ) (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)), a ∈ post → b ∈ post → a ≠ b →
      accOK acc pre →
      (∀ x y sk' rest' acc', ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → (x :: y :: (sk' ++ rest')).Perm (pre ++ post) →
        accOK acc' sk' →
        flt x y (Nat.lor acc' (cutN rest')) = true ∧
        ∀ r : List ℕ, r.Perm (sk' ++ rest') →
          ∃ c, Q c ∧ ∀ tail', c ∈ pairK e thr x y ws r (Nat.lor acc' (cutN rest')) tail') →
      ∃ c, Q c ∧ c ∈ outerK flt e thr ws post acc pre tail := by
  intro post
  induction post with
  | nil => intro acc pre tail ha; simp at ha
  | cons x0 post ih =>
    intro acc pre tail ha hb hab hacc cb
    have unf : outerK flt e thr ws (x0 :: post) acc pre tail =
        innerK flt e thr ws x0 post acc pre
          (outerK flt e thr ws post (Nat.lor acc (Nat.xor (Nat.shiftRight x0 nP) x0)) (x0 :: pre) tail) := rfl
    rw [unf]
    have pm : ∀ (y : ℕ) (l : List ℕ), (y :: l).Perm (pre ++ post) → (x0 :: y :: l).Perm (pre ++ x0 :: post) :=
      fun y l hp => (hp.cons x0).trans List.perm_middle.symm
    by_cases hax : a = x0
    · subst hax
      have hb' : b ∈ post := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      exact inner_hit flt e thr ws a b Q post acc pre _ hb' hacc
        (fun sk' rest' acc' hp hk => cb a b sk' rest' acc' (Or.inl ⟨rfl, rfl⟩) (pm b _ hp) hk)
    · by_cases hbx : b = x0
      · subst hbx
        have ha' : a ∈ post := (List.mem_cons.mp ha).resolve_left hax
        exact inner_hit flt e thr ws b a Q post acc pre _ ha' hacc
          (fun sk' rest' acc' hp hk => cb b a sk' rest' acc' (Or.inr ⟨rfl, rfl⟩) (pm a _ hp) hk)
      · have ha' : a ∈ post := (List.mem_cons.mp ha).resolve_left hax
        have hb' : b ∈ post := (List.mem_cons.mp hb).resolve_left hbx
        obtain ⟨c, hq, hc⟩ := ih (Nat.lor acc (Nat.xor (Nat.shiftRight x0 nP) x0)) (x0 :: pre) tail ha' hb' hab
          (accOK_cons hacc x0) (fun x y sk' rest' acc' hxy hp hk => cb x y sk' rest' acc' hxy
            (hp.trans (by simpa using (List.perm_middle (a := x0) (l₁ := pre) (l₂ := post)).symm)) hk)
        exact ⟨c, hq, innerK_mono flt e thr ws x0 post acc pre _ hc⟩

def goodKid (e z x y : ℕ) (ws : List ℕ) (kx ky : Bool) (c : ℕ × List ℕ) : Prop :=
  ∃ kept : List ℕ, c = (e - kx.toNat - ky.toNat, z :: kept) ∧ kept.Nodup ∧
    (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) ∧
    kept.length + 2 = ws.length + kx.toNat + ky.toNat

set_option maxRecDepth 100000 in
theorem pair_hit (e thr x y z : ℕ) (ws sk rest : List ℕ) (acc : ℕ) (kx ky : Bool)
    (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hfresh : z ∉ ws) (hnd : ws.Nodup)
    (hperm : (x :: y :: (sk ++ rest)).Perm ws) (hacc : accOK acc sk)
    (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true)
    (r : List ℕ) (hr : r.Perm (sk ++ rest)) :
    (Nat.beq (dz (Nat.lor acc (cutN rest)) z) 0 = true ∨ 0 < e) ∧
    ∃ c, goodKid e z x y ws kx ky c ∧
      ∀ tail', c ∈ pairK e thr x y ws r (Nat.lor acc (cutN rest)) tail' := by
  have hperm' : (x :: y :: r).Perm ws := ((hr.cons y).cons x).trans hperm
  have nd := hperm'.nodup_iff.mpr hnd
  have mem : ∀ v, v ∈ ws ↔ v = x ∨ v = y ∨ v ∈ r := by
    intro v; rw [← hperm'.mem_iff]; simp
  have hxy : x ≠ y := by
    intro h; subst h; simp at nd
  have hxr : x ∉ r := by
    intro h; simp only [List.nodup_cons, List.mem_cons, not_or] at nd; exact nd.1.2 h
  have hyr : y ∉ r := by
    intro h; simp only [List.nodup_cons, List.mem_cons, not_or] at nd; exact nd.2.1 h
  have ndr : r.Nodup := by
    simp only [List.nodup_cons] at nd; exact nd.2.2
  have len : ws.length = r.length + 2 := by
    rw [← hperm'.length_eq]; simp
  have rmem : ∀ v, v ∈ r ↔ v ∈ ws ∧ v ≠ x ∧ v ≠ y := by
    intro v
    rw [mem]
    constructor
    · intro h; exact ⟨Or.inr (Or.inr h), fun e => hxr (e ▸ h), fun e => hyr (e ▸ h)⟩
    · rintro ⟨h | h | h, h1, h2⟩
      · exact absurd h h1
      · exact absurd h h2
      · exact h
  have basebit : ∀ (extra : ℕ) (kept : List ℕ),
      (∀ v ∈ kept, v ∈ r ∨ ∀ i, (sp v).testBit i = true → extra.testBit i = true) →
      (∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) →
      Nat.beq (dz (Nat.lor (Nat.lor acc (cutN rest)) extra) z) 0 = true := by
    intro extra kept hk hc
    apply pass_of
    · intro i hi
      obtain ⟨w, hw, hb⟩ := hc i hi
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl hb
      · right
        change ((acc ||| cutN rest) ||| extra).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true]
        rcases hk w hw with h | h
        · rcases List.mem_append.mp (hr.mem_iff.mp h) with h | h
          · exact Or.inl (Or.inl (hacc.2 w h i hb))
          · exact Or.inl (Or.inr ((cutN_bit rest i).mpr ⟨w, h, hb⟩))
        · exact Or.inr (h i hb)
    · intro i h1 h2
      change ((acc ||| cutN rest) ||| extra).testBit i = true
      rw [Nat.testBit_or, Nat.testBit_or, hacc.1 i h1 h2]
      rfl
  have base0 : ∀ kept : List ℕ, (∀ v ∈ kept, v ∈ r) →
      (∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) →
      Nat.beq (dz (Nat.lor acc (cutN rest)) z) 0 = true := by
    intro kept hk hc
    have h := basebit 0 kept (fun v hv => Or.inl (hk v hv)) hc
    have e0 : Nat.lor (Nat.lor acc (cutN rest)) 0 = Nat.lor acc (cutN rest) := Nat.or_zero _
    rw [e0] at h
    exact h
  cases kx <;> cases ky
  · have kmem : ∀ v, v ∈ r ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ false = true) ∨ (v = y ∧ false = true) := by
      intro v; rw [rmem]; simp
    have hp := base0 r (fun v hv => hv) (cut _ kmem)
    refine ⟨Or.inl hp, (e, z :: r), ⟨r, rfl, ndr, kmem, by simp [len]⟩, fun tail' => ?_⟩
    cases e with
    | zero => exact pairZ_hit thr x y z ws r _ tail' hz hthr hfresh hp
    | succ e1 =>
      change _ ∈ pairKS _ thr x y ws r (Nat.lor acc (cutN rest)) tail'
      apply pairKS_hit _ _ _ _ _ _ _ _ _ hz
      intro t
      rw [cand_eq _ _ _ _ _ _ _ _ _ hthr hfresh]
      exact cand0_none _ _ _ _ _ _ _ hp
  · obtain ⟨e1, rfl⟩ : ∃ e1, e = e1 + 1 := ⟨e - 1, by simp at slack; omega⟩
    have kmem : ∀ v, v ∈ y :: r ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ false = true) ∨ (v = y ∧ true = true) := by
      intro v; rw [List.mem_cons, rmem]; simp; tauto
    have hp := basebit (sp y) (y :: r)
      (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inr (fun i h => h)
        · exact Or.inl hv) (cut _ kmem)
    refine ⟨Or.inr (by omega), (e1, z :: y :: r),
      ⟨y :: r, by simp, List.nodup_cons.mpr ⟨hyr, ndr⟩, kmem, by simp [len]⟩, fun tail' => ?_⟩
    change _ ∈ pairKS _ thr x y ws r (Nat.lor acc (cutN rest)) tail'
    apply pairKS_hit _ _ _ _ _ _ _ _ _ hz
    intro t
    rw [cand_eq _ _ _ _ _ _ _ _ _ hthr hfresh]
    exact cand0_b _ _ _ _ _ _ _ hp
  · obtain ⟨e1, rfl⟩ : ∃ e1, e = e1 + 1 := ⟨e - 1, by simp at slack; omega⟩
    have kmem : ∀ v, v ∈ x :: r ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ true = true) ∨ (v = y ∧ false = true) := by
      intro v; rw [List.mem_cons, rmem]; simp; tauto
    have hp := basebit (sp x) (x :: r)
      (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inr (fun i h => h)
        · exact Or.inl hv) (cut _ kmem)
    refine ⟨Or.inr (by omega), (e1, z :: x :: r),
      ⟨x :: r, by simp, List.nodup_cons.mpr ⟨hxr, ndr⟩, kmem, by simp [len]⟩, fun tail' => ?_⟩
    change _ ∈ pairKS _ thr x y ws r (Nat.lor acc (cutN rest)) tail'
    apply pairKS_hit _ _ _ _ _ _ _ _ _ hz
    intro t
    rw [cand_eq _ _ _ _ _ _ _ _ _ hthr hfresh]
    exact cand0_a _ _ _ _ _ _ _ hp
  · obtain ⟨e2, rfl⟩ : ∃ e2, e = e2 + 2 := ⟨e - 2, by simp at slack; omega⟩
    have kmem : ∀ v, v ∈ x :: y :: r ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ true = true) ∨ (v = y ∧ true = true) := by
      intro v; rw [List.mem_cons, List.mem_cons, rmem]; simp; tauto
    refine ⟨Or.inr (by omega), (e2, z :: x :: y :: r),
      ⟨x :: y :: r, by simp, nd, kmem, by simp [len]⟩, fun tail' => ?_⟩
    change _ ∈ pairKS _ thr x y ws r (Nat.lor acc (cutN rest)) tail'
    apply pairKS_hit _ _ _ _ _ _ _ _ _ hz
    intro t
    rw [cand_eq _ _ _ _ _ _ _ _ _ hthr hfresh]
    exact cand0_ab _ _ _ _ _ _ _

def run (t : ℕ) : Finset ℕ → List (ℕ × ℕ × ℕ) → Prop
  | av, [] => t ∈ av
  | av, g :: L => g.1 ∈ av ∧ g.2.1 ∈ av ∧ g.1 ≠ g.2.1 ∧ g.2.2 ∈ opsN g.1 g.2.1 ∧ run t (insert g.2.2 av) L

def used (t : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → Prop
  | [], v => v = t
  | g :: L, v => v = g.1 ∨ v = g.2.1 ∨ used t L v

def normal : Finset ℕ → List (ℕ × ℕ × ℕ) → Prop
  | _, [] => True
  | av, g :: L => (∀ g2 ∈ L.head?, ¬(g2.1 ∈ av ∧ g2.2.1 ∈ av ∧ g2.2.2 < g.2.2)) ∧ normal (insert g.2.2 av) L

def tight (t : ℕ) (av : Finset ℕ) (L : List (ℕ × ℕ × ℕ)) : Prop :=
  run t av L ∧ ∀ L', run t av L' → L.length ≤ L'.length

set_option maxRecDepth 100000 in
theorem run_drop (t z : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ), run t (insert z av) L → ¬ used t L z →
    run t av L := by
  intro L
  induction L with
  | nil =>
    intro av h hu
    exact (Finset.mem_insert.mp h).resolve_left (fun e => hu e.symm)
  | cons g L ih =>
    intro av h hu
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have u1 : z ≠ g.1 := fun e => hu (Or.inl e)
    have u2 : z ≠ g.2.1 := fun e => hu (Or.inr (Or.inl e))
    refine ⟨(Finset.mem_insert.mp h1).resolve_left (Ne.symm u1), (Finset.mem_insert.mp h2).resolve_left (Ne.symm u2),
      h3, h4, ih _ ?_ (fun u => hu (Or.inr (Or.inr u)))⟩
    rw [Finset.insert_comm]
    exact h5

set_option maxRecDepth 100000 in
theorem tight_tail {t : ℕ} {av : Finset ℕ} {g : ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ)} (h : tight t av (g :: L)) :
    tight t (insert g.2.2 av) L := by
  refine ⟨h.1.2.2.2.2, fun L' h' => ?_⟩
  have := h.2 (g :: L') ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h'⟩
  simpa using this

set_option maxRecDepth 100000 in
theorem tight_fresh {t : ℕ} {av : Finset ℕ} {g : ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ)} (h : tight t av (g :: L)) :
    g.2.2 ∉ av := by
  intro hm
  have hr : run t av L := by
    have := h.1.2.2.2.2
    rwa [Finset.insert_eq_of_mem hm] at this
  have := h.2 L hr
  simp at this

set_option maxRecDepth 100000 in
theorem tight_used {t : ℕ} {av : Finset ℕ} {g : ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ)} (h : tight t av (g :: L)) :
    used t L g.2.2 := by
  by_contra hu
  have := h.2 L (run_drop t g.2.2 L av h.1.2.2.2.2 hu)
  simp at this

set_option maxRecDepth 100000 in
theorem exists_tight {t : ℕ} {av : Finset ℕ} {L : List (ℕ × ℕ × ℕ)} (h : run t av L) :
    ∃ L0, tight t av L0 ∧ L0.length ≤ L.length := by
  classical
  have ex : ∃ n, ∃ L' : List (ℕ × ℕ × ℕ), L'.length = n ∧ run t av L' := ⟨_, L, rfl, h⟩
  obtain ⟨L0, hl, hr⟩ := Nat.find_spec ex
  refine ⟨L0, ⟨hr, fun L' h' => ?_⟩, ?_⟩
  · rw [hl]; exact Nat.find_min' ex ⟨L', rfl, h'⟩
  · rw [hl]; exact Nat.find_min' ex ⟨L, rfl, h⟩

set_option maxRecDepth 100000 in
theorem ins_normal (t : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (g : ℕ × ℕ × ℕ), g.1 ∈ av → g.2.1 ∈ av →
    g.1 ≠ g.2.1 → g.2.2 ∈ opsN g.1 g.2.1 → run t (insert g.2.2 av) L → normal (insert g.2.2 av) L →
    ∃ L' : List (ℕ × ℕ × ℕ), L'.length = L.length + 1 ∧ run t av L' ∧ normal av L' ∧
      (L'.head? = some g ∨ L'.head? = L.head?) := by
  intro L
  induction L with
  | nil =>
    intro av g h1 h2 h3 h4 hr hn
    exact ⟨[g], rfl, ⟨h1, h2, h3, h4, hr⟩, ⟨by simp, trivial⟩, Or.inl rfl⟩
  | cons g2 Lt ih =>
    intro av g h1 h2 h3 h4 hr hn
    obtain ⟨r1, r2, r3, r4, r5⟩ := hr
    obtain ⟨n1, n2⟩ := hn
    by_cases c : g2.1 ∈ av ∧ g2.2.1 ∈ av ∧ g2.2.2 < g.2.2
    · have r5' : run t (insert g.2.2 (insert g2.2.2 av)) Lt := by rw [Finset.insert_comm]; exact r5
      have n2' : normal (insert g.2.2 (insert g2.2.2 av)) Lt := by rw [Finset.insert_comm]; exact n2
      obtain ⟨L'', hl, hr'', hn'', hh⟩ := ih (insert g2.2.2 av) g (Finset.mem_insert_of_mem h1)
        (Finset.mem_insert_of_mem h2) h3 h4 r5' n2'
      refine ⟨g2 :: L'', by simp [hl], ⟨c.1, c.2.1, r3, r4, hr''⟩, ⟨?_, hn''⟩, Or.inr rfl⟩
      intro g3 hg3
      rcases hh with hh | hh
      · rw [hh] at hg3
        simp only [Option.mem_def, Option.some.injEq] at hg3
        subst hg3
        exact fun hx => absurd hx.2.2 (Nat.lt_asymm c.2.2)
      · rw [hh] at hg3
        have := n1 g3 hg3
        exact fun hx => this ⟨Finset.mem_insert_of_mem hx.1, Finset.mem_insert_of_mem hx.2.1, hx.2.2⟩
    · refine ⟨g :: g2 :: Lt, rfl, ⟨h1, h2, h3, h4, r1, r2, r3, r4, r5⟩, ⟨?_, n1, n2⟩, Or.inl rfl⟩
      intro g3 hg3
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg3
      subst hg3
      exact c

set_option maxRecDepth 100000 in
theorem sort_normal (t : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ), run t av L →
    ∃ L' : List (ℕ × ℕ × ℕ), L'.length = L.length ∧ run t av L' ∧ normal av L' := by
  intro L
  induction L with
  | nil => intro av h; exact ⟨[], rfl, h, trivial⟩
  | cons g L ih =>
    intro av h
    obtain ⟨L1, l1, r1, n1⟩ := ih _ h.2.2.2.2
    obtain ⟨L', l', r', n', _⟩ := ins_normal t L1 av g h.1 h.2.1 h.2.2.1 h.2.2.2.1 r1 n1
    exact ⟨L', by simp [l', l1], r', n'⟩

set_option maxRecDepth 100000 in
theorem run_sep (t : ℕ) (D : ℕ → Prop) (hd : D t) (hops : ∀ a b z, z ∈ opsN a b → D z → D a ∨ D b) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ), run t av L → ∃ w ∈ av, used t L w ∧ D w := by
  intro L
  induction L with
  | nil => intro av h; exact ⟨t, h, rfl, hd⟩
  | cons g L ih =>
    intro av h
    obtain ⟨w, hw, hu, hD⟩ := ih _ h.2.2.2.2
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hops _ _ _ h.2.2.2.1 hD with d | d
      · exact ⟨g.1, h.1, Or.inl rfl, d⟩
      · exact ⟨g.2.1, h.2.1, Or.inr (Or.inl rfl), d⟩
    · exact ⟨w, hw, Or.inr (Or.inr hu), hD⟩

set_option maxRecDepth 100000 in
theorem ops_sep (i a b z : ℕ) (hz : z ∈ opsN a b) (h : (sp z).testBit i = true) :
    (sp a).testBit i = true ∨ (sp b).testBit i = true := by
  have e1 : ∀ x y : ℕ, Nat.land x y = x &&& y := fun _ _ => rfl
  have e2 : ∀ x y : ℕ, Nat.lor x y = x ||| y := fun _ _ => rfl
  have e3 : ∀ x y : ℕ, Nat.xor x y = x ^^^ y := fun _ _ => rfl
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> revert h <;>
    simp only [sp_bit, e1, e2, e3, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit (nP + i) <;> cases a.testBit i <;> cases b.testBit (nP + i) <;> cases b.testBit i <;> decide

set_option maxRecDepth 100000 in
theorem single_of {t : ℕ} {ws : List ℕ} (hn : ws.Nodup) (ht : t ∈ ws) (h : ∀ v ∈ ws, v = t) : ws = [t] := by
  have sub : ws.toFinset ⊆ {t} := by
    intro v hv
    exact Finset.mem_singleton.mpr (h v (List.mem_toFinset.mp hv))
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn, Finset.card_singleton] at c
  match ws, ht, h, c with
  | [w], _, h, _ => rw [h w (by simp)]
  | w :: w2 :: l, _, _, c => simp at c

set_option maxRecDepth 100000 in
theorem short_of {a b : ℕ} {ws : List ℕ} (ka kb : Bool) (hn : ws.Nodup)
    (h : ∀ v ∈ ws, (v = a ∧ ka = false) ∨ (v = b ∧ kb = false)) : ws.length + ka.toNat + kb.toNat ≤ 2 := by
  have sub : ws.toFinset ⊆ (if ka = false then {a} else ∅) ∪ (if kb = false then {b} else ∅) := by
    intro v hv
    rcases h v (List.mem_toFinset.mp hv) with ⟨rfl, k⟩ | ⟨rfl, k⟩ <;> simp [k]
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn] at c
  have u := Finset.card_union_le (if ka = false then ({a} : Finset ℕ) else ∅) (if kb = false then {b} else ∅)
  cases ka <;> cases kb <;> simp at c u ⊢ <;> omega

set_option maxRecDepth 100000 in
theorem frontier_card (t : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (ws : List ℕ), tight t av L → ws.Nodup →
    (∀ v ∈ ws, v ∈ av ∧ used t L v) → ws.length ≤ L.length + 1 := by
  intro L
  induction L with
  | nil =>
    intro av ws _ hn hm
    cases ws with
    | nil => simp
    | cons w l =>
      have e := single_of hn ((hm w (by simp)).2 ▸ List.mem_cons_self) (fun v hv => (hm v hv).2)
      rw [e]; simp
  | cons g L ih =>
    intro av ws ht hn hm
    classical
    have hz : g.2.2 ∉ ws := fun h => tight_fresh ht (hm _ h).1
    have c1 := ih (insert g.2.2 av) (g.2.2 :: ws.filter (fun v => decide (used t L v))) (tight_tail ht)
      (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, tight_used ht⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem (hm v this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of (a := g.1) (b := g.2.1) false false
      (hn.filter (fun v => !decide (used t L v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used t L v := by simpa using hv'.2
        rcases (hm v hv'.1).2 with e | e | e
        · exact Or.inl ⟨e, rfl⟩
        · exact Or.inr ⟨e, rfl⟩
        · exact absurd e nu)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used t L v))
    simp only [List.length_cons, Bool.toNat_false] at c1 c2 ⊢
    omega

set_option maxRecDepth 100000 in
theorem step_child (t : ℕ) (hD : ∀ i < nP, (sp t).testBit i = true) (av : Finset ℕ) (g : ℕ × ℕ × ℕ)
    (L' : List (ℕ × ℕ × ℕ)) (ws : List ℕ) (e k : ℕ) (ht : tight t av (g :: L')) (hl : L'.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used t (g :: L') v) (he : e + ws.length = k + 2) :
    ∃ ka kb : Bool, ka.toNat + kb.toNat ≤ e ∧ g.1 ∈ ws ∧ g.2.1 ∈ ws ∧ g.2.2 ∉ ws ∧
      ∀ kept : List ℕ,
        (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ g.1 ∧ v ≠ g.2.1) ∨ (v = g.1 ∧ ka = true) ∨ (v = g.2.1 ∧ kb = true)) →
        (∀ i < nP, ∃ w ∈ g.2.2 :: kept, (sp w).testBit i = true) ∧
        (kept.Nodup → (g.2.2 :: kept).Nodup) ∧
        (∀ v, v ∈ g.2.2 :: kept ↔ v ∈ insert g.2.2 av ∧ used t L' v) := by
  classical
  have ha : g.1 ∈ ws := (hm _).mpr ⟨ht.1.1, Or.inl rfl⟩
  have hb : g.2.1 ∈ ws := (hm _).mpr ⟨ht.1.2.1, Or.inr (Or.inl rfl)⟩
  have hz : g.2.2 ∉ ws := fun h => tight_fresh ht ((hm _).mp h).1
  refine ⟨decide (used t L' g.1), decide (used t L' g.2.1), ?_, ha, hb, hz, ?_⟩
  · have c1 := frontier_card t L' (insert g.2.2 av) (g.2.2 :: ws.filter (fun v => decide (used t L' v)))
      (tight_tail ht) (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, tight_used ht⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem ((hm v).mp this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of (a := g.1) (b := g.2.1) (decide (used t L' g.1)) (decide (used t L' g.2.1))
      (hn.filter (fun v => !decide (used t L' v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used t L' v := by simpa using hv'.2
        rcases ((hm v).mp hv'.1).2 with e | e | e
        · exact Or.inl ⟨e, by rw [← e]; simpa using nu⟩
        · exact Or.inr ⟨e, by rw [← e]; simpa using nu⟩
        · exact absurd e nu)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used t L' v))
    simp only [List.length_cons] at c1
    omega
  · intro kept hk
    have key : ∀ v, v ∈ kept ↔ v ∈ av ∧ used t L' v := by
      intro v
      rw [hk v]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · have := (hm v).mp h1
          rcases this.2 with e | e | e
          · exact absurd e h2
          · exact absurd e h3
          · exact ⟨this.1, e⟩
        · exact ⟨ht.1.1, of_decide_eq_true h⟩
        · exact ⟨ht.1.2.1, of_decide_eq_true h⟩
      · rintro ⟨h1, h2⟩
        by_cases e1 : v = g.1
        · exact Or.inr (Or.inl ⟨e1, by rw [← e1]; exact decide_eq_true h2⟩)
        · by_cases e2 : v = g.2.1
          · exact Or.inr (Or.inr ⟨e2, by rw [← e2]; exact decide_eq_true h2⟩)
          · exact Or.inl ⟨(hm v).mpr ⟨h1, Or.inr (Or.inr h2)⟩, e1, e2⟩
    have mem : ∀ v, v ∈ g.2.2 :: kept ↔ v ∈ insert g.2.2 av ∧ used t L' v := by
      intro v
      rw [List.mem_cons, key v, Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, tight_used ht⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun hkn => List.nodup_cons.mpr ⟨fun h => tight_fresh ht ((key _).mp h).1, hkn⟩, mem⟩
    obtain ⟨w, hw, hu, hb⟩ := run_sep t (fun w => (sp w).testBit i = true) (hD i hi)
      (fun a b z hz h => ops_sep i a b z hz h) L' _ ht.1.2.2.2.2
    exact ⟨w, (mem w).mpr ⟨hw, hu⟩, hb⟩

set_option maxRecDepth 100000 in
theorem goodKid_swap {e z x y : ℕ} {ws : List ℕ} {kx ky : Bool} {c : ℕ × List ℕ}
    (h : goodKid e z y x ws ky kx c) : goodKid e z x y ws kx ky c := by
  obtain ⟨kept, rfl, h1, h2, h3⟩ := h
  refine ⟨kept, by rw [Nat.sub_right_comm], h1, fun v => (h2 v).trans (by tauto), by omega⟩

set_option maxRecDepth 100000 in
theorem cut_swap {z x y : ℕ} {ws : List ℕ} {kx ky : Bool}
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ y ∧ v ≠ x) ∨ (v = y ∧ ky = true) ∨ (v = x ∧ kx = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true :=
  fun kept hk => cut kept (fun v => (hk v).trans (by tauto))

set_option maxRecDepth 100000 in
theorem flt0_OK : fltOK flt0 0 := fun a b base z hz hp => flt0_ok a b base z hz (hp.resolve_right (by simp))

set_option maxRecDepth 100000 in
theorem fltT_OK (e : ℕ) : fltOK fltT e := fun _ _ _ _ _ _ => rfl

set_option maxRecDepth 100000 in
theorem pair_cb {e : ℕ} (flt : ℕ → ℕ → ℕ → Bool) (hflt : fltOK flt e) (thr x y z : ℕ) (ws sk rest : List ℕ) (acc : ℕ)
    (kx ky : Bool) (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hfresh : z ∉ ws) (hnd : ws.Nodup)
    (hperm : (x :: y :: (sk ++ rest)).Perm ws) (hacc : accOK acc sk) (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    flt x y (Nat.lor acc (cutN rest)) = true ∧
    ∀ r : List ℕ, r.Perm (sk ++ rest) →
      ∃ c, goodKid e z x y ws kx ky c ∧
        ∀ tail', c ∈ pairK e thr x y ws r (Nat.lor acc (cutN rest)) tail' :=
  ⟨hflt x y _ z hz (pair_hit e thr x y z ws sk rest acc kx ky hz hthr hfresh hnd hperm hacc slack cut (sk ++ rest)
      (List.Perm.refl _)).1,
    fun r hr => (pair_hit e thr x y z ws sk rest acc kx ky hz hthr hfresh hnd hperm hacc slack cut r hr).2⟩

set_option maxRecDepth 100000 in
theorem bit_of_ne (p : ℕ) (hp : p ≠ 0) : ∃ i, p.testBit i = true := by
  by_contra hn
  apply hp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  cases hb : p.testBit i
  · rfl
  · exact absurd ⟨i, hb⟩ hn

set_option maxRecDepth 100000 in
theorem crossC_wit : ∀ (ws : List ℕ) (p q : ℕ), crossC ws p q = true →
    ∃ i j, p.testBit i = true ∧ q.testBit j = true ∧ ∀ w ∈ ws, w.testBit i = w.testBit (nP + j) := by
  intro ws
  induction ws with
  | nil =>
    intro p q h
    change (Bool.rec (Bool.rec true false (Nat.beq q 0)) false (Nat.beq p 0) : Bool) = true at h
    have hp : p ≠ 0 := by
      intro e
      subst e
      exact Bool.noConfusion (show false = true from h)
    have hq : q ≠ 0 := by
      intro e
      subst e
      cases hb : Nat.beq p 0
      · rw [hb] at h
        exact Bool.noConfusion (show false = true from h)
      · rw [hb] at h
        exact Bool.noConfusion (show false = true from h)
    obtain ⟨i, hi⟩ := bit_of_ne p hp
    obtain ⟨j, hj⟩ := bit_of_ne q hq
    exact ⟨i, j, hi, hj, by simp⟩
  | cons w ws ih =>
    intro p q h
    change (Bool.rec (Bool.rec (Bool.rec (crossC ws (Nat.xor p (Nat.land p w))
      (Nat.xor q (Nat.land q (Nat.shiftRight w nP)))) true (crossC ws (Nat.land p w) (Nat.land q (Nat.shiftRight w nP))))
      false (Nat.beq q 0)) false (Nat.beq p 0) : Bool) = true at h
    cases hp : Nat.beq p 0
    · rw [hp] at h
      cases hq : Nat.beq q 0
      · rw [hq] at h
        cases h1 : crossC ws (Nat.land p w) (Nat.land q (Nat.shiftRight w nP))
        · rw [h1] at h
          have h0 : crossC ws (Nat.xor p (Nat.land p w)) (Nat.xor q (Nat.land q (Nat.shiftRight w nP))) = true := h
          obtain ⟨i, j, pi, qj, hall⟩ := ih _ _ h0
          change (p ^^^ (p &&& w)).testBit i = true at pi
          change (q ^^^ (q &&& (w >>> nP))).testBit j = true at qj
          rw [Nat.testBit_xor, Nat.testBit_and] at pi
          rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight] at qj
          have pi' : p.testBit i = true ∧ w.testBit i = false := by
            revert pi; cases p.testBit i <;> cases w.testBit i <;> decide
          have qj' : q.testBit j = true ∧ w.testBit (nP + j) = false := by
            revert qj; cases q.testBit j <;> cases w.testBit (nP + j) <;> decide
          refine ⟨i, j, pi'.1, qj'.1, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with ev | hv
          · rw [ev, pi'.2, qj'.2]
          · exact hall v hv
        · obtain ⟨i, j, pi, qj, hall⟩ := ih _ _ h1
          change (p &&& w).testBit i = true at pi
          change (q &&& (w >>> nP)).testBit j = true at qj
          rw [Nat.testBit_and, Bool.and_eq_true] at pi
          rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at qj
          refine ⟨i, j, pi.1, qj.1, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with ev | hv
          · rw [ev, pi.2, qj.2]
          · exact hall v hv
      · rw [hq] at h
        exact Bool.noConfusion (show false = true from h)
    · rw [hp] at h
      exact Bool.noConfusion (show false = true from h)

set_option maxRecDepth 100000 in
theorem ops_diff (i j a b z : ℕ) (hz : z ∈ opsN a b) (h : z.testBit i ≠ z.testBit j) :
    a.testBit i ≠ a.testBit j ∨ b.testBit i ≠ b.testBit j := by
  have e1 : ∀ x y : ℕ, Nat.land x y = x &&& y := fun _ _ => rfl
  have e2 : ∀ x y : ℕ, Nat.lor x y = x ||| y := fun _ _ => rfl
  have e3 : ∀ x y : ℕ, Nat.xor x y = x ^^^ y := fun _ _ => rfl
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> revert h <;>
    simp only [e1, e2, e3, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit i <;> cases a.testBit j <;> cases b.testBit i <;> cases b.testBit j <;> decide

set_option maxRecDepth 100000 in
theorem coll_ok (c t : ℕ) (ht : t = hiM ∨ t = fullM) (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (ws : List ℕ)
    (hr : run t av L) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used t L v) : collOK c ws = true := by
  cases c with
  | zero => rfl
  | succ c =>
    change (Bool.rec true false (crossC ws fullM fullM) : Bool) = true
    cases hc : crossC ws fullM fullM
    · rfl
    · exfalso
      obtain ⟨i, j, pi, qj, hall⟩ := crossC_wit ws fullM fullM hc
      have hi : i < nP := by
        rw [show fullM = 2 ^ nP - 1 from rfl, Nat.testBit_two_pow_sub_one] at pi
        exact of_decide_eq_true pi
      have hj : j < nP := by
        rw [show fullM = 2 ^ nP - 1 from rfl, Nat.testBit_two_pow_sub_one] at qj
        exact of_decide_eq_true qj
      have hd : t.testBit i ≠ t.testBit (nP + j) := by
        rcases ht with rfl | rfl
        · rw [hiM_bit (nP + j) (Nat.le_add_right _ _) (by omega),
            show hiM = (2 ^ nP - 1) <<< nP from rfl, Nat.testBit_shiftLeft]
          have : ¬ (i ≥ nP) := by omega
          simp [this]
        · rw [show fullM = 2 ^ nP - 1 from rfl, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
          have : ¬ (nP + j < nP) := by omega
          simp [hi, this]
      obtain ⟨w, hw, hu, hD⟩ := run_sep t (fun w => w.testBit i ≠ w.testBit (nP + j)) hd
        (fun a b z hz h => ops_diff i (nP + j) a b z hz h) L av hr
      exact hD (hall w ((hm w).mpr ⟨hw, hu⟩))

set_option maxRecDepth 100000 in
theorem kidsG_hit (flt : ℕ → ℕ → ℕ → Bool) (e : ℕ) (hflt : fltOK flt e) (h : ℕ) (tl : List ℕ) (a b z : ℕ)
    (ka kb : Bool) (hn : (h :: tl).Nodup)
    (ha : a ∈ h :: tl) (hb : b ∈ h :: tl) (hab : a ≠ b) (hz : z ∈ opsN a b)
    (ord : a = h ∨ b = h ∨ h ≤ z) (fresh : z ∉ h :: tl) (slack : ka.toNat + kb.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ a ∧ v ≠ b) ∨ (v = a ∧ ka = true) ∨ (v = b ∧ kb = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    ∃ c, goodKid e z a b (h :: tl) ka kb c ∧ c ∈ kidsG flt e h tl (h :: tl) := by
  unfold kidsG
  by_cases hah : a = h
  · subst hah
    have hb' : b ∈ tl := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
    exact inner_hit flt e 0 (a :: tl) a b _ tl hiM [] _ hb' accOK_nil
      (fun sk' rest' acc' hp hk => pair_cb flt hflt 0 a b z (a :: tl) sk' rest' acc' ka kb hz (Nat.zero_le _)
        fresh hn (by simpa using hp.cons a) hk slack cut)
  · by_cases hbh : b = h
    · subst hbh
      have ha' : a ∈ tl := (List.mem_cons.mp ha).resolve_left hah
      obtain ⟨c, hq, hc⟩ := inner_hit flt e 0 (b :: tl) b a (goodKid e z b a (b :: tl) kb ka) tl hiM [] _ ha'
        accOK_nil
        (fun sk' rest' acc' hp hk => pair_cb flt hflt 0 b a z (b :: tl) sk' rest' acc' kb ka (opsN_swap hz)
          (Nat.zero_le _) fresh hn (by simpa using hp.cons b) hk (by omega) (cut_swap cut))
      exact ⟨c, goodKid_swap hq, hc⟩
    · have ha' : a ∈ tl := (List.mem_cons.mp ha).resolve_left hah
      have hb' : b ∈ tl := (List.mem_cons.mp hb).resolve_left hbh
      have hz' : h ≤ z := by
        rcases ord with o | o | o
        · exact absurd o hah
        · exact absurd o hbh
        · exact o
      obtain ⟨c, hq, hc⟩ := outer_hit flt e h (h :: tl) a b (goodKid e z a b (h :: tl) ka kb) tl
        (Nat.lor hiM (Nat.xor (Nat.shiftRight h nP) h)) [h] [] ha' hb' hab (accOK_cons accOK_nil h)
        (fun x y sk' rest' acc' hxy hp hk => by
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact pair_cb flt hflt h x y z (h :: tl) sk' rest' acc' ka kb hz hz' fresh hn (by simpa using hp) hk
              slack cut
          · obtain ⟨f1, hall⟩ := pair_cb flt hflt h x y z (h :: tl) sk' rest' acc' kb ka (opsN_swap hz) hz'
              fresh hn (by simpa using hp) hk (by omega) (cut_swap cut)
            exact ⟨f1, fun r hr => by
              obtain ⟨c, hq, hc⟩ := hall r hr
              exact ⟨c, goodKid_swap hq, hc⟩⟩)
      exact ⟨c, hq, innerK_mono flt e 0 (h :: tl) h tl hiM [] _ hc⟩

set_option maxRecDepth 100000 in
theorem kids_hit (e h : ℕ) (tl : List ℕ) (a b z : ℕ) (ka kb : Bool) (hn : (h :: tl).Nodup)
    (ha : a ∈ h :: tl) (hb : b ∈ h :: tl) (hab : a ≠ b) (hz : z ∈ opsN a b)
    (ord : a = h ∨ b = h ∨ h ≤ z) (fresh : z ∉ h :: tl) (slack : ka.toNat + kb.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ a ∧ v ≠ b) ∨ (v = a ∧ ka = true) ∨ (v = b ∧ kb = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    ∃ c, goodKid e z a b (h :: tl) ka kb c ∧ c ∈ kids e (h :: tl) := by
  cases e with
  | zero => exact kidsG_hit flt0 0 flt0_OK h tl a b z ka kb hn ha hb hab hz ord fresh slack cut
  | succ e1 =>
    obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ :=
      kidsG_hit fltT (e1 + 1) (fltT_OK _) h tl a b z ka kb hn ha hb hab hz ord fresh slack cut
    obtain ⟨kept', hp, hm⟩ := canonMap_hit _ _ _ _ hc
    exact ⟨_, ⟨kept', rfl, hp.nodup_iff.mpr hkn, fun v => hp.mem_iff.trans (hkm v), by rw [hp.length_eq]; exact hkl⟩, hm⟩

set_option maxRecDepth 100000 in
theorem rootRaw_hit (flt : ℕ → ℕ → ℕ → Bool) (e : ℕ) (hflt : fltOK flt e) (ws : List ℕ) (a b z : ℕ) (ka kb : Bool)
    (hn : ws.Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) (hz : z ∈ opsN a b)
    (fresh : z ∉ ws) (slack : ka.toNat + kb.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ a ∧ v ≠ b) ∨ (v = a ∧ ka = true) ∨ (v = b ∧ kb = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    ∃ c, goodKid e z a b ws ka kb c ∧ c ∈ outerK flt e 0 ws ws hiM [] [] := by
  exact outer_hit flt e 0 ws a b (goodKid e z a b ws ka kb) ws hiM [] [] ha hb hab accOK_nil
    (fun x y sk' rest' acc' hxy hp hk => by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact pair_cb flt hflt 0 x y z ws sk' rest' acc' ka kb hz (Nat.zero_le _) fresh hn (by simpa using hp) hk
          slack cut
      · obtain ⟨f1, hall⟩ := pair_cb flt hflt 0 x y z ws sk' rest' acc' kb ka (opsN_swap hz) (Nat.zero_le _)
          fresh hn (by simpa using hp) hk (by omega) (cut_swap cut)
        exact ⟨f1, fun r hr => by
          obtain ⟨c, hq, hc⟩ := hall r hr
          exact ⟨c, goodKid_swap hq, hc⟩⟩)

set_option maxRecDepth 100000 in
theorem kidsRoot_hit (e : ℕ) (ws : List ℕ) (a b z : ℕ) (ka kb : Bool) (hn : ws.Nodup)
    (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) (hz : z ∈ opsN a b)
    (fresh : z ∉ ws) (slack : ka.toNat + kb.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ a ∧ v ≠ b) ∨ (v = a ∧ ka = true) ∨ (v = b ∧ kb = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    ∃ c, goodKid e z a b ws ka kb c ∧ c ∈ kidsRoot e ws := by
  have key : ∃ flt : ℕ → ℕ → ℕ → Bool, fltOK flt e ∧ kidsRoot e ws = canonMap (outerK flt e 0 ws ws hiM [] []) := by
    cases e with
    | zero => exact ⟨flt0, flt0_OK, rfl⟩
    | succ e1 => exact ⟨fltT, fltT_OK _, rfl⟩
  obtain ⟨flt, hflt, hk⟩ := key
  rw [hk]
  obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := rootRaw_hit flt e hflt ws a b z ka kb hn ha hb hab hz fresh slack cut
  obtain ⟨kept', hp, hm⟩ := canonMap_hit _ _ _ _ hc
  exact ⟨_, ⟨kept', rfl, hp.nodup_iff.mpr hkn, fun v => hp.mem_iff.trans (hkm v), by rw [hp.length_eq]; exact hkl⟩, hm⟩

set_option maxRecDepth 100000 in
theorem isGoal_single (t : ℕ) (h : t = hiM ∨ t = fullM) : isGoal [t] = true := by
  change (Bool.rec (Nat.beq t fullM) true (Nat.beq t hiM) : Bool) = true
  rcases h with rfl | rfl
  · rw [Nat.beq_refl]
  · rw [Nat.beq_refl]; cases Nat.beq fullM hiM <;> rfl

set_option maxRecDepth 100000 in
theorem anyK_of_mem (f : ℕ → List ℕ → Bool) : ∀ (l : List (ℕ × List ℕ)) (c : ℕ × List ℕ), c ∈ l →
    f c.1 c.2 = true → anyK f l = true := by
  intro l
  induction l with
  | nil => intro c hc; simp at hc
  | cons d l ih =>
    intro c hc h
    change (Bool.rec (anyK f l) true (f d.1 d.2) : Bool) = true
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [h]
    · cases f d.1 d.2
      · exact ih c hc h
      · rfl

set_option maxRecDepth 100000 in
theorem node_complete (c t : ℕ) (ht : t = hiM ∨ t = fullM) (hD : ∀ i < nP, (sp t).testBit i = true) :
    ∀ (k : ℕ) (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (h : ℕ) (tl : List ℕ) (e : ℕ), tight t av L → normal av L →
      L.length ≤ k → (h :: tl).Nodup → (∀ v, v ∈ h :: tl ↔ v ∈ av ∧ used t L v) → e + (tl.length + 1) = k + 1 →
      (∀ g ∈ L.head?, g.1 = h ∨ g.2.1 = h ∨ h ≤ g.2.2) → node c k e (h :: tl) = true := by
  intro k
  induction k with
  | zero =>
    intro L av h tl e hti _ hl hn hm _ _
    have hL : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst hL
    have e1 := single_of hn ((hm t).mpr ⟨hti.1, rfl⟩) (fun v hv => ((hm v).mp hv).2)
    rw [e1]
    exact isGoal_single t ht
  | succ k ih =>
    intro L av h tl e hti hno hl hn hm he ho
    change (Bool.rec (Bool.rec false (anyK (node c k) (kids e (h :: tl))) (collOK c (h :: tl))) true
      (isGoal (h :: tl)) : Bool) = true
    cases hg : isGoal (h :: tl)
    · rw [coll_ok c t ht L av (h :: tl) hti.1 hm]
      change anyK (node c k) (kids e (h :: tl)) = true
      cases L with
      | nil =>
        have e1 := single_of hn ((hm t).mpr ⟨hti.1, rfl⟩) (fun v hv => ((hm v).mp hv).2)
        rw [e1, isGoal_single t ht] at hg
        exact absurd hg (by simp)
      | cons g L' =>
        obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child t hD av g L' (h :: tl) e k hti
          (by simpa using hl) hn hm (by simp only [List.length_cons]; omega)
        obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kids_hit e h tl g.1 g.2.1 g.2.2 ka kb hn ha hb hti.1.2.2.1
          hti.1.2.2.2.1 (ho g (by simp)) hz slack (fun kept hk => (hkept kept hk).1)
        apply anyK_of_mem _ _ _ hc
        obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
        apply ih L' (insert g.2.2 av) g.2.2 kept _ (tight_tail hti) hno.2 (by simpa using hl) (hnd hkn) hmem
        · simp only [List.length_cons] at hkl
          omega
        · intro g2 hg2
          have nn := hno.1 g2 hg2
          cases L' with
          | nil => simp at hg2
          | cons g2' L'' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg2
            subst hg2
            have r := hti.1.2.2.2.2
            by_cases c1 : g2'.1 = g.2.2
            · exact Or.inl c1
            · by_cases c2 : g2'.2.1 = g.2.2
              · exact Or.inr (Or.inl c2)
              · right; right
                apply Nat.le_of_not_lt
                intro lt
                exact nn ⟨(Finset.mem_insert.mp r.1).resolve_left c1, (Finset.mem_insert.mp r.2.1).resolve_left c2, lt⟩
    · rfl

set_option maxRecDepth 100000 in
theorem toNat_ops (a b z : W) (hz : z ∈ ops a b) : z.toNat ∈ opsN a.toNat b.toNat := by
  have e : ∀ x y : W, x &&& ~~~y = x ^^^ (x &&& y) := by
    intro x y
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hz
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false]
  rcases hz with rfl | rfl | rfl | rfl
  · exact Or.inl (BitVec.toNat_and a b)
  · exact Or.inr (Or.inl (BitVec.toNat_or a b))
  · right; right; left
    rw [e, BitVec.toNat_xor, BitVec.toNat_and]; rfl
  · right; right; right
    rw [e, BitVec.toNat_xor, BitVec.toNat_and, Nat.and_comm]; rfl

set_option maxRecDepth 100000 in
theorem run_of_build (t : W) : ∀ (k : ℕ) (av : Finset W), build basicOps t k av →
    ∃ L : List (ℕ × ℕ × ℕ), L.length ≤ k ∧ run t.toNat (av.image BitVec.toNat) L := by
  intro k
  induction k with
  | zero => intro av h; exact ⟨[], Nat.le_refl _, Finset.mem_image_of_mem _ h⟩
  | succ k ih =>
    intro av h
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨L, hl, hr⟩ := ih av skip
      exact ⟨L, by omega, hr⟩
    · obtain ⟨L, hl, hr⟩ := ih _ tail
      rw [Finset.image_insert] at hr
      exact ⟨(a.toNat, b.toNat, z.toNat) :: L, by simp only [List.length_cons]; omega,
        Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb, fun e => hab (BitVec.eq_of_toNat_eq e),
        toNat_ops a b z (List.mem_toFinset.mp hz), hr⟩

set_option maxRecDepth 100000 in
theorem low_bits (x : ℕ) (h : Nat.land x fullM = fullM) : ∀ i < nP, x.testBit i = true := by
  intro i hi
  have e := congrArg (fun y => Nat.testBit y i) h
  change (x &&& (2 ^ nP - 1)).testBit i = (2 ^ nP - 1).testBit i at e
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at e
  simpa [hi] using e

end Fast

def F (b : Bool) (x : Fin 6 → Bool) : Bool := Nat.testBit (if b then 0x1357377757777777 else 0x135f377f577f777f) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def bitColumn0 : ℕ := 0x7371adf4c1c285d
def bitColumn1 : ℕ := 0x9e9fda981a1d6a2
def bitColumn2 : ℕ := 0xe77a7dff1ce1f3f
def bitColumn3 : ℕ := 0xfcbfdf2fe0fe7c3
def bitColumn4 : ℕ := 0xffe43ff7ff007fc
def bitColumn5 : ℕ := 0xfffff24bffff800
def rowsN : List ℕ := [bitColumn0, bitColumn1, bitColumn2, bitColumn3, bitColumn4, bitColumn5]
def rows : List W := rowsN.map (BitVec.ofNat 60)
theorem rows_eq : rows.map BitVec.toNat = rowsN := by decide +kernel
theorem only_full : ∀ ws ∈ rowsN.sublists, (decide (ws.length ≤ 8+2) && cutFull ws) = true → ws = rowsN := by decide +kernel


set_option maxRecDepth 14000 in
def bitInterchange (i j x : ℕ) : ℕ :=
  if x.testBit i = x.testBit j then x else x ^^^ ((2 ^ i) ||| (2 ^ j))

set_option maxRecDepth 14000 in
def switchIndex (i j k : ℕ) : ℕ := if k = i then j else if k = j then i else k

set_option maxRecDepth 14000 in
theorem bitInterchange_bit (i j x k : ℕ) :
    (bitInterchange i j x).testBit k = x.testBit (switchIndex i j k) := by
  by_cases h : x.testBit i = x.testBit j
  · rw [bitInterchange, ite_eq_left h]
    by_cases hki : k = i
    · simpa [switchIndex, hki] using h
    · by_cases hkj : k = j
      · subst k
        simpa [switchIndex, hki] using h.symm
      · simp [switchIndex, hki, hkj]
  · rw [bitInterchange, ite_eq_right h, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases hki : k = i
    · subst k
      simp [switchIndex]
      cases e : x.testBit i <;> cases f : x.testBit j <;> simp_all
    · by_cases hkj : k = j
      · subst k
        simp [switchIndex, hki, Ne.symm hki]
        cases e : x.testBit i <;> cases f : x.testBit j <;> simp_all
      · simp [switchIndex, hki, hkj, Ne.symm hki, Ne.symm hkj]

set_option maxRecDepth 14000 in
theorem switchIndex_twice (i j k : ℕ) : switchIndex i j (switchIndex i j k) = k := by
  unfold switchIndex
  split_ifs <;> omega

set_option maxRecDepth 14000 in
theorem bitInterchange_injective (i j : ℕ) : Function.Injective (bitInterchange i j) := by
  intro a b h
  apply Nat.eq_of_testBit_eq
  intro k
  have eq := congrArg (fun z : ℕ => z.testBit (switchIndex i j k)) h
  simpa only [bitInterchange_bit, switchIndex_twice] using eq

set_option maxRecDepth 14000 in
def moveBits : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (i,j) :: l, x => moveBits l (bitInterchange i j x)

set_option maxRecDepth 14000 in
theorem moveBits_injective (l : List (ℕ × ℕ)) : Function.Injective (moveBits l) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons s l ih => exact ih.comp (bitInterchange_injective s.1 s.2)

set_option maxRecDepth 14000 in
theorem moveBits_ops (l : List (ℕ × ℕ)) (a b z : ℕ) (hz : z ∈ opsN a b) :
    moveBits l z ∈ opsN (moveBits l a) (moveBits l b) := by
  induction l generalizing a b z with
  | nil => exact hz
  | cons s l ih =>
    apply ih
    have hand (x y : ℕ) : bitInterchange s.1 s.2 (Nat.land x y) = Nat.land (bitInterchange s.1 s.2 x) (bitInterchange s.1 s.2 y) := by
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [show ∀ a b, Nat.land a b = a &&& b from fun _ _ => rfl, bitInterchange_bit, Nat.testBit_and]
    have hor (x y : ℕ) : bitInterchange s.1 s.2 (Nat.lor x y) = Nat.lor (bitInterchange s.1 s.2 x) (bitInterchange s.1 s.2 y) := by
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [show ∀ a b, Nat.lor a b = a ||| b from fun _ _ => rfl, bitInterchange_bit, Nat.testBit_or]
    have hxor (x y : ℕ) : bitInterchange s.1 s.2 (Nat.xor x y) = Nat.xor (bitInterchange s.1 s.2 x) (bitInterchange s.1 s.2 y) := by
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [show ∀ a b, Nat.xor a b = a ^^^ b from fun _ _ => rfl, bitInterchange_bit, Nat.testBit_xor]
    simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl <;> simp only [hand,hor,hxor] <;> tauto

set_option maxRecDepth 14000 in
abbrev Trace := List (ℕ × ℕ × ℕ)
set_option maxRecDepth 14000 in
def moveGate (s : ℕ → ℕ) (g : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (s g.1,s g.2.1,s g.2.2)

set_option maxRecDepth 14000 in
theorem move_run (m : List (ℕ × ℕ)) (t : ℕ) (L : Trace) (av : Finset ℕ) (hr : run t av L) :
    run (moveBits m t) (av.image (moveBits m)) (L.map (moveGate (moveBits m))) := by
  induction L generalizing av with
  | nil => exact Finset.mem_image_of_mem _ hr
  | cons g L ih =>
    rcases hr with ⟨ha,hb,hab,hz,ht⟩
    refine ⟨Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ hb,fun e => hab (moveBits_injective m e),moveBits_ops m _ _ _ hz,?_⟩
    simpa only [Finset.image_insert, moveGate] using ih _ ht

set_option maxRecDepth 14000 in
def bitMoves0 : List (ℕ × ℕ) := [(0,11), (30,41), (1,12), (31,42), (3,4), (33,34), (6,20), (36,50), (7,21), (37,51), (8,22), (38,52), (9,23), (39,53), (10,24), (40,54)]
set_option maxRecDepth 14000 in
def bitMoves1 : List (ℕ × ℕ) := [(0,6), (30,36), (1,7), (31,37), (11,20), (41,50), (12,21), (42,51), (15,16), (45,46), (17,25), (47,55), (18,26), (48,56), (19,27), (49,57)]
set_option maxRecDepth 14000 in
def bitMoves2 : List (ℕ × ℕ) := [(0,20), (30,50), (1,21), (31,51), (3,4), (33,34), (6,11), (36,41), (7,12), (37,42), (8,22), (38,52), (9,23), (39,53), (10,24), (40,54), (15,16), (45,46), (17,25), (47,55), (18,26), (48,56), (19,27), (49,57)]
set_option maxRecDepth 14000 in
def bitMoves3 : List (ℕ × ℕ) := [(0,1), (30,31), (2,14), (32,44), (3,15), (33,45), (4,16), (34,46), (5,13), (35,43), (6,12), (36,42), (7,11), (37,41), (8,17), (38,47), (9,18), (39,48), (10,19), (40,49), (20,21), (50,51), (22,25), (52,55), (23,26), (53,56), (24,27), (54,57), (28,29), (58,59)]
set_option maxRecDepth 14000 in
def bitMoves4 : List (ℕ × ℕ) := [(0,12), (30,42), (0,20), (30,50), (0,7), (30,37), (1,11), (31,41), (1,21), (31,51), (1,6), (31,36), (2,14), (32,44), (3,15), (33,45), (3,4), (33,34), (3,16), (33,46), (5,13), (35,43), (8,17), (38,47), (8,22), (38,52), (8,25), (38,55), (9,18), (39,48), (9,23), (39,53), (9,26), (39,56), (10,19), (40,49), (10,24), (40,54), (10,27), (40,57), (28,29), (58,59)]
set_option maxRecDepth 14000 in
def bitMoves5 : List (ℕ × ℕ) := [(0,7), (30,37), (0,20), (30,50), (0,12), (30,42), (1,6), (31,36), (1,21), (31,51), (1,11), (31,41), (2,14), (32,44), (3,16), (33,46), (3,4), (33,34), (3,15), (33,45), (5,13), (35,43), (8,25), (38,55), (8,22), (38,52), (8,17), (38,47), (9,26), (39,56), (9,23), (39,53), (9,18), (39,48), (10,27), (40,57), (10,24), (40,54), (10,19), (40,49), (28,29), (58,59)]
set_option maxRecDepth 14000 in
def bitMoves6 : List (ℕ × ℕ) := [(0,21), (30,51), (1,20), (31,50), (2,14), (32,44), (3,16), (33,46), (4,15), (34,45), (5,13), (35,43), (6,7), (36,37), (8,25), (38,55), (9,26), (39,56), (10,27), (40,57), (11,12), (41,42), (17,22), (47,52), (18,23), (48,53), (19,24), (49,54), (28,29), (58,59)]
set_option maxRecDepth 14000 in
def boundaryMoves : List (List (ℕ × ℕ)) := [bitMoves0, bitMoves1, bitMoves2, bitMoves3, bitMoves4, bitMoves5, bitMoves6]
set_option maxRecDepth 14000 in
theorem boundary_stable : ∀ m∈boundaryMoves, rowsN.toFinset.image (moveBits m) = rowsN.toFinset ∧ moveBits m hiM = hiM ∧ moveBits m fullM = fullM := by decide +kernel
set_option maxRecDepth 14000 in
def admissibleHead (ws : List ℕ) : Bool := match ws with
  | [] => false
  | z :: _ => boundaryMoves.all fun m => decide (z ≤ moveBits m z)

set_option maxRecDepth 14000 in
theorem leastNormalHead (t : ℕ) (ht : t = hiM ∨ t = fullM) (L : Trace) (hr : run t rowsN.toFinset L) :
    ∃ L' : Trace, tight t rowsN.toFinset L' ∧ normal rowsN.toFinset L' ∧ L'.length ≤ L.length ∧
      ∀ g ∈ L'.head?, admissibleHead [g.2.2] = true := by
  classical
  let av := rowsN.toFinset
  change run t av L at hr
  obtain ⟨L0, h0, hl0⟩ := exists_tight hr
  cases L0 with
  | nil => exact ⟨[], h0, trivial, hl0, by simp⟩
  | cons g0 tail0 =>
    let ok (z : ℕ) := ∃ (g : ℕ × ℕ × ℕ) (tail : Trace), g.2.2 = z ∧
      (g :: tail).length = (g0 :: tail0).length ∧ run t av (g :: tail)
    have anyok : ∃ z, ok z := ⟨_, g0, tail0, rfl, rfl, h0.1⟩
    obtain ⟨g, tail, hmin, hlen, r⟩ := Nat.find_spec anyok
    have least (z : ℕ) (hz : ok z) : g.2.2 ≤ z := hmin ▸ Nat.find_min' anyok hz
    have hs : admissibleHead [g.2.2] = true := by
      apply List.all_eq_true.mpr
      intro m hm
      obtain ⟨perm,hhi,hlo⟩ := boundary_stable m hm
      have fixed : moveBits m t = t := by rcases ht with rfl | rfl <;> assumption
      have moved := move_run m t (g :: tail) av r
      rw [fixed, show av.image (moveBits m) = av from perm] at moved
      exact decide_eq_true (least _ ⟨_, _, rfl, by simpa using hlen, moved⟩)
    obtain ⟨rest, hrest, rr, nr⟩ := sort_normal t tail _ r.2.2.2.2
    have r' : run t av (g :: rest) := ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,rr⟩
    have len' : (g :: rest).length = (g0 :: tail0).length := by simpa [hrest] using hlen
    refine ⟨g :: rest, ⟨r', fun L' h' => len' ▸ h0.2 L' h'⟩, ⟨?_, nr⟩, len' ▸ hl0, ?_⟩
    · intro h hh neg
      cases rest with
      | nil => simp at hh
      | cons head tail' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
        subst h
        have shifted : run t av (head :: g :: tail') := by
          refine ⟨neg.1,neg.2.1,rr.2.2.1,rr.2.2.2.1,Finset.mem_insert_of_mem r.1,Finset.mem_insert_of_mem r.2.1,r.2.2.1,r.2.2.2.1,?_⟩
          rw [Finset.insert_comm]
          exact rr.2.2.2.2
        exact (Nat.not_lt_of_ge (least _ ⟨_,_,rfl,by simpa using len',shifted⟩)) neg.2.2
    · intro h hh
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
      subst h
      exact hs


set_option maxRecDepth 14000 in
noncomputable def orbitKids (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  (kidsRoot e ws).filter fun c => admissibleHead c.2
set_option maxRecDepth 14000 in
noncomputable def orbitRoot (c k e : ℕ) (ws : List ℕ) : Bool := Bool.rec (anyK (node c k) (orbitKids e ws)) true (isGoal ws)
set_option maxRecDepth 14000 in
noncomputable def orbitSearch (c k : ℕ) (inputs : List ℕ) : Bool :=
  inputs.sublists.any fun ws => decide (ws.length ≤ k + 2) && cutFull ws && orbitRoot c k (k + 2 - ws.length) ws
set_option maxRecDepth 14000 in
theorem orbitRoot_complete (c t : ℕ) (ht : t = hiM ∨ t = fullM) (hD : ∀ i < nP, (sp t).testBit i = true)
    (k : ℕ) (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (ws : List ℕ) (e : ℕ) (hti : tight t av L) (hno : normal av L)
    (hl : L.length ≤ k + 1) (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used t L v)
    (he : e + ws.length = k + 2) (hord : ∀ g ∈ L.head?, admissibleHead [g.2.2] = true) : orbitRoot c k e ws = true := by
  change (Bool.rec (anyK (node c k) (orbitKids e ws)) true (isGoal ws) : Bool) = true
  cases hg : isGoal ws
  · change anyK (node c k) (orbitKids e ws) = true
    cases L with
    | nil =>
      have e1 := single_of hn ((hm t).mpr ⟨hti.1, rfl⟩) (fun v hv => ((hm v).mp hv).2)
      rw [e1, isGoal_single t ht] at hg
      exact absurd hg (by simp)
    | cons g L' =>
      obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child t hD av g L' ws e k hti
        (by simpa using hl) hn hm he
      obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsRoot_hit e ws g.1 g.2.1 g.2.2 ka kb hn ha hb hti.1.2.2.1
        hti.1.2.2.2.1 hz slack (fun kept hk => (hkept kept hk).1)
      have good : admissibleHead (g.2.2 :: kept) = true := hord g (by simp)
      apply anyK_of_mem _ _ _ (List.mem_filter.mpr ⟨hc, good⟩)
      obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
      apply node_complete c t ht hD k L' (insert g.2.2 av) g.2.2 kept _ (tight_tail hti) hno.2 (by simpa using hl)
        (hnd hkn) hmem
      · omega
      · intro g2 hg2
        have nn := hno.1 g2 hg2
        cases L' with
        | nil => simp at hg2
        | cons g2' L'' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg2
          subst hg2
          have r := hti.1.2.2.2.2
          by_cases c1 : g2'.1 = g.2.2
          · exact Or.inl c1
          · by_cases c2 : g2'.2.1 = g.2.2
            · exact Or.inr (Or.inl c2)
            · right; right
              apply Nat.le_of_not_lt
              intro lt
              exact nn ⟨(Finset.mem_insert.mp r.1).resolve_left c1, (Finset.mem_insert.mp r.2.1).resolve_left c2, lt⟩
  · rfl

set_option maxRecDepth 14000 in
theorem orbitSearch_complete (c t : ℕ) (ht : t = hiM ∨ t = fullM) (hD : ∀ i < nP, (sp t).testBit i = true)
    (k : ℕ) (hn : rowsN.Nodup) (L : List (ℕ × ℕ × ℕ)) (hr : run t rowsN.toFinset L)
    (hl : L.length ≤ k + 1) : orbitSearch c k rowsN = true := by
  classical
  obtain ⟨L1, ht1, n1, limit, perm⟩ := leastNormalHead t ht L hr
  have r1 := ht1.1
  let ws := rowsN.filter (fun v => decide (used t L1 v))
  have hm : ∀ v, v ∈ ws ↔ v ∈ rowsN.toFinset ∧ used t L1 v := by
    intro v; simp [ws]
  have hnd : ws.Nodup := hn.filter _
  have hc := frontier_card t L1 _ ws ht1 hnd (fun v hv => (hm v).mp hv)
  have hcut : cutFull ws = true := by
    have le : allM ≤ cutN ws ||| hiM := by
      apply ge_of_bits
      intro i hi
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases c : i < nP
      · left
        obtain ⟨w, hw, hu, hb⟩ := run_sep t (fun w => (sp w).testBit i = true) (hD i c)
          (fun a b z hz h => ops_sep i a b z hz h) L1 _ r1
        exact (cutN_bit ws i).mpr ⟨w, (hm w).mpr ⟨hw, hu⟩, hb⟩
      · exact Or.inr (hiM_bit i (by omega) hi)
    have z0 : Nat.sub allM (Nat.lor (cutN ws) hiM) = 0 := Nat.sub_eq_zero_of_le le
    unfold cutFull
    rw [z0]
    rfl
  have hroot := orbitRoot_complete c t ht hD k L1 _ ws (k + 2 - ws.length) ht1 n1 (by omega) hnd hm (by omega) perm
  unfold orbitSearch
  exact List.any_eq_true.mpr ⟨ws, List.mem_sublists.mpr List.filter_sublist,
    by simp [hcut, hroot]; omega⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 14000 in
private def orbitBit (k : Fin 60) (z : W) : Bool := z[k.val]
set_option maxRecDepth 14000 in
private def orbitStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
set_option maxRecDepth 14000 in
theorem bound_from_orbit (wanted : (Fin 6 → Bool) → Bool) (inputs : List W) (width : inputs.length = 6)
    (inputIds : inputs.map BitVec.toNat = rowsN) (reject : orbitSearch 0 8 rowsN = false)
    (g1 : goal.toNat = hiM) (g2 : (~~~goal).toNat = fullM)
    (d1 : Nat.land (sp hiM) fullM = fullM) (d2 : Nat.land (sp fullM) fullM = fullM)
    (sample : ∀ k : Fin 60, wanted (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = wanted x) :
    9 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 60) :
      (gs.foldl orbitStep (inputs.map (orbitBit k))).getD o false = orbitBit k (~~~goal) := by
    let x (i : Fin 6) : Bool := orbitBit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (orbitBit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (orbitBit k)) = orbitBit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run0⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a c : ℕ} (h : a ≤ c) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t c inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  obtain ⟨L, hl, hr⟩ := run_of_build t 9 _ (lift low run0)
  have himg : inputs.toFinset.image BitVec.toNat = (inputs.map BitVec.toNat).toFinset := by
    ext v; simp
  rw [himg] at hr
  have ht' : t.toNat = hiM ∨ t.toNat = fullM := by
    rcases ht with rfl | rfl
    · exact Or.inl g1
    · exact Or.inr g2
  have hD : ∀ i < nP, (sp t.toNat).testBit i = true := by
    rcases ht' with e | e <;> rw [e]
    · exact low_bits _ d1
    · exact low_bits _ d2
  rw [inputIds] at hr
  have fin := orbitSearch_complete 0 t.toNat ht' hD 8 (by decide) L hr hl
  exact Bool.noConfusion (reject.symm.trans fin)



set_option maxRecDepth 14000 in
def rootChild0 : ℕ × List ℕ := (2, [0x121188900000000, bitColumn0, bitColumn1, bitColumn2, bitColumn3, bitColumn4, bitColumn5])
set_option maxRecDepth 14000 in
def rootChild1 : ℕ × List ℕ := (2, [0xfffffffcdbdfeff, bitColumn0, bitColumn1, bitColumn2, bitColumn3, bitColumn4, bitColumn5])
set_option maxRecDepth 14000 in
def rootChild2 : ℕ × List ℕ := (2, [0x61602564c1c285d, bitColumn0, bitColumn1, bitColumn2, bitColumn3, bitColumn4, bitColumn5])
set_option maxRecDepth 14000 in
def rootChild4 : ℕ × List ℕ := (2, [0x63702df400c081d, bitColumn0, bitColumn2, bitColumn1, bitColumn3, bitColumn4, bitColumn5])
set_option maxRecDepth 14000 in
def rootChild5 : ℕ × List ℕ := (2, [0xf77bfdffdde3f7f, bitColumn0, bitColumn2, bitColumn1, bitColumn3, bitColumn4, bitColumn5])
set_option maxRecDepth 14000 in
def rootChild8 : ℕ × List ℕ := (2, [0x70318d24c0c2041, bitColumn0, bitColumn3, bitColumn1, bitColumn2, bitColumn4, bitColumn5])
set_option maxRecDepth 14000 in
def rootChild18 : ℕ × List ℕ := (2, [0xdb4000005d, bitColumn0, bitColumn5, bitColumn1, bitColumn2, bitColumn3, bitColumn4])
set_option maxRecDepth 14000 in
def rootChild21 : ℕ × List ℕ := (2, [0xffffffff1efdfbf, bitColumn1, bitColumn2, bitColumn0, bitColumn3, bitColumn4, bitColumn5])
set_option maxRecDepth 14000 in
def rootChild23 : ℕ × List ℕ := (2, [0x6160256704e091d, bitColumn1, bitColumn2, bitColumn0, bitColumn3, bitColumn4, bitColumn5])
set_option maxRecDepth 14000 in
def rootChild27 : ℕ × List ℕ := (2, [0x60200527e0e2141, bitColumn1, bitColumn3, bitColumn0, bitColumn2, bitColumn4, bitColumn5])
set_option maxRecDepth 14000 in
def rootChild34 : ℕ × List ℕ := (2, [0x89000006a2, bitColumn1, bitColumn5, bitColumn0, bitColumn2, bitColumn3, bitColumn4])
set_option maxRecDepth 14000 in
def rootChild36 : ℕ × List ℕ := (2, [0xe43a5d2f00e0703, bitColumn2, bitColumn3, bitColumn0, bitColumn1, bitColumn4, bitColumn5])
set_option maxRecDepth 14000 in
def rootChild37 : ℕ × List ℕ := (2, [0xfffffffffcfffff, bitColumn2, bitColumn3, bitColumn0, bitColumn1, bitColumn4, bitColumn5])
set_option maxRecDepth 14000 in
def rootChild40 : ℕ × List ℕ := (2, [0xe7603df71c0073c, bitColumn2, bitColumn4, bitColumn0, bitColumn1, bitColumn3, bitColumn5])
set_option maxRecDepth 14000 in
def rootChild41 : ℕ × List ℕ := (2, [0xfffe7fffffe1fff, bitColumn2, bitColumn4, bitColumn0, bitColumn1, bitColumn3, bitColumn5])
set_option maxRecDepth 14000 in
def rootChild46 : ℕ × List ℕ := (2, [0xdb4000073f, bitColumn2, bitColumn5, bitColumn0, bitColumn1, bitColumn3, bitColumn4])
set_option maxRecDepth 14000 in
def rootChild54 : ℕ × List ℕ := (2, [0xd2400007c3, bitColumn3, bitColumn5, bitColumn0, bitColumn1, bitColumn2, bitColumn4])
set_option maxRecDepth 14000 in
def orbitRoots : List (ℕ × List ℕ) := [rootChild0, rootChild1, rootChild2, rootChild4, rootChild5, rootChild8, rootChild18, rootChild21, rootChild23, rootChild27, rootChild34, rootChild36, rootChild37, rootChild40, rootChild41, rootChild46, rootChild54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild0 : node 0 8 rootChild0.1 rootChild0.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild1 : node 0 8 rootChild1.1 rootChild1.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild2 : node 0 8 rootChild2.1 rootChild2.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild4 : node 0 8 rootChild4.1 rootChild4.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild5 : node 0 8 rootChild5.1 rootChild5.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild8 : node 0 8 rootChild8.1 rootChild8.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild18 : node 0 8 rootChild18.1 rootChild18.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild21 : node 0 8 rootChild21.1 rootChild21.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild23 : node 0 8 rootChild23.1 rootChild23.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild27 : node 0 8 rootChild27.1 rootChild27.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild34 : node 0 8 rootChild34.1 rootChild34.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild36 : node 0 8 rootChild36.1 rootChild36.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild37 : node 0 8 rootChild37.1 rootChild37.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild40 : node 0 8 rootChild40.1 rootChild40.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild41 : node 0 8 rootChild41.1 rootChild41.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild46 : node 0 8 rootChild46.1 rootChild46.2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noRootChild54 : node 0 8 rootChild54.1 rootChild54.2 = false := by decide +kernel
set_option maxRecDepth 14000 in
lemma allKFalse (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ))
    (good : ∀ v∈l, f v.1 v.2=false) : anyK f l=false := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    change (Bool.rec (anyK f l) true (f v.1 v.2) : Bool)=false
    rw [good v List.mem_cons_self]
    exact ih (fun x hx => good x (List.mem_cons_of_mem _ hx))
set_option maxRecDepth 14000 in
theorem noOrbitRoots : anyK (node 0 8) orbitRoots = false := by
  apply allKFalse
  intro v hv
  simp only [orbitRoots,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noRootChild0
  · exact noRootChild1
  · exact noRootChild2
  · exact noRootChild4
  · exact noRootChild5
  · exact noRootChild8
  · exact noRootChild18
  · exact noRootChild21
  · exact noRootChild23
  · exact noRootChild27
  · exact noRootChild34
  · exact noRootChild36
  · exact noRootChild37
  · exact noRootChild40
  · exact noRootChild41
  · exact noRootChild46
  · exact noRootChild54


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

set_option maxRecDepth 14000 in
theorem orbit_enumeration : orbitKids 4 rowsN = orbitRoots := by decide +kernel

set_option maxRecDepth 14000 in
theorem root_orbit_false : orbitRoot 0 8 4 rowsN = false := by
  change (Bool.rec (anyK (node 0 8) (orbitKids 4 rowsN)) true (isGoal rowsN) : Bool) = false
  rw [show isGoal rowsN = false by decide +kernel, orbit_enumeration]
  exact noOrbitRoots

set_option maxRecDepth 14000 in
theorem orbit_reject : orbitSearch 0 8 rowsN = false := by
  unfold orbitSearch
  rw [List.any_eq_false]
  intro ws hws
  cases h : (decide (ws.length ≤ 8 + 2) && cutFull ws)
  · simp
  · have heq := only_full ws hws h
    subst heq
    have e : 8 + 2 - rowsN.length = 4 := by decide
    rw [e, root_orbit_false]
    simp

set_option maxRecDepth 14000 in
theorem bound (b : Bool) (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = F b x) : 9 < binaryCost gs :=
  bound_from_orbit (F b) rows rfl rows_eq orbit_reject (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by cases b <;> decide +kernel) gs o hg he


end PEqualNP.Outside.V_meta_96799__k14_aux.CommonCofactor

namespace PEqualNP.Outside.V_meta_96799__k14_aux.CompleteRepair
open PEqualNP.Outside.V_meta_96799__k14_aux.AntitoneFourteen
theorem lowBound : BinaryFloor false := by
  intro gs o law computes
  exact PEqualNP.Outside.V_meta_96799__k14_aux.CommonCofactor.bound false gs o law computes
theorem highBound : BinaryFloor true := by
  intro gs o law computes
  exact PEqualNP.Outside.V_meta_96799__k14_aux.CommonCofactor.bound true gs o law computes
end PEqualNP.Outside.V_meta_96799__k14_aux.CompleteRepair
theorem PEqualNP.Outside.V_meta_96799__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (((324482935 * 2^48 + 96170617017183) * 2^48 + 61020068345727) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (((324482935 * 2^48 + 96170617017183) * 2^48 + 61020068345727) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  PEqualNP.Outside.V_meta_96799__k14_aux.ArchiveRepair.revisedValue PEqualNP.Outside.V_meta_96799__k14_aux.CompleteRepair.lowBound PEqualNP.Outside.V_meta_96799__k14_aux.CompleteRepair.highBound
