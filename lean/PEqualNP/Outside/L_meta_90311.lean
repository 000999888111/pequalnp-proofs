import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_90311_aux
def bigNat_0 : Nat := 0x1ffefff5ffeabffd555ffdffeaaaffeabffaffeffeffd555ffd57ff5ffdffd57ff5ffdffd7ff7ff7ff0000000000000000
def bigNat_1 : Nat := 0x1002aaa002a800a002002a800a0020028008008000000000000000000
def bigNat_2 : Nat := 0x2001000a00154002aaa0020015550015400500100000000000000000000000000000000000000000000000000000000000
def bigNat_3 : Nat := 0x7ff0000003ff80ffe3ffbff82f00002f000bc02f02f0013c04f04f015c15c16c0000000000000000ffe7ff4ffea9ffd554ffcffeaaa7fea9ffa7fe7fe001555ffd57ff5ffdffd57ff5ffdffd7ff7ff7ffaaaaaaaaaaaaaaaa
def bigNat_4 : Nat := 0x3ffc7ff88fff1110007ff888800220008003ff9d111135144e453913d144e853a13b14e84ea4e940000000000000001096c4b18962292c44512d1962228968a25a896896ffc44400110004001ffd10004001ffd0007ff7ffcccccccccccccccc
def bigNat_5 : Nat := 0x7ff80007ffa0fff4140007ffa0a00028000bff8002d2414552516495d2592516895b25a256a9689698000000000000000192a895192a82a550512552aa82892aa24aa92a92affd05000140005ffc00140005ffc0017ff0007fff0f0f0f0f0f0f0f0
def bigNat_6 : Nat := 0x7ffbffd00000fff5400007ffaa00002affe00000035454065455b5069469455ad06a46a45ab1ab1aa00000000000000001a4cd26524c02c995014994cca80a4caa930a4ca4cffd50000157ff000000157ff00000017ff7ff000ff00ff00ff00ff00
def bigNat_7 : Nat := 0x7ffbffd7ffaa0000000007ffaaabff8000000000039855579801c6071871855ce17387381cc1cc1cc00000000000000001c70e385c70ab0e00018e18f0aaac70031c0c70c70ffd555ffc0000000000157ff5ffdffc000000000ffff0000ffff0000
def bigNat_8 : Nat := 0x7ffbffd7ffaafff5557ff000000000000000000003e05557e055f817e07e001f007c07c01f01f01f000000000000000001f80fc05f80abf01555f01f00000f8003e00f80f80ffd555ffd57ff5ffdffc00000000000000000000ffffffff00000000
def bigNat_9 : Nat := 0x1ffefff5ffeabffd555ffdffeaaaffeabffaffeffeffd555ffd57ff5ffdffd57ff5ffdffd7ff7ff7ffeaaaaaa8aaa8a880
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
def NN : Nat := 390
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
def tstCore (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (tstCore d l e v F) (Nat.beq (cov d l v) l)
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
def segsX : List (ℕ × ℕ) := [(63, 75), (75, 87), (87, 99), (99, 101), (101, 113), (113, 125), (125, 127), (127, 139), (139, 141), (141, 143), (143, 145), (145, 157), (157, 169), (169, 171), (171, 183), (183, 185), (185, 187), (187, 189), (189, 201), (201, 203), (203, 205), (205, 207), (207, 209), (209, 211), (211, 213), (213, 224)]
def segsY : List (ℕ × ℕ) := [(224, 236), (236, 248), (248, 250), (250, 262), (262, 264), (264, 266), (266, 268), (268, 280), (280, 282), (282, 284), (284, 286), (286, 288), (288, 290), (290, 292), (292, 305), (305, 317), (317, 319), (319, 321), (321, 323), (323, 325), (325, 327), (327, 329), (329, 342), (342, 344), (344, 346), (346, 348), (348, 361), (361, 363), (363, 376), (376, 389)]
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
lemma tstCore_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tstCore (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tstCore (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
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
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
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
  simpa only [tst, hcov] using tstCore_sound X hs hm hk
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
  have : Std.Symm (fun a c : L_meta_90311_aux.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
    {go : (L_meta_90311_aux.X → L_meta_90311_aux.X → Bool) → List L_meta_90311_aux.X → Bool}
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
        have : a.s = c.s := congrArg L_meta_90311_aux.X.s e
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
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_90311_aux.X → L_meta_90311_aux.X → Bool) → List L_meta_90311_aux.X → Bool,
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
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_90311_aux.X.s e))
end sound
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 64 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_9
def cutMasks : List ℕ := [0xffe7ff4ffea9ffd555ffcffeaaaffeabffaffeffe0bd555ffd57ff5ffdffd57ff5ffdffd7ff7ff7ffaaaaaaaaaaaaaaaa, 0x1096fff1ffe23ffc44512dffe2228968a25a896ffeffc444d4513914e45ffd13a14e85ffd3a17ff7ffcccccccccccccccc, 0x1ffe8951ffe83ffd051255ffe82892aa24aaffe92affd05154945925ffd64945a25ffd6897ff5a27fff0f0f0f0f0f0f0f0, 0x1ffefff524c03ffd501499ffea80a4cabff8a4ca4cffd50195157ff1a51a5157ff1a91a917ff7ff6a8ff00ff00ff00ff00, 0x1ffefff5ffeab0e00018e1ffeaaaffe031c0c70c70ffd555ffc07181c61c6157ff5ffdffc730730730ffff0000ffff0000, 0x1ffefff5ffeabffd555ffdf00000f8003e00f80f80ffd555ffd57ff5ffdffc07c01f01f007c07c07c0ffffffff00000000, 0x3ffffffffffffffffff003ffffff801fe007801801fffffff43ffd0ff43f43ffb0fec3ec3fa8fa8fa45555555555555555, 0x3fff3b4e769dd6d3bbbffee69dddfff77ffdfff7698bbbbbffeefffbfff0baefffbfff13afffc56c5a3333333333333333, 0x26d5fffe6d57d5aafafffed557d7fff5fffd6d5fff4b6fafffebfffa8b7ffebfffa937ffea55fffa590f0f0f0f0f0f0f0f, 0x25b32d9bffffd366affffeb3357ffff556cfffffff2aeaffffea92bffffffea94bffffffe953953fff00ff00ff00ff00ff, 0x238f1c7a38f57ffffffffe70f55538ffffffffffff19eaaa19fffffffffffea8c7a31e31ffffffffff0000ffff0000ffff, 0x207f03fa07f540feaaa0ffffffffffffffffffffff07eaaa07ea81fa07e07fffffffffffffffffffff00000000ffffffff]
def exclusions : List ℕ := []
def kz (Z : ℕ) : ℕ := if Z < 4096 then (List.range 12).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (cutMasks.getD i 0) else x) 0 else exclusions.getD (Z-4096) 0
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
    have : Std.Symm (fun a b : L_meta_90311_aux.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_90311_aux.X.s e)) hpb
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
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) :=
  T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)

lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {E A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp E e.1 e.2) (hb : ∀ e ∈ B, Imp E e.1 e.2) : ∀ e ∈ A ++ B, Imp E e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
lemma imp_ts {E Q : List (ℕ × ℕ)} {L : ℕ} (hE : E = [] ∨ ∃ p ∈ six, E = [p] ∧ Imp [] 0 L) (hp : pOk 0 Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (h : ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q 0 (L - 1) t p.1 p.2 = false) : Imp E 0 L :=
  imp_of hE hp hL hI (Or.inr h)
lemma one {E Q : List (ℕ × ℕ)} {K t : ℕ} (h : chk E Q 0 K t FF 1 = false) : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q 0 K t p.1 p.2 = false :=
  ⟨[(FF, 1)], ffull, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h⟩
lemma noFloor : ∀ e ∈ ([] : List (ℕ × ℕ)), Imp [] e.1 e.2 := by simp

def pins4_0 : List (ℕ × ℕ) := [(78, 1), (86, 1), (90, 1), (92, 1), (102, 1), (106, 1), (108, 1), (114, 1), (116, 1), (120, 1), (156, 1), (172, 1), (180, 1), (184, 1), (204, 1), (212, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_0_check : pins4_0.all (fun e => okE [] (pr ([] : List (ℕ × ℕ)) e.1) e) = true := by decide +kernel
lemma pins4_0_sound : ∀ e ∈ pins4_0, Imp [] e.1 e.2 := okAll pins4_0_check noFloor

def pins4_1 : List (ℕ × ℕ) := [(216, 1), (228, 1), (232, 1), (240, 1), (282, 1), (298, 1), (306, 1), (312, 1), (330, 1), (338, 1), (344, 1), (354, 1), (360, 1), (368, 1), (534, 1), (550, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_1_check : pins4_1.all (fun e => okE [] (pr ([] : List (ℕ × ℕ)) e.1) e) = true := by decide +kernel
lemma pins4_1_sound : ∀ e ∈ pins4_1, Imp [] e.1 e.2 := okAll pins4_1_check noFloor

def pins4_2 : List (ℕ × ℕ) := [(562, 1), (564, 1), (582, 1), (594, 1), (596, 1), (610, 1), (612, 1), (624, 1), (897, 1), (1038, 1), (1062, 1), (1066, 1), (1068, 1), (1094, 1), (1098, 1), (1100, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_2_check : pins4_2.all (fun e => okE [] (pr ([] : List (ℕ × ℕ)) e.1) e) = true := by decide +kernel
lemma pins4_2_sound : ∀ e ∈ pins4_2, Imp [] e.1 e.2 := okAll pins4_2_check noFloor

def pins4_3 : List (ℕ × ℕ) := [(1122, 1), (1124, 1), (1128, 1), (1409, 1), (1665, 1), (1793, 1), (1920, 1), (2062, 1), (2070, 1), (2074, 1), (2076, 1), (2118, 1), (2122, 1), (2124, 1), (2130, 1), (2132, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_3_check : pins4_3.all (fun e => okE [] (pr ([] : List (ℕ × ℕ)) e.1) e) = true := by decide +kernel
lemma pins4_3_sound : ∀ e ∈ pins4_3, Imp [] e.1 e.2 := okAll pins4_3_check noFloor

def pins4_4 : List (ℕ × ℕ) := [(2136, 1), (2433, 1), (2689, 1), (2817, 1), (2944, 1), (3201, 1), (3329, 1), (3456, 1), (3585, 1), (3712, 1), (3840, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_4_check : pins4_4.all (fun e => okE [] (pr ([] : List (ℕ × ℕ)) e.1) e) = true := by decide +kernel
lemma pins4_4_sound : ∀ e ∈ pins4_4, Imp [] e.1 e.2 := okAll pins4_4_check noFloor

def pins4 := ((pins4_0 ++ (pins4_1 ++ pins4_2)) ++ (pins4_3 ++ (pins4_4 ++ ([] : List (ℕ × ℕ)))))
lemma pins4_sound : ∀ e ∈ pins4, Imp [] e.1 e.2 := (apI (apI pins4_0_sound (apI pins4_1_sound pins4_2_sound)) (apI pins4_3_sound (apI pins4_4_sound noFloor)))

def pins3_0 : List (ℕ × ℕ) := [(14, 2), (22, 2), (26, 2), (28, 2), (38, 2), (42, 2), (44, 2), (50, 2), (52, 2), (56, 2), (70, 4), (74, 4), (76, 4), (82, 4), (84, 4), (88, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_0_check : pins3_0.all (fun e => okE [] (pr pins4 e.1) e) = true := by decide +kernel
lemma pins3_0_sound : ∀ e ∈ pins3_0, Imp [] e.1 e.2 := okAll pins3_0_check pins4_sound

def pins3_1 : List (ℕ × ℕ) := [(98, 4), (100, 4), (104, 4), (112, 4), (140, 2), (148, 2), (152, 2), (164, 2), (168, 2), (176, 2), (196, 2), (200, 2), (208, 2), (224, 2), (266, 2), (274, 2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_1_check : pins3_1.all (fun e => okE [] (pr pins4 e.1) e) = true := by decide +kernel
lemma pins3_1_sound : ∀ e ∈ pins3_1, Imp [] e.1 e.2 := okAll pins3_1_check pins4_sound

def pins3_2 : List (ℕ × ℕ) := [(280, 2), (290, 2), (296, 2), (304, 2), (322, 2), (328, 2), (336, 2), (352, 2), (385, 2), (518, 2), (530, 2), (532, 2), (546, 2), (548, 2), (560, 2), (578, 2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_2_check : pins3_2.all (fun e => okE [] (pr pins4 e.1) e) = true := by decide +kernel
lemma pins3_2_sound : ∀ e ∈ pins3_2, Imp [] e.1 e.2 := okAll pins3_2_check pins4_sound

def pins3_3 : List (ℕ × ℕ) := [(580, 2), (592, 2), (608, 2), (641, 2), (769, 2), (896, 2), (1030, 2), (1034, 2), (1036, 2), (1058, 2), (1060, 2), (1064, 2), (1090, 2), (1092, 2), (1096, 2), (1120, 2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_3_check : pins3_3.all (fun e => okE [] (pr pins4 e.1) e) = true := by decide +kernel
lemma pins3_3_sound : ∀ e ∈ pins3_3, Imp [] e.1 e.2 := okAll pins3_3_check pins4_sound

def pins3_4 : List (ℕ × ℕ) := [(1153, 2), (1281, 2), (1408, 2), (1537, 2), (1664, 2), (1792, 2), (2054, 2), (2058, 2), (2060, 2), (2066, 2), (2068, 2), (2072, 2), (2114, 2), (2116, 2), (2120, 2), (2128, 2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_4_check : pins3_4.all (fun e => okE [] (pr pins4 e.1) e) = true := by decide +kernel
lemma pins3_4_sound : ∀ e ∈ pins3_4, Imp [] e.1 e.2 := okAll pins3_4_check pins4_sound

def pins3_5 : List (ℕ × ℕ) := [(2177, 2), (2305, 2), (2432, 2), (2561, 2), (2688, 2), (2816, 2), (3073, 2), (3200, 2), (3328, 2), (3584, 2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_5_check : pins3_5.all (fun e => okE [] (pr pins4 e.1) e) = true := by decide +kernel
lemma pins3_5_sound : ∀ e ∈ pins3_5, Imp [] e.1 e.2 := okAll pins3_5_check pins4_sound

def pins3 := ((pins3_0 ++ (pins3_1 ++ pins3_2)) ++ ((pins3_3 ++ pins3_4) ++ (pins3_5 ++ pins4)))
lemma pins3_sound : ∀ e ∈ pins3, Imp [] e.1 e.2 := (apI (apI pins3_0_sound (apI pins3_1_sound pins3_2_sound)) (apI (apI pins3_3_sound pins3_4_sound) (apI pins3_5_sound pins4_sound)))

def pins2_0 : List (ℕ × ℕ) := [(6, 5), (10, 5), (12, 5), (18, 5), (20, 5), (24, 5), (34, 5), (36, 5), (40, 5), (48, 5), (66, 7), (68, 7), (72, 7), (80, 7), (96, 7), (129, 3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_0_check : pins2_0.all (fun e => okE [] (pr pins3 e.1) e) = true := by decide +kernel
lemma pins2_0_sound : ∀ e ∈ pins2_0, Imp [] e.1 e.2 := okAll pins2_0_check pins3_sound

def pins2_1 : List (ℕ × ℕ) := [(132, 3), (136, 3), (144, 3), (160, 3), (192, 3), (257, 3), (258, 3), (264, 3), (272, 3), (288, 3), (320, 3), (384, 3), (513, 3), (514, 3), (516, 3), (528, 3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_1_check : pins2_1.all (fun e => okE [] (pr pins3 e.1) e) = true := by decide +kernel
lemma pins2_1_sound : ∀ e ∈ pins2_1, Imp [] e.1 e.2 := okAll pins2_1_check pins3_sound

def pins2_2 : List (ℕ × ℕ) := [(544, 3), (576, 3), (640, 3), (768, 3), (1025, 3), (1026, 3), (1028, 3), (1032, 3), (1056, 3), (1088, 3), (1152, 3), (1280, 3), (1536, 3), (2049, 3), (2050, 3), (2052, 3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_2_check : pins2_2.all (fun e => okE [] (pr pins3 e.1) e) = true := by decide +kernel
lemma pins2_2_sound : ∀ e ∈ pins2_2, Imp [] e.1 e.2 := okAll pins2_2_check pins3_sound

def pins2_3 : List (ℕ × ℕ) := [(2056, 3), (2064, 3), (2112, 3), (2176, 3), (2304, 3), (2560, 3), (3072, 3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_3_check : pins2_3.all (fun e => okE [] (pr pins3 e.1) e) = true := by decide +kernel
lemma pins2_3_sound : ∀ e ∈ pins2_3, Imp [] e.1 e.2 := okAll pins2_3_check pins3_sound

def pins2 := ((pins2_0 ++ pins2_1) ++ (pins2_2 ++ (pins2_3 ++ pins3)))
lemma pins2_sound : ∀ e ∈ pins2, Imp [] e.1 e.2 := (apI (apI pins2_0_sound pins2_1_sound) (apI pins2_2_sound (apI pins2_3_sound pins3_sound)))

def pins1_0 : List (ℕ × ℕ) := [(1, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_0_check : pins1_0.all (fun e => okE [] (pr pins2 e.1) e) = true := by decide +kernel
lemma pins1_0_sound : ∀ e ∈ pins1_0, Imp [] e.1 e.2 := okAll pins1_0_check pins2_sound

def pins1_1 : List (ℕ × ℕ) := [(2, 8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_1_check : pins1_1.all (fun e => okE [] (pr pins2 e.1) e) = true := by decide +kernel
lemma pins1_1_sound : ∀ e ∈ pins1_1, Imp [] e.1 e.2 := okAll pins1_1_check pins2_sound

def pins1_2 : List (ℕ × ℕ) := [(4, 8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_2_check : pins1_2.all (fun e => okE [] (pr pins2 e.1) e) = true := by decide +kernel
lemma pins1_2_sound : ∀ e ∈ pins1_2, Imp [] e.1 e.2 := okAll pins1_2_check pins2_sound

def pins1_3 : List (ℕ × ℕ) := [(8, 8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_3_check : pins1_3.all (fun e => okE [] (pr pins2 e.1) e) = true := by decide +kernel
lemma pins1_3_sound : ∀ e ∈ pins1_3, Imp [] e.1 e.2 := okAll pins1_3_check pins2_sound

def pins1_4 : List (ℕ × ℕ) := [(16, 8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_4_check : pins1_4.all (fun e => okE [] (pr pins2 e.1) e) = true := by decide +kernel
lemma pins1_4_sound : ∀ e ∈ pins1_4, Imp [] e.1 e.2 := okAll pins1_4_check pins2_sound

def pins1_5 : List (ℕ × ℕ) := [(32, 8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_5_check : pins1_5.all (fun e => okE [] (pr pins2 e.1) e) = true := by decide +kernel
lemma pins1_5_sound : ∀ e ∈ pins1_5, Imp [] e.1 e.2 := okAll pins1_5_check pins2_sound

def pins1_6 : List (ℕ × ℕ) := [(64, 10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_6_check : pins1_6.all (fun e => okE [] (pr pins2 e.1) e) = true := by decide +kernel
lemma pins1_6_sound : ∀ e ∈ pins1_6, Imp [] e.1 e.2 := okAll pins1_6_check pins2_sound

def pins1_7 : List (ℕ × ℕ) := [(128, 8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_7_check : pins1_7.all (fun e => okE [] (pr pins2 e.1) e) = true := by decide +kernel
lemma pins1_7_sound : ∀ e ∈ pins1_7, Imp [] e.1 e.2 := okAll pins1_7_check pins2_sound

def pins1_8 : List (ℕ × ℕ) := [(256, 8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_8_check : pins1_8.all (fun e => okE [] (pr pins2 e.1) e) = true := by decide +kernel
lemma pins1_8_sound : ∀ e ∈ pins1_8, Imp [] e.1 e.2 := okAll pins1_8_check pins2_sound

def pins1_9 : List (ℕ × ℕ) := [(512, 8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_9_check : pins1_9.all (fun e => okE [] (pr pins2 e.1) e) = true := by decide +kernel
lemma pins1_9_sound : ∀ e ∈ pins1_9, Imp [] e.1 e.2 := okAll pins1_9_check pins2_sound

def pins1_10 : List (ℕ × ℕ) := [(1024, 8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_10_check : pins1_10.all (fun e => okE [] (pr pins2 e.1) e) = true := by decide +kernel
lemma pins1_10_sound : ∀ e ∈ pins1_10, Imp [] e.1 e.2 := okAll pins1_10_check pins2_sound

def pins1_11 : List (ℕ × ℕ) := [(2048, 8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_11_check : pins1_11.all (fun e => okE [] (pr pins2 e.1) e) = true := by decide +kernel
lemma pins1_11_sound : ∀ e ∈ pins1_11, Imp [] e.1 e.2 := okAll pins1_11_check pins2_sound

def pins1 := (((pins1_0 ++ (pins1_1 ++ pins1_2)) ++ (pins1_3 ++ (pins1_4 ++ pins1_5))) ++ ((pins1_6 ++ (pins1_7 ++ pins1_8)) ++ ((pins1_9 ++ pins1_10) ++ (pins1_11 ++ pins2))))
lemma pins1_sound : ∀ e ∈ pins1, Imp [] e.1 e.2 := (apI (apI (apI pins1_0_sound (apI pins1_1_sound pins1_2_sound)) (apI pins1_3_sound (apI pins1_4_sound pins1_5_sound))) (apI (apI pins1_6_sound (apI pins1_7_sound pins1_8_sound)) (apI (apI pins1_9_sound pins1_10_sound) (apI pins1_11_sound pins2_sound))))

def rt : List (ℕ × ℕ) := pins1.filter (fun e => decide (3 ≤ e.2))
lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := fun e he => pins1_sound e (List.mem_of_mem_filter he)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma root_p : pOk 0 rt = true := by decide +kernel

def covGuard (d : Bool) (l : ℕ) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)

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
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => covGuard (pos s) l v (tstCore (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => covGuard (pos s) l v (tstCore (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => covGuard (pos t) l v (Bool.rec (motive := fun _ => Bool) (tstCore (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1))) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => covGuard (pos t) l v (Bool.rec (motive := fun _ => Bool) (tstCore (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1))) fuel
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
    ∃ y, (∀ F : ℕ → Bool, tstCore (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tstCore (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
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
lemma gradedCov_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
    (h : covGuard (pos' t) l v b = false) : b = false := by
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
  simpa only [covGuard, hcov] using h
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
    ∀ s, t = s + 1 → nots (fun q z v => covGuard (pos' s) l v (tstCore (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => covGuard (pos' s) l v (tstCore (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => covGuard (pos s) l v (tstCore (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => covGuard (pos s) l v (tstCore (pos s) l (k - 1 - s) v (fun y =>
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
    {go : (PEqualNP.Outside.L_meta_90311_aux.X → PEqualNP.Outside.L_meta_90311_aux.X → Bool) → List PEqualNP.Outside.L_meta_90311_aux.X → Bool}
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
        have : a.s = c.s := congrArg PEqualNP.Outside.L_meta_90311_aux.X.s e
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
    have hf1 := gradedCov_ok X hst1 hl1 hf1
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
    have hf1 := gradedCov_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := gradedCov_ok X hst2 hl1 hf3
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
    change covGuard (pos t) l v _ = false at h
    rw [pos_eq] at h
    replace h := gradedCov_ok X hs hm.1 h
    change (Bool.rec (motive := fun _ => Bool) (tstCore (pos' t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR] at h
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
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (PEqualNP.Outside.L_meta_90311_aux.X → PEqualNP.Outside.L_meta_90311_aux.X → Bool) → List PEqualNP.Outside.L_meta_90311_aux.X → Bool,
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
    change covGuard (pos t) l v _ = false at h
    rw [pos_eq] at h
    replace h := gradedCov_ok X hs hl h
    change (Bool.rec (motive := fun _ => Bool) (tstCore (pos' t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR] at h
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
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg PEqualNP.Outside.L_meta_90311_aux.X.s e))
end sound
noncomputable section
end
noncomputable section
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tstCore (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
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
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tstCore (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tstCore (pos t) l (k + 1 - t) v (fun y =>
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
    have : Std.Symm (fun a b : PEqualNP.Outside.L_meta_90311_aux.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg PEqualNP.Outside.L_meta_90311_aux.X.s e)) hpb
end sound
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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


namespace Sign1

def empty : List (ℕ × ℕ) := []

lemma emptySound : ∀ e ∈ empty, HasGrade 1 (gradedRow 1 e) := by simp [empty]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_0_grade_check : pins4_0.all (gradeTest 1 empty) = true := by decide +kernel

lemma pins4_0_grade_sound : ∀ e ∈ pins4_0, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins4_0_sound emptySound pins4_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_1_grade_check : pins4_1.all (gradeTest 1 empty) = true := by decide +kernel

lemma pins4_1_grade_sound : ∀ e ∈ pins4_1, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins4_1_sound emptySound pins4_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_2_grade_check : pins4_2.all (gradeTest 1 empty) = true := by decide +kernel

lemma pins4_2_grade_sound : ∀ e ∈ pins4_2, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins4_2_sound emptySound pins4_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_3_grade_check : pins4_3.all (gradeTest 1 empty) = true := by decide +kernel

lemma pins4_3_grade_sound : ∀ e ∈ pins4_3, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins4_3_sound emptySound pins4_3_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_4_grade_check : pins4_4.all (gradeTest 1 empty) = true := by decide +kernel

lemma pins4_4_grade_sound : ∀ e ∈ pins4_4, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins4_4_sound emptySound pins4_4_grade_check

def bank4 := ((empty ++ (pins4_0 ++ pins4_1)) ++ (pins4_2 ++ (pins4_3 ++ pins4_4)))

lemma bank4_sound : ∀ e ∈ bank4, HasGrade 1 (gradedRow 1 e) :=
  (joinGrades (joinGrades emptySound (joinGrades pins4_0_grade_sound pins4_1_grade_sound)) (joinGrades pins4_2_grade_sound (joinGrades pins4_3_grade_sound pins4_4_grade_sound)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_0_grade_check : pins3_0.all (gradeTest 1 bank4) = true := by decide +kernel

lemma pins3_0_grade_sound : ∀ e ∈ pins3_0, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins3_0_sound bank4_sound pins3_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_1_grade_check : pins3_1.all (gradeTest 1 bank4) = true := by decide +kernel

lemma pins3_1_grade_sound : ∀ e ∈ pins3_1, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins3_1_sound bank4_sound pins3_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_2_grade_check : pins3_2.all (gradeTest 1 bank4) = true := by decide +kernel

lemma pins3_2_grade_sound : ∀ e ∈ pins3_2, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins3_2_sound bank4_sound pins3_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_3_grade_check : pins3_3.all (gradeTest 1 bank4) = true := by decide +kernel

lemma pins3_3_grade_sound : ∀ e ∈ pins3_3, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins3_3_sound bank4_sound pins3_3_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_4_grade_check : pins3_4.all (gradeTest 1 bank4) = true := by decide +kernel

lemma pins3_4_grade_sound : ∀ e ∈ pins3_4, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins3_4_sound bank4_sound pins3_4_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_5_grade_check : pins3_5.all (gradeTest 1 bank4) = true := by decide +kernel

lemma pins3_5_grade_sound : ∀ e ∈ pins3_5, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins3_5_sound bank4_sound pins3_5_grade_check

def bank3 := ((bank4 ++ (pins3_0 ++ pins3_1)) ++ ((pins3_2 ++ pins3_3) ++ (pins3_4 ++ pins3_5)))

lemma bank3_sound : ∀ e ∈ bank3, HasGrade 1 (gradedRow 1 e) :=
  (joinGrades (joinGrades bank4_sound (joinGrades pins3_0_grade_sound pins3_1_grade_sound)) (joinGrades (joinGrades pins3_2_grade_sound pins3_3_grade_sound) (joinGrades pins3_4_grade_sound pins3_5_grade_sound)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_0_grade_check : pins2_0.all (gradeTest 1 bank3) = true := by decide +kernel

lemma pins2_0_grade_sound : ∀ e ∈ pins2_0, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins2_0_sound bank3_sound pins2_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_1_grade_check : pins2_1.all (gradeTest 1 bank3) = true := by decide +kernel

lemma pins2_1_grade_sound : ∀ e ∈ pins2_1, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins2_1_sound bank3_sound pins2_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_2_grade_check : pins2_2.all (gradeTest 1 bank3) = true := by decide +kernel

lemma pins2_2_grade_sound : ∀ e ∈ pins2_2, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins2_2_sound bank3_sound pins2_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_3_grade_check : pins2_3.all (gradeTest 1 bank3) = true := by decide +kernel

lemma pins2_3_grade_sound : ∀ e ∈ pins2_3, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins2_3_sound bank3_sound pins2_3_grade_check

def bank2 := ((bank3 ++ pins2_0) ++ (pins2_1 ++ (pins2_2 ++ pins2_3)))

lemma bank2_sound : ∀ e ∈ bank2, HasGrade 1 (gradedRow 1 e) :=
  (joinGrades (joinGrades bank3_sound pins2_0_grade_sound) (joinGrades pins2_1_grade_sound (joinGrades pins2_2_grade_sound pins2_3_grade_sound)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_0_grade_check : pins1_0.all (gradeTest 1 bank2) = true := by decide +kernel

lemma pins1_0_grade_sound : ∀ e ∈ pins1_0, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins1_0_sound bank2_sound pins1_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_1_grade_check : pins1_1.all (gradeTest 1 bank2) = true := by decide +kernel

lemma pins1_1_grade_sound : ∀ e ∈ pins1_1, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins1_1_sound bank2_sound pins1_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_2_grade_check : pins1_2.all (gradeTest 1 bank2) = true := by decide +kernel

lemma pins1_2_grade_sound : ∀ e ∈ pins1_2, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins1_2_sound bank2_sound pins1_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_3_grade_check : pins1_3.all (gradeTest 1 bank2) = true := by decide +kernel

lemma pins1_3_grade_sound : ∀ e ∈ pins1_3, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins1_3_sound bank2_sound pins1_3_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_4_grade_check : pins1_4.all (gradeTest 1 bank2) = true := by decide +kernel

lemma pins1_4_grade_sound : ∀ e ∈ pins1_4, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins1_4_sound bank2_sound pins1_4_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_5_grade_check : pins1_5.all (gradeTest 1 bank2) = true := by decide +kernel

lemma pins1_5_grade_sound : ∀ e ∈ pins1_5, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins1_5_sound bank2_sound pins1_5_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_6_grade_check : pins1_6.all (gradeTest 1 bank2) = true := by decide +kernel

lemma pins1_6_grade_sound : ∀ e ∈ pins1_6, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins1_6_sound bank2_sound pins1_6_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_7_grade_check : pins1_7.all (gradeTest 1 bank2) = true := by decide +kernel

lemma pins1_7_grade_sound : ∀ e ∈ pins1_7, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins1_7_sound bank2_sound pins1_7_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_8_grade_check : pins1_8.all (gradeTest 1 bank2) = true := by decide +kernel

lemma pins1_8_grade_sound : ∀ e ∈ pins1_8, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins1_8_sound bank2_sound pins1_8_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_9_grade_check : pins1_9.all (gradeTest 1 bank2) = true := by decide +kernel

lemma pins1_9_grade_sound : ∀ e ∈ pins1_9, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins1_9_sound bank2_sound pins1_9_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_10_grade_check : pins1_10.all (gradeTest 1 bank2) = true := by decide +kernel

lemma pins1_10_grade_sound : ∀ e ∈ pins1_10, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins1_10_sound bank2_sound pins1_10_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_11_grade_check : pins1_11.all (gradeTest 1 bank2) = true := by decide +kernel

lemma pins1_11_grade_sound : ∀ e ∈ pins1_11, HasGrade 1 (gradedRow 1 e) :=
  addGrades pins1_11_sound bank2_sound pins1_11_grade_check

def bank1 := (((bank2 ++ (pins1_0 ++ pins1_1)) ++ (pins1_2 ++ (pins1_3 ++ pins1_4))) ++ ((pins1_5 ++ (pins1_6 ++ pins1_7)) ++ ((pins1_8 ++ pins1_9) ++ (pins1_10 ++ pins1_11))))

lemma bank1_sound : ∀ e ∈ bank1, HasGrade 1 (gradedRow 1 e) :=
  (joinGrades (joinGrades (joinGrades bank2_sound (joinGrades pins1_0_grade_sound pins1_1_grade_sound)) (joinGrades pins1_2_grade_sound (joinGrades pins1_3_grade_sound pins1_4_grade_sound))) (joinGrades (joinGrades pins1_5_grade_sound (joinGrades pins1_6_grade_sound pins1_7_grade_sound)) (joinGrades (joinGrades pins1_8_grade_sound pins1_9_grade_sound) (joinGrades pins1_10_grade_sound pins1_11_grade_sound))))

def bounds : List (ℕ × ℕ) := (bank1.map (gradedRow 1)).filter (fun e => decide (4 ≤ e.2))

lemma sound : ∀ e ∈ bounds, HasGrade 1 e := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter he)
  exact bank1_sound a ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma goodBounds : pOk 0 bounds = true := by decide +kernel

end Sign1

namespace Sign2

def empty : List (ℕ × ℕ) := []

lemma emptySound : ∀ e ∈ empty, HasGrade 2 (gradedRow 2 e) := by simp [empty]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_0_grade_check : pins4_0.all (gradeTest 2 empty) = true := by decide +kernel

lemma pins4_0_grade_sound : ∀ e ∈ pins4_0, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins4_0_sound emptySound pins4_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_1_grade_check : pins4_1.all (gradeTest 2 empty) = true := by decide +kernel

lemma pins4_1_grade_sound : ∀ e ∈ pins4_1, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins4_1_sound emptySound pins4_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_2_grade_check : pins4_2.all (gradeTest 2 empty) = true := by decide +kernel

lemma pins4_2_grade_sound : ∀ e ∈ pins4_2, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins4_2_sound emptySound pins4_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_3_grade_check : pins4_3.all (gradeTest 2 empty) = true := by decide +kernel

lemma pins4_3_grade_sound : ∀ e ∈ pins4_3, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins4_3_sound emptySound pins4_3_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_4_grade_check : pins4_4.all (gradeTest 2 empty) = true := by decide +kernel

lemma pins4_4_grade_sound : ∀ e ∈ pins4_4, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins4_4_sound emptySound pins4_4_grade_check

def bank4 := ((empty ++ (pins4_0 ++ pins4_1)) ++ (pins4_2 ++ (pins4_3 ++ pins4_4)))

lemma bank4_sound : ∀ e ∈ bank4, HasGrade 2 (gradedRow 2 e) :=
  (joinGrades (joinGrades emptySound (joinGrades pins4_0_grade_sound pins4_1_grade_sound)) (joinGrades pins4_2_grade_sound (joinGrades pins4_3_grade_sound pins4_4_grade_sound)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_0_grade_check : pins3_0.all (gradeTest 2 bank4) = true := by decide +kernel

lemma pins3_0_grade_sound : ∀ e ∈ pins3_0, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins3_0_sound bank4_sound pins3_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_1_grade_check : pins3_1.all (gradeTest 2 bank4) = true := by decide +kernel

lemma pins3_1_grade_sound : ∀ e ∈ pins3_1, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins3_1_sound bank4_sound pins3_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_2_grade_check : pins3_2.all (gradeTest 2 bank4) = true := by decide +kernel

lemma pins3_2_grade_sound : ∀ e ∈ pins3_2, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins3_2_sound bank4_sound pins3_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_3_grade_check : pins3_3.all (gradeTest 2 bank4) = true := by decide +kernel

lemma pins3_3_grade_sound : ∀ e ∈ pins3_3, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins3_3_sound bank4_sound pins3_3_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_4_grade_check : pins3_4.all (gradeTest 2 bank4) = true := by decide +kernel

lemma pins3_4_grade_sound : ∀ e ∈ pins3_4, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins3_4_sound bank4_sound pins3_4_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_5_grade_check : pins3_5.all (gradeTest 2 bank4) = true := by decide +kernel

lemma pins3_5_grade_sound : ∀ e ∈ pins3_5, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins3_5_sound bank4_sound pins3_5_grade_check

def bank3 := ((bank4 ++ (pins3_0 ++ pins3_1)) ++ ((pins3_2 ++ pins3_3) ++ (pins3_4 ++ pins3_5)))

lemma bank3_sound : ∀ e ∈ bank3, HasGrade 2 (gradedRow 2 e) :=
  (joinGrades (joinGrades bank4_sound (joinGrades pins3_0_grade_sound pins3_1_grade_sound)) (joinGrades (joinGrades pins3_2_grade_sound pins3_3_grade_sound) (joinGrades pins3_4_grade_sound pins3_5_grade_sound)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_0_grade_check : pins2_0.all (gradeTest 2 bank3) = true := by decide +kernel

lemma pins2_0_grade_sound : ∀ e ∈ pins2_0, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins2_0_sound bank3_sound pins2_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_1_grade_check : pins2_1.all (gradeTest 2 bank3) = true := by decide +kernel

lemma pins2_1_grade_sound : ∀ e ∈ pins2_1, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins2_1_sound bank3_sound pins2_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_2_grade_check : pins2_2.all (gradeTest 2 bank3) = true := by decide +kernel

lemma pins2_2_grade_sound : ∀ e ∈ pins2_2, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins2_2_sound bank3_sound pins2_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_3_grade_check : pins2_3.all (gradeTest 2 bank3) = true := by decide +kernel

lemma pins2_3_grade_sound : ∀ e ∈ pins2_3, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins2_3_sound bank3_sound pins2_3_grade_check

def bank2 := ((bank3 ++ pins2_0) ++ (pins2_1 ++ (pins2_2 ++ pins2_3)))

lemma bank2_sound : ∀ e ∈ bank2, HasGrade 2 (gradedRow 2 e) :=
  (joinGrades (joinGrades bank3_sound pins2_0_grade_sound) (joinGrades pins2_1_grade_sound (joinGrades pins2_2_grade_sound pins2_3_grade_sound)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_0_grade_check : pins1_0.all (gradeTest 2 bank2) = true := by decide +kernel

lemma pins1_0_grade_sound : ∀ e ∈ pins1_0, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins1_0_sound bank2_sound pins1_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_1_grade_check : pins1_1.all (gradeTest 2 bank2) = true := by decide +kernel

lemma pins1_1_grade_sound : ∀ e ∈ pins1_1, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins1_1_sound bank2_sound pins1_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_2_grade_check : pins1_2.all (gradeTest 2 bank2) = true := by decide +kernel

lemma pins1_2_grade_sound : ∀ e ∈ pins1_2, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins1_2_sound bank2_sound pins1_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_3_grade_check : pins1_3.all (gradeTest 2 bank2) = true := by decide +kernel

lemma pins1_3_grade_sound : ∀ e ∈ pins1_3, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins1_3_sound bank2_sound pins1_3_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_4_grade_check : pins1_4.all (gradeTest 2 bank2) = true := by decide +kernel

lemma pins1_4_grade_sound : ∀ e ∈ pins1_4, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins1_4_sound bank2_sound pins1_4_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_5_grade_check : pins1_5.all (gradeTest 2 bank2) = true := by decide +kernel

lemma pins1_5_grade_sound : ∀ e ∈ pins1_5, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins1_5_sound bank2_sound pins1_5_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_6_grade_check : pins1_6.all (gradeTest 2 bank2) = true := by decide +kernel

lemma pins1_6_grade_sound : ∀ e ∈ pins1_6, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins1_6_sound bank2_sound pins1_6_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_7_grade_check : pins1_7.all (gradeTest 2 bank2) = true := by decide +kernel

lemma pins1_7_grade_sound : ∀ e ∈ pins1_7, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins1_7_sound bank2_sound pins1_7_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_8_grade_check : pins1_8.all (gradeTest 2 bank2) = true := by decide +kernel

lemma pins1_8_grade_sound : ∀ e ∈ pins1_8, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins1_8_sound bank2_sound pins1_8_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_9_grade_check : pins1_9.all (gradeTest 2 bank2) = true := by decide +kernel

lemma pins1_9_grade_sound : ∀ e ∈ pins1_9, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins1_9_sound bank2_sound pins1_9_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_10_grade_check : pins1_10.all (gradeTest 2 bank2) = true := by decide +kernel

lemma pins1_10_grade_sound : ∀ e ∈ pins1_10, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins1_10_sound bank2_sound pins1_10_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_11_grade_check : pins1_11.all (gradeTest 2 bank2) = true := by decide +kernel

lemma pins1_11_grade_sound : ∀ e ∈ pins1_11, HasGrade 2 (gradedRow 2 e) :=
  addGrades pins1_11_sound bank2_sound pins1_11_grade_check

def bank1 := (((bank2 ++ (pins1_0 ++ pins1_1)) ++ (pins1_2 ++ (pins1_3 ++ pins1_4))) ++ ((pins1_5 ++ (pins1_6 ++ pins1_7)) ++ ((pins1_8 ++ pins1_9) ++ (pins1_10 ++ pins1_11))))

lemma bank1_sound : ∀ e ∈ bank1, HasGrade 2 (gradedRow 2 e) :=
  (joinGrades (joinGrades (joinGrades bank2_sound (joinGrades pins1_0_grade_sound pins1_1_grade_sound)) (joinGrades pins1_2_grade_sound (joinGrades pins1_3_grade_sound pins1_4_grade_sound))) (joinGrades (joinGrades pins1_5_grade_sound (joinGrades pins1_6_grade_sound pins1_7_grade_sound)) (joinGrades (joinGrades pins1_8_grade_sound pins1_9_grade_sound) (joinGrades pins1_10_grade_sound pins1_11_grade_sound))))

def bounds : List (ℕ × ℕ) := (bank1.map (gradedRow 2)).filter (fun e => decide (4 ≤ e.2))

lemma sound : ∀ e ∈ bounds, HasGrade 2 e := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter he)
  exact bank1_sound a ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma goodBounds : pOk 0 bounds = true := by decide +kernel

end Sign2

namespace Sign3

def empty : List (ℕ × ℕ) := []

lemma emptySound : ∀ e ∈ empty, HasGrade 3 (gradedRow 3 e) := by simp [empty]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_0_grade_check : pins4_0.all (gradeTest 3 empty) = true := by decide +kernel

lemma pins4_0_grade_sound : ∀ e ∈ pins4_0, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins4_0_sound emptySound pins4_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_1_grade_check : pins4_1.all (gradeTest 3 empty) = true := by decide +kernel

lemma pins4_1_grade_sound : ∀ e ∈ pins4_1, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins4_1_sound emptySound pins4_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_2_grade_check : pins4_2.all (gradeTest 3 empty) = true := by decide +kernel

lemma pins4_2_grade_sound : ∀ e ∈ pins4_2, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins4_2_sound emptySound pins4_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_3_grade_check : pins4_3.all (gradeTest 3 empty) = true := by decide +kernel

lemma pins4_3_grade_sound : ∀ e ∈ pins4_3, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins4_3_sound emptySound pins4_3_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_4_grade_check : pins4_4.all (gradeTest 3 empty) = true := by decide +kernel

lemma pins4_4_grade_sound : ∀ e ∈ pins4_4, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins4_4_sound emptySound pins4_4_grade_check

def bank4 := ((empty ++ (pins4_0 ++ pins4_1)) ++ (pins4_2 ++ (pins4_3 ++ pins4_4)))

lemma bank4_sound : ∀ e ∈ bank4, HasGrade 3 (gradedRow 3 e) :=
  (joinGrades (joinGrades emptySound (joinGrades pins4_0_grade_sound pins4_1_grade_sound)) (joinGrades pins4_2_grade_sound (joinGrades pins4_3_grade_sound pins4_4_grade_sound)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_0_grade_check : pins3_0.all (gradeTest 3 bank4) = true := by decide +kernel

lemma pins3_0_grade_sound : ∀ e ∈ pins3_0, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins3_0_sound bank4_sound pins3_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_1_grade_check : pins3_1.all (gradeTest 3 bank4) = true := by decide +kernel

lemma pins3_1_grade_sound : ∀ e ∈ pins3_1, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins3_1_sound bank4_sound pins3_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_2_grade_check : pins3_2.all (gradeTest 3 bank4) = true := by decide +kernel

lemma pins3_2_grade_sound : ∀ e ∈ pins3_2, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins3_2_sound bank4_sound pins3_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_3_grade_check : pins3_3.all (gradeTest 3 bank4) = true := by decide +kernel

lemma pins3_3_grade_sound : ∀ e ∈ pins3_3, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins3_3_sound bank4_sound pins3_3_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_4_grade_check : pins3_4.all (gradeTest 3 bank4) = true := by decide +kernel

lemma pins3_4_grade_sound : ∀ e ∈ pins3_4, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins3_4_sound bank4_sound pins3_4_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_5_grade_check : pins3_5.all (gradeTest 3 bank4) = true := by decide +kernel

lemma pins3_5_grade_sound : ∀ e ∈ pins3_5, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins3_5_sound bank4_sound pins3_5_grade_check

def bank3 := ((bank4 ++ (pins3_0 ++ pins3_1)) ++ ((pins3_2 ++ pins3_3) ++ (pins3_4 ++ pins3_5)))

lemma bank3_sound : ∀ e ∈ bank3, HasGrade 3 (gradedRow 3 e) :=
  (joinGrades (joinGrades bank4_sound (joinGrades pins3_0_grade_sound pins3_1_grade_sound)) (joinGrades (joinGrades pins3_2_grade_sound pins3_3_grade_sound) (joinGrades pins3_4_grade_sound pins3_5_grade_sound)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_0_grade_check : pins2_0.all (gradeTest 3 bank3) = true := by decide +kernel

lemma pins2_0_grade_sound : ∀ e ∈ pins2_0, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins2_0_sound bank3_sound pins2_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_1_grade_check : pins2_1.all (gradeTest 3 bank3) = true := by decide +kernel

lemma pins2_1_grade_sound : ∀ e ∈ pins2_1, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins2_1_sound bank3_sound pins2_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_2_grade_check : pins2_2.all (gradeTest 3 bank3) = true := by decide +kernel

lemma pins2_2_grade_sound : ∀ e ∈ pins2_2, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins2_2_sound bank3_sound pins2_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_3_grade_check : pins2_3.all (gradeTest 3 bank3) = true := by decide +kernel

lemma pins2_3_grade_sound : ∀ e ∈ pins2_3, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins2_3_sound bank3_sound pins2_3_grade_check

def bank2 := ((bank3 ++ pins2_0) ++ (pins2_1 ++ (pins2_2 ++ pins2_3)))

lemma bank2_sound : ∀ e ∈ bank2, HasGrade 3 (gradedRow 3 e) :=
  (joinGrades (joinGrades bank3_sound pins2_0_grade_sound) (joinGrades pins2_1_grade_sound (joinGrades pins2_2_grade_sound pins2_3_grade_sound)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_0_grade_check : pins1_0.all (gradeTest 3 bank2) = true := by decide +kernel

lemma pins1_0_grade_sound : ∀ e ∈ pins1_0, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins1_0_sound bank2_sound pins1_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_1_grade_check : pins1_1.all (gradeTest 3 bank2) = true := by decide +kernel

lemma pins1_1_grade_sound : ∀ e ∈ pins1_1, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins1_1_sound bank2_sound pins1_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_2_grade_check : pins1_2.all (gradeTest 3 bank2) = true := by decide +kernel

lemma pins1_2_grade_sound : ∀ e ∈ pins1_2, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins1_2_sound bank2_sound pins1_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_3_grade_check : pins1_3.all (gradeTest 3 bank2) = true := by decide +kernel

lemma pins1_3_grade_sound : ∀ e ∈ pins1_3, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins1_3_sound bank2_sound pins1_3_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_4_grade_check : pins1_4.all (gradeTest 3 bank2) = true := by decide +kernel

lemma pins1_4_grade_sound : ∀ e ∈ pins1_4, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins1_4_sound bank2_sound pins1_4_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_5_grade_check : pins1_5.all (gradeTest 3 bank2) = true := by decide +kernel

lemma pins1_5_grade_sound : ∀ e ∈ pins1_5, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins1_5_sound bank2_sound pins1_5_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_6_grade_check : pins1_6.all (gradeTest 3 bank2) = true := by decide +kernel

lemma pins1_6_grade_sound : ∀ e ∈ pins1_6, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins1_6_sound bank2_sound pins1_6_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_7_grade_check : pins1_7.all (gradeTest 3 bank2) = true := by decide +kernel

lemma pins1_7_grade_sound : ∀ e ∈ pins1_7, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins1_7_sound bank2_sound pins1_7_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_8_grade_check : pins1_8.all (gradeTest 3 bank2) = true := by decide +kernel

lemma pins1_8_grade_sound : ∀ e ∈ pins1_8, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins1_8_sound bank2_sound pins1_8_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_9_grade_check : pins1_9.all (gradeTest 3 bank2) = true := by decide +kernel

lemma pins1_9_grade_sound : ∀ e ∈ pins1_9, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins1_9_sound bank2_sound pins1_9_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_10_grade_check : pins1_10.all (gradeTest 3 bank2) = true := by decide +kernel

lemma pins1_10_grade_sound : ∀ e ∈ pins1_10, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins1_10_sound bank2_sound pins1_10_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_11_grade_check : pins1_11.all (gradeTest 3 bank2) = true := by decide +kernel

lemma pins1_11_grade_sound : ∀ e ∈ pins1_11, HasGrade 3 (gradedRow 3 e) :=
  addGrades pins1_11_sound bank2_sound pins1_11_grade_check

def bank1 := (((bank2 ++ (pins1_0 ++ pins1_1)) ++ (pins1_2 ++ (pins1_3 ++ pins1_4))) ++ ((pins1_5 ++ (pins1_6 ++ pins1_7)) ++ ((pins1_8 ++ pins1_9) ++ (pins1_10 ++ pins1_11))))

lemma bank1_sound : ∀ e ∈ bank1, HasGrade 3 (gradedRow 3 e) :=
  (joinGrades (joinGrades (joinGrades bank2_sound (joinGrades pins1_0_grade_sound pins1_1_grade_sound)) (joinGrades pins1_2_grade_sound (joinGrades pins1_3_grade_sound pins1_4_grade_sound))) (joinGrades (joinGrades pins1_5_grade_sound (joinGrades pins1_6_grade_sound pins1_7_grade_sound)) (joinGrades (joinGrades pins1_8_grade_sound pins1_9_grade_sound) (joinGrades pins1_10_grade_sound pins1_11_grade_sound))))

def bounds : List (ℕ × ℕ) := (bank1.map (gradedRow 3)).filter (fun e => decide (4 ≤ e.2))

lemma sound : ∀ e ∈ bounds, HasGrade 3 e := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter he)
  exact bank1_sound a ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma goodBounds : pOk 0 bounds = true := by decide +kernel

end Sign3

noncomputable def firstSelected (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat)
    (arm : W → List W → Nat → Nat) (v : List W) (y : Nat) (a : W) : Bool :=
  prd t (fun s => BinarySearch.nots (fun q initial v => child (fun z v => covGuard (pos s) l v (tstCore (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => BinarySearch.nots (fun q' z v => covGuard (pos s) l v (tstCore (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q))))) g (fun h => h v) (arm a v initial))
      m g (Nat.sub (Nat.sub k s) y) v.length z 0 v [a])

noncomputable def armBudget (Q : List (ℕ × ℕ)) (t : ℕ) (a : W) (v : List W) : ℕ :=
  (pL (Q.map fun e => 16 + (13-t-e.2)) - a.c) - sumc v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma armBudget_valid {Q : List (ℕ × ℕ)} {t z d : ℕ} {S S' : Finset ℕ} {v : List W} {a : W}
    (X : Ctx (PZ Q) (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (tz 0))
    (strong : ∀ e ∈ Q, HasGrade (t-1) (e.1, e.2+1))
    (weak : ∀ e ∈ Q, HasGrade t e)
    (spare : ∀ e ∈ Q, e.2+1 ≤ 13-t)
    (ht : 1 ≤ t) (stock : (S : Set ℕ) ⊆ WZ [] 0)
    (wa : WOk (PZ Q) a) (step : Un (mz 0) a.s S S')
    (state : BinarySearch.StOk (PZ Q) (tz 0) (lz 0) 12 (t-1) z v S')
    (hd : d ≤ 12) (min : Min (RZ [] 0) (mz 0) (tz 0) d (t-1) S') :
    BinarySearch.StOk (PZ Q) (tz 0) (lz 0) 12 (t-1) (armBudget Q t a v) v S' := by
  let b := fun j => 13-t-(Q.getD j (0,13-t)).2-fl a j
  have length : (PZ Q).length = Q.length := by simp [PZ]
  have hget : ∀ j < (PZ Q).length,
      (PZ Q).getD j 0 = mz (Q.getD j (0,13-t)).1 ∧ (Q.getD j (0,13-t)) ∈ Q := by
    intro j hj
    rw [length] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have hcl : BinarySearch.Cl (PZ Q) (tz 0) 12 (t-1) b S' := by
    intro j hj q u hu hq hs
    let e := Q.getD j (0,13-t)
    obtain ⟨he, heQ⟩ := hget j hj
    change (PZ Q).getD j 0 = mz e.1 at he
    have bound := (X.hP j hj).1
    rw [he] at bound hs
    have sub := C_mono (m := mz e.1) (Im_WZ bound stock)
    have emem : e ∈ Q := heQ
    have allowed := spare e emem
    change q + (13-t-e.2-fl a j) + (t-1) < 12 + u at hq
    by_cases bit : a.c.testBit (5*j) = true
    · have hc := wa.cst hj bit
      rw [he] at hc
      have eq : fl a j = 1 := by simp [fl, bit]
      rw [eq] at hq
      have after := step.stepKill bound hc hs
      rw [tz_sub bound] at after
      exact strong e emem q u hu (by omega) (after.widen sub)
    · have eq : fl a j = 0 := by simp [fl, Bool.eq_false_iff.mpr bit]
      rw [eq] at hq
      have after := step.stepIm bound hs
      rw [tz_sub bound] at after
      exact weak e emem (q+1) (u+1) (by omega) (by omega) (after.widen sub)
  have counts := BinarySearch.cnt_le X state.rep state.wok hcl min hd
  refine ⟨state.rep,state.wok,state.good,b,fun j _ => by dsimp [b]; omega,hcl,?_⟩
  unfold armBudget
  rw [pk16 Q (13-t), fl_pk wa, pk_sub, sumc_eq state.wok, pk_sub]
  · apply pk_congr
    intro j hj
    have allowed := spare _ (hget j hj).2
    have flag := fl_le a j
    dsimp [b]
    omega
  · intro j hj
    have known := counts j hj
    have flag := fl_le a j
    dsimp [b] at known
    omega
  · intro j hj
    have flag := fl_le a j
    omega

noncomputable def rootArm (Q : List (ℕ × ℕ)) (t : ℕ) (a : W) (v : List W) (z : ℕ) : ℕ :=
  if 2 ≤ t then armBudget Q t a v else z

noncomputable def negationBranch (Q : List (ℕ × ℕ)) (t : ℕ) (a : W) : Bool :=
  let v := avl (PZ Q) (mz 0) (rawL [])
  let g := pL (Q.map fun _ => 16)
  let z := pL (Q.map fun e => 16 + (13-t-e.2)) - sumc v
  firstSelected (BinarySearch.look (lz 0) (mz 0) g 13) (lz 0) (mz 0) g 13 t z (rootArm Q t) v 0 a


namespace BinarySearch
section
variable {R : ℕ → ℕ} {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma knownUnary (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z k' input : ℕ} {v : List W} {S : Finset ℕ}
    (hs : StOk P T l k t z v S) (hcod : Cod R v) (hk : k' ≤ k) (hm : Min R m T k' t S)
    (arm : W → List W → ℕ → ℕ)
    (selected : ∀ w ∈ v, w.s = input →
      firstSelected F l m g k t z arm v 0 w = false)
    (tighten : ∀ {kk tt zo : ℕ} {w : W} {U : Finset ℕ} {rs : List W},
      kk+1 = k → tt+1 = t → w ∈ v → Un m w.s S U →
      StOk P T l kk tt zo rs U → ∀ d ≤ kk, Min R m T d tt U →
      StOk P T l kk tt (arm w rs zo) rs U)
    (move :
      (∃ k0 t0 d c S1 S2, k'=k0+2 ∧ t=t0+1 ∧ Un m input S S1 ∧
        Bi R d (input ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
      (∃ k0 t0 a' d S1 S2 S3, k'=k0+3 ∧ t=t0+2 ∧ Un m input S S1 ∧ a' ≠ input ^^^ m ∧
        Un m a' S1 S2 ∧ Bi R d (input ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3)) : False := by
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
  rcases move with ⟨k0,t0,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
    ⟨k0,t0,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := selected wa hwa rfl
    simp only [firstSelected,prd,pos_eq,bR] at h2
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 (Or.inl rfl)) hu hl1 hwa (by omega) (by simp) h2
    have hm1 := hu.min hl1 hm.2
    have hst1 := tighten rfl rfl hwa hu hst1 _ (by omega) hm1
    have hf1 := child_sound X (fun h => rfl) hst1 hm1 (by omega) hf1
    have hf1 := gradedCov_ok X hst1 hl1 hf1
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
    have h2 := selected wa hwa rfl
    simp only [firstSelected,prd,pos_eq,bR] at h2
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 (Or.inl rfl)) hu hl2 hwa (by omega) (by simp) h2
    have hm1 := hu.min hl2 hm.2
    have hst1 := tighten rfl rfl hwa hu hst1 _ (by omega) hm1
    have hf1 := child_sound X (fun h => rfl) hst1 hm1 (by omega) hf1
    have hf1 := gradedCov_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := gradedCov_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
end
end BinarySearch

namespace BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma withRootState {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 16) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (finish : ∀ (v : List W) (g z : ℕ) (X : Ctx (PZ Q) (lz Z) (mz Z) g (tz Z)),
      v = (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) →
      g = pL (Q.map fun _ => 16) →
      z = pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v →
      StOk (PZ Q) (tz Z) (lz Z) (L-1) t z v S → (∀ w ∈ v, w.r = RZ [] Z w.s) →
      (∀ H ph, chk [] Q Z (L-1) t H ph = false → topC (lz Z) (mz Z) g (L-1) H ph (L-1) t z v = false) →
      (∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x | RZ [] Z x ≠ 0} ∪ (S : Set ℕ)))) → False) : False := by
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
  refine finish v _ _ X hv rfl rfl hst hcod ?_ ?_
  · intro H ph h2
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) H ph (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  ·
    intro q hq hs
    rw [RZ_set] at hs
    refine lower q hq (hs.mono le_rfl ?_)
    rintro x ((hx | hx) | hx)
    · exact Or.inl hx
    · exact Or.inl (hSW hx)
    · exact Or.inr hx

section
variable {R : ℕ → ℕ} {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma knownBinary (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k0 a b : ℕ} {d : Bool} {S1 : Finset ℕ} (hk : k0+1 ≤ k)
    (ha : R a ≠ 0) (hb' : R b ≠ 0) (hb : Bi Z0 d a b S S1) (hl1 : Live Z0 m T k0 t S1)
    (hmW : ∀ q < k0+1, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T (k0+1) t S))
    (h1 : ∀ wa ∈ v, ∀ wc ∈ v, wa.s = a → wc.s = b → wa.s ≠ wc.s → wa.r ≠ 0 → wc.r ≠ 0 → ∃ go : (PEqualNP.Outside.L_meta_90311_aux.X → PEqualNP.Outside.L_meta_90311_aux.X → Bool) → List PEqualNP.Outside.L_meta_90311_aux.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) wa) (mkx (pos' t) l (wst (pos' t) l v) wc) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) wc) (mkx (pos' t) l (wst (pos' t) l v) wa) = false) : False := by
  have hmin : Min Z0 m T (k0+1) t S := ⟨hb.live hl1, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb rfl rfl hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma selectedTop (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b)
    {K H k t z : ℕ} {v : List W} {S S1 : Finset ℕ} {k0 a b : ℕ} {d : Bool}
    (hp : topC l m g K H 0 k t z v = false)
    (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    (hk : k0+1 ≤ k) (ha : R a ≠ 0) (hb0 : R b ≠ 0)
    (move : Bi Z0 d a b S S1) (tail : Live Z0 m T k0 t S1)
    (minimal : ∀ q < k0+1, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hash : hb H (a+b) = true) : False := by
  have hmin : Min Z0 m T (k0+1) t S := ⟨move.live tail,fun q hq h =>
    minimal q hq (h.mono le_rfl (C_mono Set.subset_union_right))⟩
  have un : tstCore (pos' t) l (k+1-t) v (fun y =>
      node (look1 l m g K K (k-1) t) (pos' t) l m g (k-t-y) v.length z v (fun h xs => pairsC H h (fs xs))) = false := by
    unfold topC at hp
    simp only [bR,pos_eq] at hp
    cases h : Nat.ble v.length 1 <;> simp [h] at hp
    exact hp
  obtain ⟨y,hFy,hy⟩ := tst_sound X hs hmin hk
  have root := (hFy _).symm.trans un
  refine knownBinary X hR hR2 (K := K) (f := look1 l m g K K)
    (look1_sound X hR hR2 (K := K) K) hs hcod hk ha hb0 move tail minimal hy ?_
  intro wa hwa wb hwb ea eb diff ra rb
  exact ⟨_,root,fun h rejected => by
    have hpw := pairsC_false rejected
    have : Std.Symm (fun a b : PEqualNP.Outside.L_meta_90311_aux.X =>
        hb H (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b imp e => (imp (by rw [Nat.add_comm]; exact e)).symm⟩
    apply (hpw.imp (S := fun a b => hb H (a.s+b.s) = true →
      (h a b = false ∨ h b a = false)) (fun imp e => Or.inl (imp e))).forall
      (fs_mem (List.mem_map_of_mem hwa) ra) (fs_mem (List.mem_map_of_mem hwb) rb)
      (fun e => diff (congrArg PEqualNP.Outside.L_meta_90311_aux.X.s e))
    change hb H (wa.s + wb.s) = true
    rwa [ea,eb]⟩
end
end BinarySearch
def selectedBits (flag : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if flag n then selectedBits flag n ||| 2 ^ n else selectedBits flag n

lemma selectedBits_bit (flag : ℕ → Bool) (n k : ℕ) :
    (selectedBits flag n).testBit k = (decide (k < n) && flag k) := by
  induction n with
  | zero => simp [selectedBits]
  | succ n ih =>
    rw [selectedBits]
    cases hk : flag n
    · simp only [hk, Bool.false_eq_true, ite_false, ih]
      by_cases lt : k < n
      · simp [lt, show k < n + 1 by omega]
      · by_cases eq : k = n
        · subst k
          simp [hk]
        · simp [lt, show ¬ k < n + 1 by omega]
    · simp only [hk, ite_true, Nat.testBit_or, ih, Nat.testBit_two_pow]
      by_cases lt : k < n
      · simp [lt, show k < n + 1 by omega, show k ≠ n by omega, show n ≠ k by omega]
      · by_cases eq : k = n
        · subst k
          simp [hk]
        · simp [lt, eq, Ne.symm eq, show ¬ k < n + 1 by omega]

theorem Live.mapSignals {m T m' T' k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (f : ℕ → ℕ) (mode : Bool → Bool) (htarget : f T = T') (hneg : ∀ a, f (a ^^^ m) = f a ^^^ m')
    (hbin : ∀ d a b, f (op d a b) = op (mode d) (f a) (f b)) :
    ∃ k' t' : ℕ, t' ≤ t ∧ k' + t ≤ k + t' ∧
      ∃ S' : Finset ℕ, (S' : Set ℕ) ⊆ f '' (S : Set ℕ) ∧ Live Z0 m' T' k' t' S' := by
  induction hl with
  | stop =>
    exact ⟨0,0,le_rfl,le_rfl,{T'},by
      intro x hx
      simp at hx
      subst x
      exact ⟨T,by simp,htarget⟩,.stop⟩
  | @un k t a U hl ih =>
    obtain ⟨k',t',ht,hk,S',hs,hLive⟩ := ih
    by_cases used : f (a ^^^ m) ∈ S'
    · refine ⟨k'+1,t'+1,by omega,by omega,insert (f a) (S'.erase (f (a ^^^ m))),?_,
        Live.un ?_⟩
      · intro x hx
        simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_erase] at hx
        rcases hx with rfl | ⟨hne,hx⟩
        · exact ⟨a,by simp,rfl⟩
        · obtain ⟨v,hv,rfl⟩ := hs hx
          have hu : v ∈ U := by
            rcases Finset.mem_insert.mp hv with ev | hv
            · exact (hne (congrArg f ev)).elim
            · exact hv
          exact ⟨v,by simp [hu],rfl⟩
      · rw [← hneg, Finset.insert_erase used]
        exact hLive
    · refine ⟨k',t',by omega,by omega,S',?_,hLive⟩
      intro x hx
      obtain ⟨v,hv,rfl⟩ := hs hx
      have hu : v ∈ U := by
        rcases Finset.mem_insert.mp hv with ev | hv
        · exact (used ((congrArg f ev) ▸ hx)).elim
        · exact hv
      exact ⟨v,by simp [hu],rfl⟩
  | @bi k t d a b U hab hal hl ih =>
    obtain ⟨k',t',ht,hk,S',hs,hLive⟩ := ih
    by_cases used : f (op d a b) ∈ S'
    · by_cases heq : f a = f b
      · refine ⟨k',t',ht,by omega,S',?_,hLive⟩
        intro x hx
        obtain ⟨v,hv,rfl⟩ := hs hx
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact ⟨b,by simp,by rw [hbin, heq, op_self]⟩
        · exact ⟨v,by simp [hv],rfl⟩
      · refine ⟨k'+1,t',ht,by omega,
          insert (f a) (insert (f b) (S'.erase (f (op d a b)))),?_,
          Live.bi (d := mode d) heq (al0 _ _ _) ?_⟩
        · intro x hx
          simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_erase] at hx
          rcases hx with rfl | rfl | ⟨hne,hx⟩
          · exact ⟨a,by simp,rfl⟩
          · exact ⟨b,by simp,rfl⟩
          · obtain ⟨v,hv,rfl⟩ := hs hx
            rcases Finset.mem_insert.mp hv with ev | hv
            · exact (hne (congrArg f ev)).elim
            · exact ⟨v,by simp [hv],rfl⟩
        · rw [← hbin, Finset.insert_erase used]
          exact hLive
    · refine ⟨k',t',ht,by omega,S',?_,hLive⟩
      intro x hx
      obtain ⟨v,hv,rfl⟩ := hs hx
      rcases Finset.mem_insert.mp hv with ev | hv
      · exact (used ((congrArg f ev) ▸ hx)).elim
      · exact ⟨v,by simp [hv],rfl⟩

theorem Sol.mapSignals {m T m' T' k : ℕ} {S : Set ℕ} (hl : Sol Z0 m T k S)
    (f : ℕ → ℕ) (mode : Bool → Bool) (htarget : f T = T') (hneg : ∀ a, f (a ^^^ m) = f a ^^^ m')
    (hbin : ∀ d a b, f (op d a b) = op (mode d) (f a) (f b)) :
    Sol Z0 m' T' k (f '' S) := by
  induction hl with
  | @done q U h =>
    exact .done ⟨T,h,htarget⟩
  | @un q U a ha _ ih =>
    refine .un (a := f a) ⟨a,ha,rfl⟩ (ih.mono le_rfl ?_)
    rintro _ ⟨w,hw,rfl⟩
    rcases hw with rfl | hw
    · exact Or.inl (hneg a)
    · exact Or.inr ⟨w,hw,rfl⟩
  | @bi q U d a b ha hb _ _ ih =>
    refine .bi (d := mode d) (a := f a) (b := f b) ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ (al0 _ _ _) (ih.mono le_rfl ?_)
    rintro _ ⟨w,hw,rfl⟩
    rcases hw with rfl | hw
    · exact Or.inl (hbin d a b)
    · exact Or.inr ⟨w,hw,rfl⟩


def permRows : List (List (Fin 6)) := [[0, 1, 2, 3, 4, 5], [0, 1, 3, 2, 4, 5], [0, 1, 3, 4, 2, 5], [0, 2, 3, 4, 5, 1], [0, 3, 1, 2, 4, 5], [0, 3, 1, 4, 2, 5], [0, 3, 1, 4, 5, 2], [0, 3, 4, 1, 2, 5], [0, 3, 4, 1, 5, 2], [0, 3, 4, 5, 1, 2]]
def negRows : List Bool := [false, false, false, false, false, false, false, false, false, false]
def turn (a : Fin 10) (i : Fin 6) : Fin 6 := (permRows.getD a.val []).getD i.val 0

def flip (a : Fin 10) : Bool := negRows.getD a.val false

def flipBool (a : Fin 10) (b : Bool) : Bool := bif flip a then !b else b

def sampleIndex (a : Fin 10) (k : ℕ) : ℕ :=
  selectedBits (fun i => flipBool a ((rawP.getD (turn a ⟨i % 6, Nat.mod_lt _ (by decide)⟩).val 0).testBit k)) 6 % 64

lemma sampleIndex_lt (a : Fin 10) (k : ℕ) : sampleIndex a k < 64 := Nat.mod_lt _ (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma maskAnchor : ∀ i : Fin 64, (mz 0).testBit i.val = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sampleMaskBound : mz 0 < 2^(NN + NN) := by decide +kernel

def pull (a : Fin 10) (w : ℕ) : ℕ :=
  selectedBits (fun k => (mz 0).testBit k && flipBool a (w.testBit (sampleIndex a k))) (NN + NN)

lemma pull_bit (a : Fin 10) (w k : ℕ) :
    (pull a w).testBit k = ((mz 0).testBit k && flipBool a (w.testBit (sampleIndex a k))) := by
  unfold pull
  rw [selectedBits_bit]
  by_cases hk : k < NN + NN
  · simp [hk]
  · have hb := Nat.testBit_lt_two_pow (lt_of_lt_of_le sampleMaskBound (Nat.pow_le_pow_right (by decide) (by omega : NN+NN ≤ k)))
    simp [hk,hb]

lemma pull_zero (a : Fin 10) : pull a 0 = bif flip a then mz 0 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [pull_bit,flipBool]
  cases flip a <;> cases hb : (mz 0).testBit k <;> simp [hb]

lemma pull_mask (a : Fin 10) : pull a (mz 0) = bif flip a then 0 else mz 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [pull_bit,flipBool, maskAnchor ⟨sampleIndex a k, sampleIndex_lt a k⟩]
  cases flip a <;> cases hb : (mz 0).testBit k <;> simp [hb]

lemma pull_neg (a : Fin 10) (w : ℕ) : pull a (w ^^^ mz 0) = pull a w ^^^ mz 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [pull_bit, Nat.testBit_xor, Nat.testBit_xor, pull_bit,
    maskAnchor ⟨sampleIndex a k, sampleIndex_lt a k⟩]
  simp only [flipBool]
  cases flip a <;> cases (mz 0).testBit k <;> cases w.testBit (sampleIndex a k) <;> rfl

lemma pull_op (a : Fin 10) (d : Bool) (u v : ℕ) :
    pull a (op d u v) = op (flipBool a d) (pull a u) (pull a v) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [pull_bit, op_bit, op_bit, pull_bit, pull_bit]
  simp only [flipBool]
  cases flip a <;> cases d <;> cases (mz 0).testBit k <;>
    cases u.testBit (sampleIndex a k) <;> cases v.testBit (sampleIndex a k) <;> rfl

def rawSample (i : Fin 6) : ℕ := rawP.getD i.val 0 &&& mz 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pull_column : ∀ (a : Fin 10) (i : Fin 6), pull a (rawSample i) = rawSample (turn a i) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pull_target : ∀ a : Fin 10, pull a (tz 0) = tz 0 := by decide +kernel
lemma rawSample_mem (i : Fin 6) : rawSample i ∈ WZ [] 0 := by
  refine ⟨_, ?_, rfl⟩
  simp only [rawL,List.map_nil,List.append_nil]
  have len : rawP.length = 6 := rfl
  have hi : i.val < rawP.length := by simpa [len] using i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem _

lemma rawSample_exists {x : ℕ} (hx : x ∈ WZ [] 0) : ∃ i : Fin 6, x = rawSample i := by
  obtain ⟨w,hw,rfl⟩ := hx
  simp only [rawL,List.map_nil,List.append_nil] at hw
  obtain ⟨i,hi,hwi⟩ := List.mem_iff_getElem.mp hw
  have len : rawP.length = 6 := rfl
  refine ⟨⟨i, by simpa [len] using hi⟩, ?_⟩
  simp only [rawSample, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hwi]

lemma pull_raw_stock (a : Fin 10) : pull a '' WZ [] 0 ⊆ WZ [] 0 := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,rfl⟩ := rawSample_exists hx
  rw [pull_column]
  exact rawSample_mem _

lemma pull_full_stock (a : Fin 10) : pull a '' C (mz 0) (WZ [] 0) ⊆ C (mz 0) (WZ [] 0) := by
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with known | fixed
  · exact Or.inl (pull_raw_stock a ⟨x,known,rfl⟩)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at fixed
    rcases fixed with rfl | rfl
    · rw [pull_zero]; cases flip a <;> simp [C]
    · rw [pull_mask]; cases flip a <;> simp [C]
lemma pullFirstBinary (a : Fin 10) (i j : Fin 6) {d : Bool} {k t : ℕ} (U : Finset ℕ)
    (hU : (U : Set ℕ) ⊆ WZ [] 0)
    (tail : Live Z0 (mz 0) (tz 0) k t (insert (op d (rawSample i) (rawSample j)) U))
    (minimal : ∀ q < k+1, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0))) :
    ∃ V : Finset ℕ, (V : Set ℕ) ⊆ WZ [] 0 ∧
      rawSample (turn a i) ≠ rawSample (turn a j) ∧
      Live Z0 (mz 0) (tz 0) k t (insert (op (flipBool a d) (rawSample (turn a i)) (rawSample (turn a j))) V) := by
  let x := rawSample (turn a i)
  let y := rawSample (turn a j)
  let z := op (flipBool a d) x y
  have pz : pull a (op d (rawSample i) (rawSample j)) = z := by
    rw [pull_op,pull_column,pull_column]
  obtain ⟨k',t',ht,hk,S,hS,live⟩ := tail.mapSignals (pull a) (flipBool a)
    (pull_target a) (pull_neg a) (pull_op a)
  have sub : (S : Set ℕ) ⊆ insert z (WZ [] 0) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := hS hw
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Or.inl pz
    · exact Or.inr (pull_raw_stock a ⟨v,hU hv,rfl⟩)
  have kz : z ∈ S := by
    by_contra hn
    apply minimal k' (by omega)
    apply live.sol.mono le_rfl
    intro w hw
    have hi := sub hw
    exact Or.inl (hi.resolve_left fun h => hn (h ▸ hw))
  have neq : x ≠ y := by
    intro h
    have zy : z = y := by rw [show z = op (flipBool a d) x y from rfl,h,op_self]
    apply minimal k' (by omega)
    apply live.sol.mono le_rfl
    intro w hw
    rcases sub hw with rfl | hstock
    · exact Or.inl (zy ▸ rawSample_mem (turn a j))
    · exact Or.inl hstock
  let V := S.erase z
  have subV : (V : Set ℕ) ⊆ WZ [] 0 := by
    intro w hw
    obtain ⟨h0,h1⟩ := Finset.mem_erase.mp hw
    exact (sub h1).resolve_left h0
  have actual : Live Z0 (mz 0) (tz 0) k' t' (insert z V) := by
    rw [Finset.insert_erase kz]
    exact live
  have earlier := Live.bi (d := flipBool a d) neq (al0 _ _ _) actual
  have eqk : k'=k := by
    by_contra nk
    apply minimal (k'+1) (by omega)
    apply earlier.sol.mono le_rfl
    intro w hw
    simp only [Finset.mem_coe,Finset.mem_insert] at hw
    rcases hw with rfl | rfl | hw
    · exact Or.inl (rawSample_mem (turn a i))
    · exact Or.inl (rawSample_mem (turn a j))
    · exact Or.inl (subV hw)
  have eqt : t'=t := by omega
  subst k' t'
  exact ⟨V,subV,neq,actual⟩

lemma pullFirstUnary (a : Fin 10) (i : Fin 6) {k t : ℕ} (U : Finset ℕ)
    (hU : (U : Set ℕ) ⊆ WZ [] 0)
    (tail : Live Z0 (mz 0) (tz 0) k t (insert (rawSample i ^^^ mz 0) U))
    (minimal : ∀ q < k+1, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0))) :
    ∃ V : Finset ℕ, (V : Set ℕ) ⊆ WZ [] 0 ∧
      Live Z0 (mz 0) (tz 0) k t (insert (rawSample (turn a i) ^^^ mz 0) V) := by
  let x := rawSample (turn a i)
  let z := x ^^^ mz 0
  have pz : pull a (rawSample i ^^^ mz 0) = z := by rw [pull_neg,pull_column]
  obtain ⟨k',t',ht,hk,S,hS,live⟩ := tail.mapSignals (pull a) (flipBool a)
    (pull_target a) (pull_neg a) (pull_op a)
  have sub : (S : Set ℕ) ⊆ insert z (WZ [] 0) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := hS hw
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Or.inl pz
    · exact Or.inr (pull_raw_stock a ⟨v,hU hv,rfl⟩)
  have kz : z ∈ S := by
    by_contra hn
    apply minimal k' (by omega)
    apply live.sol.mono le_rfl
    intro w hw
    exact Or.inl ((sub hw).resolve_left fun h => hn (h ▸ hw))
  let V := S.erase z
  have subV : (V : Set ℕ) ⊆ WZ [] 0 := by
    intro w hw
    obtain ⟨h0,h1⟩ := Finset.mem_erase.mp hw
    exact (sub h1).resolve_left h0
  have actual : Live Z0 (mz 0) (tz 0) k' t' (insert z V) := by
    rw [Finset.insert_erase kz]
    exact live
  have earlier := Live.un (a := x) actual
  have eqk : k'=k := by
    by_contra nk
    apply minimal (k'+1) (by omega)
    apply earlier.sol.mono le_rfl
    intro w hw
    simp only [Finset.mem_coe,Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact Or.inl (rawSample_mem (turn a i))
    · exact Or.inl (subV hw)
  have eqt : t'=t := by omega
  subst k' t'
  exact ⟨V,subV,actual⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootBinaryOrbit : ∀ i j : Fin 6, i ≠ j → ∃ a : Fin 10,
    (turn a i = 0 ∧ turn a j = 1) ∨ (turn a i = 1 ∧ turn a j = 0) ∨
    (turn a i = 1 ∧ turn a j = 2) ∨ (turn a i = 2 ∧ turn a j = 1) := by
  decide +kernel

lemma rootUnaryOrbit : ∀ i : Fin 6, ∃ a : Fin 10, turn a i = 0 ∨ turn a i = 1 := by
  decide +kernel
def slotTables : List (ℕ × ℕ) := [(0x30b84c1e0b0380bfdfafb7cbddeaf378bbddaeb74b9dcae370b7dbadb6cb5daad368b3d9acb64b1d8ac360afd7abb5cadd6ab358abd5aab54a9d4aa350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a83409fcfa7b3c9dcea73389bcda6b3499cca633097cba5b2c95caa532893c9a4b2491c8a43208fc7a3b1c8dc6a33188bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b0481c0a03007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200, 0x30b84c1e0b0380bfdfafb7cbddeaf378bbddaeb74b9dcae370b7dbadb6cb5daad368b3d9acb64b1d8ac360afd7abb5cadd6ab358abd5aab54a9d4aa350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a83409fcfa7b3c9dcea73389bcda6b3499cca633097cba5b2c95caa532893c9a4b2491c8a43208fc7a3b1c8dc6a33188bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b0481c0a03007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200), (0x30b84c1e0b0181bfdf6fd7cbdde6f578b459ecd64b2d8ec362b057ebb5eb5d6ed377bb5d6e774b95c2e36fb75b2db5cb556ab358abd5aab54a9d46a550a753e9b4ca552e9348a3d0a8b40a1d1a83449fcfa7b3c9dce675389b4de6b34994ce633097cb65d2c95ca6552893c964d2491c8a3b208dc7a431c8fc6a33188bc5a291589c46251087c361d0c85c2a13087cc19eef67a3d5e6f1793c1deed773ea0ef882c12050380bfe00fe7ebedf8ec75ba9d0e973b95cce471b85c4e06fb75bcdc6db69b2d76c359aad469b39a2cc67b499ad065b2992c86331d8ac461b0982bf602f97abc5dae972aa5baa14ca752a9146a250a7d409e55ae152b65a2d566b258ac15ead572b13a9c4d26d32984ba592a934a249229047a391a7e459f0f47b3c9e0ee763a9cce8723fa30fa8a442250e8642a11068141200e270371bcda6c359a8d26734198ca6431988c0612f978ba5c2d964b4582b9289049239188a4421104864025958a85529948a2502693c9c4c1f8f87a3c1b8d86a341d8e87238198c86230178b85a2c138984a24158a852281188842200f8783a1c0b8582a140d8683218098482210078381a0c038180a04058281208018080200, 0x30b84c1e0b0181bfdf6fd7cbdde6f578b459ecd64b2d8ec362b057ebb5eb5d6ed377bb5d6e774b95c2e36fb75b2db5cb556ab358abd5aab54a9d46a550a753e9b4ca552e9348a3d0a8b40a1d1a83449fcfa7b3c9dce675389b4de6b34994ce633097cb65d2c95ca6552893c964d2491c8a3b208dc7a431c8fc6a33188bc5a291589c46251087c361d0c85c2a13087cc19eef67a3d5e6f1793c1deed773ea0ef882c12050380bfe00fe7ebedf8ec75ba9d0e973b95cce471b85c4e06fb75bcdc6db69b2d76c359aad469b39a2cc67b499ad065b2992c86331d8ac461b0982bf602f97abc5dae972aa5baa14ca752a9146a250a7d409e55ae152b65a2d566b258ac15ead572b13a9c4d26d32984ba592a934a249229047a391a7e459f0f47b3c9e0ee763a9cce8723fa30fa8a442250e8642a11068141200e270371bcda6c359a8d26734198ca6431988c0612f978ba5c2d964b4582b9289049239188a4421104864025958a85529948a2502693c9c4c1f8f87a3c1b8d86a341d8e87238198c86230178b85a2c138984a24158a852281188842200f8783a1c0b8582a140d8683218098482210078381a0c038180a04058281208018080200), (0x30b84c1e070182bfdeefd7abede6f978aad4ea551aa542994fa5d3a954db5d22d377bb5d2e775b95bae36db85b2df5cb556a8d58a255ad165b3d92cd63afd8abd61aed82935ba3d0a8b40a1d6683579fcfa7b3c9d4e677389a4de6736994d66330974b65f2c95c9e552694c96512491c8a172084c7a431c8fc6a0f1882c0e050480bf600fc7fbedfd0c8ec2a37087cc19eef57a3d9e6ef793b9e2ed783ea32f88bc56291689c3e250e88c3620ec75ba5d0ea73b8dcce272b85c8e06fb71bcdd6db69b0d76cb59aad469af1a2ba67b499ad065ae192b659ad564b458ac15cad57ab17ace5db3172aa5baa14aa75329146a25027d429e55b2952c86231d8cc561b0980bf60af93a9c4ca6d34984ba5928934aa49229047a391a6445988be6130178ba5b2d164b8583fa30fa8a43a25108642a11048141a00e25629954a8522893c9c4d28130ca7e319f0f27b3d1e0ee743b1ccea722b9288e49241188a43211048840259c0da6f371b0d668339a8d2661f8f87a3c178b85a2c1d8e87238158a852281b8d86a34138984a24198c862301188842200f8783a1c078381a0c0d86832180582812080b8582a14038180a04098482210018080200, 0x30b84c1e030581bfdf6f779bf5f2f578b459ec966b2d8ec35faed8ac15eb5d6ed355a9d46a952a853a994aa7d36975ca456a8558a055aef73bb5d6e972b85bad971b7db6936aa3d668b57a1d1a83449fcfa7b3c9ccee75389b4d265379acce633096cbe5d2c95ca64f25954a24d2491c8a3b208dc7a171c84c69f3187bbd1ecf579bc5deed793c1dd0c90c2a3f088cc1a2f148b456271187c362510873ea0ef882c0a090380bfdfafb803f9f8ec75ba1d4e973b95c6e173391c4e06fb75b8de6db69aed96c359aad469b39a2cc67af19aba65aa992a85329548a751a893ea1502797ad25db4172ca5bb218cc463b1586c25fb0580be55ae152b65a2cd6ab258ac15aaf572b13a9c4d26536984ba5926954a249229047a391a7e459f0f4793d9e0ee76399d4e8723f990fa623017cc25e2e96cb25c2d160e24a2411c924622908824421900ca8c31a29108744a190a814220d04802b9c0dc6d379b0d667351a4d06625958a8532a948a24d2813c9c4c1f8f87a3c1b8d86a34178b85a2c138984a241d8e87238198c86230158a852281188842200f8783a1c0b8582a14078381a0c038180a040d8683218098482210058281208018080200), (0x30b3095caa532897c9e4d2e92cb65978c260efd7dbe60af77ac0de7017fb5c8ed377bb5c6e16fbadbadb74b65cee55c90d6ad5588fd5ad162b3d86c166afd7acb5db258e931da3d6e8b1ba1d6683199fd5e7b1789446211687c3a2b0d8a44e6355a7d3a9b54a9d329752a5546a12485c8a912084c7a8d1c83c6a891882c01fefe823f5f9037dc0a030ca1429f308a0419eef278bc1ecef773d5daf479bea7cf875b99cae47538dc4e970ba1ceec9e4de6d359dcd2673a994e670e06d37dbcdd6cb71b0d76b36daa9069b51a28e67b499a8c65b41928545225088841a1d0481402197ace5d9f972cc5b9dcf87b3d1d8ea793a1cce47855b29526b381bcdc6a349b4d067331b13ac26431d8cc560b1180bf5f30d22bc479911aba45974c46130170be5b2d164b05e3fae0fa512b154a8502993c9c4d26148e2b05b2d568af59ac95cad562c4caaa319149449241108e432110480462ba8950a7532854aa05227d3ca325a59389b4d255329449a6124971f8f83e1e1e8f03a1c1d8e8361a1c8e032181b8d82e161a8d02a14198c82612188c02210178b81e0e168b01a0c158a8160a148a01208138980e06128900a04118880602108800200, 0x30b77bb5cadf6db65d6e973b8dc2dd78b459ec760af576cd65b258ac35fb5d66d355a9d429b4ba5552a551a7d3a995ca356a85589f55a612c95ca24d2597cba5b2a94c9e9321a3c768b19a1c2e83079fbe67aeb73b91c4e1753a5d0e672b8e6384bfdf2f579c1e0b0380bf5f6f724b548ab720abc7a911ca246a81189e4e26b33994ee75399bcda690c91c2a3f088dc1a2f138843a1b168ac52251187bea12f882c05fcfc7dc120702803fdfaec7bbcde0ee76bd9eaf4793c5dee06f375b8da6b37db6d96c35daad269b39a2ca67af19ab865aa9929b4d2653096492712e954a24d7a905da31727e5b9bcdc6d359a8cc70361a4d0675599152552a14ca24f26158a450271353a492411c8a42201288c442190522d447b411acc45b1d8cc4612f990c561b0580bf3fae8fab55a2cd60ac5b2c962af572b4e2a753295449e5429146a15027cca8e31a25108742a0114864220d04812b9ecf4793b9c8f8783b1d4e87325984c05f2e960c45e2e16cb4591f8f8763a1b8d86632178b8562a1389846220f878361a0b858261207838160a0381806021e8f072381a8d06230168b052281289042200e87032180a8502210068301208028100200), (0x30b77bb5d6e574b9dbee370b6db2dd78b459ecd63b2d92c162b0d7abb5fb5d66d384c1e0aff81c05f2fd7dbd5e6f75cb556ab758abd5aab54a9d42a551a6d3e9d4ba55329346a3d0a8b3ea1d2283449fd027b3c9dce275399acde6d33994d2633097cb25d2d95ca25529934964f2490c8a3b208cc7a471c8fc6a37188bc5a27158a4422511874361f0c85c2a0f087cc19d6ea73ba5d0e473395c4e171bea12f882c120303813fa00ff7e3edfaec7bbd9e6f57a3c1e4f1773b5dee06f375bedc6db69b2d66c35daad269b39a2ca67b519ad065b3192c7633218ac461b0982be602fd7abc5dae172aa5ba6d349c4ca612e964aa49289355ae952b55a2d966b258ac15eac572b53aa7532a14aa451a89429e5027d229047a311a7e459bcdc70369b0d66a34998d0673fa38fa89442290e8642a11068041204e27b3d1f0f2783b9d8ea723a1ccca6431954a85629948a250279309c4d2b924904a239188a4421100864125984c0622f978ba5c2c16cb4591f8f8763a1b8d866321e8f072381a8d06230178b8562a138984622168b052281289042200f878361a0b85826120e87032180a850221007838160a038180602068301208028100200, 0x30b68b3d9ac963b2d86c162aed7ebd78c260f0580bfe06fb7cbf5e6f77ab5d6ed377bb5d6e772ba5c2df71b65badb5cacd6ad558abd5aab54a9d46a152a75369f4aa652e9342a3d228b40a1d1a833e9fd127b3c9dce6713a9b4d66f329a4ce633097cb6592e95ca6512a92c9e4d248ec8a47208dc7a431c8cc6a3f188bc5a29138ac46211286c3e1d0c85c29f30884c19eef67a3cdeaf1783c9daef773ea0ef875ba9d0e774b95c8e670b8dc4ec82c12050181bfdfd007dbf5f8e06eb7dbcdc6db69b2d76b361aace69b51a2cc67b499aca65b4192c66431d8ac461b0982bf5f3017abc5daa972ba5ba9950a752a9146a250a7d3ca055ae1529a4e26d32984ba592a93492513ab45b2d566b258ac15ead562b92290479f91a8e459e8f87b3c9e0ee763a9cce4743fa30fa6e381bcda6c359a8d267331a0e288452250e8642a11068140208ca64319209449239188a442110480432b980c4612f978ba5c2d964b05a25950ac5529948a2502693c984e1f8f86e361e8f06a341d8e866321c8e06230178b84e26168b04a24158a84622148a042200f8782e160e8702a140d86826120c8602210078380e06068300a04058280602048200200), (0x30b77bb5d2e575b9db6e36eb7db2e178aad4ea550aa546974fa6536954eb5d1ad384c1e06ff82c05eafd7bbe5e6fb5cb556a9158a255ad165b3d8ecd64af58abf60aed869359a3d0a8b3ea1d6e83579fd027b3c9d4e2773999cde6935994da6330974b25f2d95c9a552794496532490c8a172083c7a471c8fc6a131882c0e0304813f200fd7f3edff0c8ec2a33087cc19d6e973ba9d0e27338dc8e172bea36f88bc5627168a43a250f8843622ec7bbd5e6f67a3b9e4ef783b5e2e06f371bedd6db69b0d66cb5daad269af1a2b867b519ad065ae992b559ad964b458ac15cac57ab57ace5db2972aa5ba6d329c4d2612e964a2492a9355b3152c7623218cc561b0980be60afd3aa752aa14ca451a89409e50a7d229047a311a6445954a6562a148a24f27130a04d3fa38fa8943a29108642a11048041a04e2612f988c05e2e96cb4582e164ca7e319bcda70371b0d66835198d2672b9248e4a241188a43211008841259ecf27c3d1e0ee74391d8ea731f8f8763a178b8562a1e8f07238168b052281b8d866321389846221a8d062301289042200f878361a07838160a0e87032180683012080b85826120381806020a8502210028100200, 0x30b68b3d92cd63b2d86bb5fb058abd78c260f0182bfe06fb79bddf2fd7ab5d6ed355a9d46a950a953a954ca6d3e975ca156a9158a055aef73bb5d6e574b85b2dd6fb8db69359a3daa8b57a1d1a833e9fd127b3c9ccee713a9b4ca69359bcce633096cbe592e95ca64b27944aa4d248ec8a47208dc7a171c7cc6a13187bbd1ecf37abc5daef783c9dd0c90c2a33088fc1a2f148b44e2b1186c3e2112873ea0ef875ba1d4e774b95c2e372399c4ec82c0a090181bfdf6fd7f401f8e06eb7db8de6db69aed96b361aace69b51a2cc67af19aaa65ae992a65429548a751a893ea14f2817ad25db2972d05bb1990c463b1586c25fb057cc055ae1529a4e26536984ba592695492513ab45b2cd6ab258ac15aaf562b92290479f91a8e459e8f8793d9e0ee76399d4e4743f990fa482511c92462290882442010ce2603117cc25e2e96cb25c2c168ca8c319b8e06d379b0d667351a4cc682ba21148744a190a814220d008225950ac532a948a24d2813c984e1f8f86e361e8f06a34178b84e26168b04a241d8e866321c8e06230158a84622148a042200f8782e160e8702a14078380e06068300a040d86826120c8602210058280602048200200), (0x30b77bb5c6df75b85b6e96eb95b2e778984ae552897ca64d2e93cb24b2db5c86d384c1dfaf982bedeb037bbfde7015cb556a47588fd5ad162b3d82cd61af596bf63aed929359a3c768b19a1d6e83579fc6e7b17894422d11874561f1386c526355a7d36a94ea9d2ea54ca852aa324a348a172083c7a911ca246a131882c01fd047fbf206fd80bee050ca142a7d087cc19d6e6723a9cae274b8dcee1743ea80f89e4de6b3b9b4ce75349c4ca72ec7bbc9e0f678bb9eaef79bb5e8e06f369bedd6cb71b0d66db5daad269a41a28c67b519ad065a39928942a29088841a1d0480432057ace5db29727e5b9bcd670371a8d26d34198d86755b3152c7613218cc560b1180be61afd3a7b3b9f0f4763a9e4e8723c1cd22bc47ae11a6445954a2562a140a64f27130a44d3fae8fab5582d968af59ac95cac58ab4e2612e988c05c2f96cb4582f164caaa31a6d2c9c4d25532944c2492e932b9248a4a241108e43211008c4125a9d44a8532854aa04f291469f1f8f8763a0f878361a1e8f072380e87032181b8d866320b85826121a8d062300a8502210178b8562a07838160a168b05228068301208138984622038180602128904220028100200, 0x30b68b3d92c35dafd9ac765b058abd78c260f017dbcdef057fc0df2fd7ab5d6ed355a9d469d4aa6552a152a6d3e975ca156a9158a055a612d95ca64b2797cb25d289549a931da3c8e8b1ba1c2e82f99fc267af77a3c5daef7b3cdeaf0793ba6377b9dc2d96ebb5d6e574b7dc6db24acc8ad520abc7a8d1c9f46a89189e4e66d329a4ee713a9acde670c90c2a33088fc1a2f1488c361f1689c562112873ea0ef875ba1cae171ba9cee972399c4ec82c09fefb7ec1203037f401f8e06eb7db8da6bb79b6d96b361aace69b51a2cc67af19aaa65ae992a65429548a24fa9d46a14f2817a905d9f9728e5b9e8f8793b9d8e67b3c1d4e4745599152482511c8a42209248c442010d3a603117cba5b2c984bc5c2c16922d247b291ad045b1990c4612fd8ec561b057cc03fae0fa9a4e2652c934da612e9549250e2b45b2cd60ad5aac962af562b8ca8c319b8e06d3599cde6c351a4cc682ba21148742a0512864220d008225950ac5328934aa522813c984e1f8f86e361e8f06a34178b84e26168b04a240f8782e160e8702a14078380e06068300a041d8e866321c8e06230158a84622148a042200d86826120c8602210058280602048200200), (0x30b68b3d92c766b2d76c35fb057ac578aad4ea350aa54a954ea6536974fb5d0ad384c1e02ff82c0de6fb7bbe5eafd5cadd6a9158a055aef73bb5caeb74b65c2dd6fb6dc69359a3d1a8b3ea1daa83579fd127b3c9cce2773a994da693599cde633096cb25f2e95c9653279449a55248ec8a17207cc7a471c8dc6a13187bbd1e6f67abb5e2ef783b9e50c90c2a330883c19d6e873ba9d2e172b8dc8e2733ea3ef88bc5227168ac36230f8843a24ec82c0a030481bedfefd7f3f200e06eb71bede6db69aed66cb61aace69af1a2aa67b519acc65ae992a652aa148a751a893e9e50a817ad25db2972b85ba69329c4da612e9649a492a9455b4152c6623218ec561b097ebe60b013ab459ad96ab258ac15aac57ab92290479f91a64459208e4a249188a422090088433fa38fa7a3c9f0f6783b9d8e6723a9d0e2602f988c25e2e96cb2582e168ca8c319b8da70379b0d66735198d2682b950a6562a948a24d27930a04e25a210e8a44a190a814021106821f8f86e36178b84e261e8f06a34168b04a241d8e86632158a846221c8e06230148a042200f8782e16078380e060e8702a14068300a040d86826120582806020c8602210048200200, 0x30b68b3d92c766b2d76c35fb057ac578aad4ea350aa54a954ea6536974fb5d0ad384c1e02ff82c0de6fb7bbe5eafd5cadd6a9158a055aef73bb5caeb74b65c2dd6fb6dc69359a3d1a8b3ea1daa83579fd127b3c9cce2773a994da693599cde633096cb25f2e95c9653279449a55248ec8a17207cc7a471c8dc6a13187bbd1e6f67abb5e2ef783b9e50c90c2a330883c19d6e873ba9d2e172b8dc8e2733ea3ef88bc5227168ac36230f8843a24ec82c0a030481bedfefd7f3f200e06eb71bede6db69aed66cb61aace69af1a2aa67b519acc65ae992a652aa148a751a893e9e50a817ad25db2972b85ba69329c4da612e9649a492a9455b4152c6623218ec561b097ebe60b013ab459ad96ab258ac15aac57ab92290479f91a64459208e4a249188a422090088433fa38fa7a3c9f0f6783b9d8e6723a9d0e2602f988c25e2e96cb2582e168ca8c319b8da70379b0d66735198d2682b950a6562a948a24d27930a04e25a210e8a44a190a814021106821f8f86e36178b84e261e8f06a34168b04a241d8e86632158a846221c8e06230148a042200f8782e16078380e060e8702a14068300a040d86826120582806020c8602210048200200), (0x30b68b3d86c166b1576c95fb1d7acb78984ae532897caa4b2d93cb24d2eb5c76d384c1df6f982bf5e7017bbfdeb035cadd6a47588dd5aef70bb5beeb71b65cedd72b6dd29359a3c868b19a1daa83579fc7e7b1788c422d1286c521f13874566355a7536a94fa9d2aa34ca852ea524a148a17207cc7a911ca046a13187bbc5e0f6793b5e8ef79bb9eb0ca342a7d0883c19d6e5723a9cce17438dcee274bea88f89e4da6b3b9bcca73349c4ce74ec82bfdfd04803ee04fd80bf206e06eb69bede6cb71aed66db61aace69a41a27e67b519acc65a39927a3b9f0ec7b3a9e4e6723c1d17ad25db29728c5b9b8d670379a8d26d33998d86855b4152c6613218ec560b117ebe61b013a8842a29128441a1d02804320922bc47aa91a64459208a4a249108e42209008c433fae8faa6512a14ea152a913e9e51a80e2602e988c25c2f96cb2582f168cab831a692c9c4da5532934c2492e942b950a2562a940a64d27930a44e25ad160b65aabd66ad562c962ae1f8f86e360f8782e161e8f06a340e8702a141d8e866320d86826121c8e062300c8602210178b84e26078380e06168b04a24068300a04158a84622058280602148a04220048200200, 0x30b68b3d92bb61afd8ecd65b057ac578aad4ea34aa7532a154a9536974fb5d0ad384c1e02f37dbddff0581be5eafd5cadd6a9158a055a612d95c965327964be5d28934aa931da3c2e8af9a1c8e831b9fc267af77a3b5e2ef79bd9eaf0773ca6377b9db2e16ebb5caeb74b7db6e324acc8a8d209f47ad51cabc6a89189e4e665369a4e2773a9acce6f0c90c2a330883c19d6e870b95c6e7753a5c8e2733ea3ef88bc521b1187c4e2d158843a24ec82c09f6ff7ec0609037f3f200e06eb71beda6bb79b6d66cb61aace69af1a2aa67b519acc65ae992a652aa148a24fa9d469e50a817a905d9f972645b9208e4a22908824923100884355a39527a3c9f0ee76399ecf0723a9d13a602f988ba5b2c984bc582e16922d247b291ab845a69329c4b24d36984ba492a943fb40fac66232184bf63b1586be60b00e2b459ad960ad5aac962ac57ab8ca8c319b8da703599cde6c35198d2682b950a65628934aa5227930a04e25a210e8a42a0512864021106821f8f86e36178b84e261e8f06a34168b04a240f8782e16078380e060e8702a14068300a041d8e86632158a846221c8e06230148a042200d86826120582806020c8602210048200200), (0x30b55a9d329752a7d2aa34ea8536a978984ae4f26974aa4b2d94cb2512fb5c2ed384c1deef581bf5e7017dbfdf3055ca456a475884d5aef6ebb5b6e971b65cee172b7dd69346a3c868b07a1daa83449fc7e7b057ebf207007dc09ff017f4126368afd7acb62b3d76c961b1d82cd24a148a3b207cc7ab71ca046a37187bbbddcf5793b5e8f179bc1ed0cacc2a7d088cc19d6e3713a5cce174395cee4753eaaef89e4d2673a9bcca73369c4d676ec8bc3e1d1589436291189c422ce06e369bede6c375aed66db65aabc69a41a26467b519aba65a39925f2e988b6612d180b2582f1717ad25dae1728c5b94ca2562a93c9c5426930a45055b4152b3582d96ab2572d15aac58abd3a8742a2912844122102804320d22ce47aa91a7e4591c8a4a2490c9042209008c443fb30faa5512a14ea0532913e9e51a84e2793b9f0f6743d1d8e6723c1d4caca31a652c9c4da5134934c2492e952b9b4d670379a0dc6735198d86925b1184c863b018cbf5f31586c11f8f85e2e0f8781e0e1e8f05a2c0e8701a0c1d8e8562a0d868160a1c8e052280c86012081b8d84e260b8580e061a8d04a240a8500a04198c84622098480602188c04220088400200, 0x30b68b3d76c961afd8ec15eb3596c578aad4e9551a7532a14da5d52a54fb5d0ad33095c965b2993cb2512697cba555c8ed6a17587cd5b0979c1e02fb7bbfdf2f582c0dfa935ba3d228b40a1c8e831b9fc267af776bd1e2ef79bc1dcf67abca6377b65cee16ebb5cadf6dbadd2e324acc8a8d209f47a431c8cc6a0f1875b85d0e571b9dc8e2753a5cd0cb542aaf08a241a79329ccda69389acce773a9bbea3ef88bc36291187c4e210e8b45624ec82bee04ff7ec05fcfc8240e00e06eb71b4df6bb79acdb6cb61aace69af1a2aa67a419a7e65991924823914844a2092480462210d7ad45db3172ba5ba994aa2542913ea74f28d42a055a39527a3c9dcf876399ece4783a9d13a602f974c45b2c984b05e2e16922d247b291ab845a6932964e24d36984925d2a943fa30fa6e369ace067379a8cc6c349a0e25429944ac4d2a93c985228138cad031b1988c2642fd8ebe62b0d82c02bad166b05b2b56aac592c55eae25a210e854520512804321106821f8f86e36178b84e260f8782e16078380e061e8f06a34168b04a240e8702a14068300a041d8e86632158a846220d86826120582806021c8e06230148a042200c8602210048200200)]

def route (a : Fin 10) : ℕ × ℕ := slotTables.getD a.val (0,0)

def baseSlot (table i : ℕ) : ℕ := ((table >>> (9*i)) &&& 511) % NN

lemma baseSlot_lt (table i : ℕ) : baseSlot table i < NN := Nat.mod_lt _ (by decide)

def slotAddr (table i : ℕ) : ℕ :=
  if i < NN then baseSlot table i else if i < NN+NN then NN + baseSlot table (i-NN) else i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slotInverse : ∀ a : Fin 10, ∀ i : Fin NN, baseSlot (route a).1 (baseSlot (route a).2 i.val) = i.val := by
  decide +kernel

lemma slotAddrInverse (a : Fin 10) (i : ℕ) : slotAddr (route a).1 (slotAddr (route a).2 i) = i := by
  by_cases h : i < NN
  · simpa only [slotAddr, if_pos h, if_pos (baseSlot_lt (route a).2 i)] using slotInverse a ⟨i,h⟩
  · by_cases h2 : i < NN+NN
    · have x : i-NN < NN := by omega
      have b := baseSlot_lt (route a).2 (i-NN)
      have a0 : ¬ NN + baseSlot (route a).2 (i-NN) < NN := by omega
      have a1 : NN + baseSlot (route a).2 (i-NN) < NN+NN := by omega
      have comp := slotInverse a ⟨i-NN,x⟩
      simp [slotAddr,h,h2,a0,a1,comp]
      omega
    · simp [slotAddr,h,h2]

def signalPerm (table w : ℕ) : ℕ :=
  selectedBits (fun i => w.testBit (slotAddr table i)) (NN+NN) ||| ((w >>> (NN+NN)) <<< (NN+NN))

lemma signalPerm_bit (table w i : ℕ) : (signalPerm table w).testBit i = w.testBit (slotAddr table i) := by
  unfold signalPerm
  rw [Nat.testBit_or,selectedBits_bit,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases inside : i < NN+NN
  · simp [inside, Nat.not_le_of_lt inside]
  · have notFirst : ¬ i < NN := by omega
    have bound : NN+NN ≤ i := by omega
    have add : i-(NN+NN)+(NN+NN)=i := by omega
    simp [inside,notFirst,bound,slotAddr,add]

lemma signalPerm_inj (a : Fin 10) : Function.Injective (signalPerm (route a).1) := by
  intro w v eq
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun x : ℕ => x.testBit (slotAddr (route a).2 i)) eq
  simpa only [signalPerm_bit,slotAddrInverse] using h

lemma signalPerm_xor (table x y : ℕ) : signalPerm table (x ^^^ y) = signalPerm table x ^^^ signalPerm table y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [signalPerm_bit,Nat.testBit_xor]

lemma signalPerm_op (table : ℕ) (d : Bool) (x y : ℕ) : signalPerm table (op d x y) = op d (signalPerm table x) (signalPerm table y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [signalPerm_bit,op_bit,op_bit,signalPerm_bit,signalPerm_bit]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma signalPerm_root : ∀ a : Fin 10, signalPerm (route a).1 (mz 0) = mz 0 ∧
    signalPerm (route a).1 (tz 0) = tz 0 ∧ ∀ i : Fin 6,
      signalPerm (route a).1 (rawSample i) = rawSample (turn a i) := by
  decide +kernel

lemma turn_surj : ∀ a : Fin 10, ∀ i : Fin 6, ∃ j : Fin 6, turn a j = i := by decide +kernel

def signalEmbedding (a : Fin 10) : ℕ ↪ ℕ := ⟨signalPerm (route a).1,signalPerm_inj a⟩

lemma signal_raw_iff (a : Fin 10) (x : ℕ) : signalEmbedding a x ∈ WZ [] 0 ↔ x ∈ WZ [] 0 := by
  constructor
  · intro h
    obtain ⟨i,eq⟩ := rawSample_exists h
    obtain ⟨j,tj⟩ := turn_surj a i
    have equal : signalEmbedding a x = signalEmbedding a (rawSample j) := by
      change signalEmbedding a x = signalPerm (route a).1 (rawSample j)
      rw [(signalPerm_root a).2.2, tj]
      exact eq
    exact (signalEmbedding a).injective equal ▸ rawSample_mem j
  · intro h
    obtain ⟨i,rfl⟩ := rawSample_exists h
    change signalPerm (route a).1 (rawSample i) ∈ WZ [] 0
    rw [(signalPerm_root a).2.2]
    exact rawSample_mem _

lemma signalRZ (a : Fin 10) (x : ℕ) : RZ [] 0 (signalEmbedding a x) = RZ [] 0 x := by
  by_cases h : x ∈ WZ [] 0
  · have mapped := (signal_raw_iff a x).2 h
    unfold RZ
    rw [if_pos mapped,if_pos h]
  · have mapped : signalEmbedding a x ∉ WZ [] 0 := fun hx => h ((signal_raw_iff a x).1 hx)
    unfold RZ
    rw [if_neg mapped,if_neg h]

lemma Live.mapWithEmbedding {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ}
    (L : Live R m T k t S) (f : ℕ ↪ ℕ) (hT : f T = T)
    (un : ∀ x, f (x ^^^ m) = f x ^^^ m)
    (bi : ∀ d x y, f (op d x y) = op d (f x) (f y))
    (classify : ∀ d x y, Al R d x y → Al R d (f x) (f y)) : Live R m T k t (S.map f) := by
  induction L with
  | stop => simpa only [Finset.map_singleton,hT] using (Live.stop : Live R m T 0 0 {T})
  | @un k t x U tail ih =>
    rw [Finset.map_insert]
    refine Live.un ?_
    simpa only [Finset.map_insert,un] using ih
  | @bi k t d x y U neq allowed tail ih =>
    rw [Finset.map_insert,Finset.map_insert]
    refine Live.bi (d := d) (fun eq => neq (f.injective eq)) (classify _ _ _ allowed) ?_
    simpa only [Finset.map_insert,bi] using ih

def neededPair (i : Fin 6) : ℕ := ([66, 65, 64, 76, 102, 146] : List ℕ).getD i.val 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma neededPair_ok : ∀ i : Fin 6,
    (mz 0).testBit (neededPair i) = true ∧ (mz 0).testBit (NN+neededPair i) = true ∧
    (tz 0).testBit (neededPair i) = true ∧ (tz 0).testBit (NN+neededPair i) = false ∧
    ∀ j : Fin 6, j ≠ i → (rawSample j).testBit (neededPair i) = (rawSample j).testBit (NN+neededPair i) := by
  decide +kernel

lemma everyRawUsed {R : ℕ → ℕ} {k t : ℕ} {S : Finset ℕ}
    (stock : (S : Set ℕ) ⊆ WZ [] 0) (live : Live R (mz 0) (tz 0) k t S) : ∀ w ∈ WZ [] 0, w ∈ S := by
  intro w hw
  obtain ⟨i,rfl⟩ := rawSample_exists hw
  obtain ⟨m1,m2,t1,t2,agree⟩ := neededPair_ok i
  obtain ⟨v,hv,covers⟩ := Live.cov m1 m2 t1 t2 live
  obtain ⟨j,rfl⟩ := rawSample_exists (stock hv)
  by_cases h : j = i
  · subst j; exact hv
  · have eq := agree j h
    cases gate : pos' t <;> cases b : (rawSample j).testBit (NN+neededPair i) <;> simp [sepb,gate,eq,b] at covers

lemma permuteComplement (a : Fin 10) (x : ℕ) :
    signalEmbedding a (x ^^^ mz 0) = signalEmbedding a x ^^^ mz 0 := by
  change signalPerm (route a).1 (x ^^^ mz 0) = signalPerm (route a).1 x ^^^ mz 0
  rw [signalPerm_xor,(signalPerm_root a).1]

lemma permuteOperation (a : Fin 10) (d : Bool) (x y : ℕ) :
    signalEmbedding a (op d x y) = op d (signalEmbedding a x) (signalEmbedding a y) :=
  signalPerm_op _ _ _ _

lemma permuteAllowed (a : Fin 10) (d : Bool) (x y : ℕ)
    (h : Al (RZ [] 0) d x y) : Al (RZ [] 0) d (signalEmbedding a x) (signalEmbedding a y) := by
  simpa only [Al,signalRZ] using h

lemma Un.permuteRoot {x : ℕ} {S U : Finset ℕ} (h : Un (mz 0) x S U) (a : Fin 10) :
    Un (mz 0) (signalEmbedding a x) (S.map (signalEmbedding a)) (U.map (signalEmbedding a)) := by
  obtain ⟨V,rfl,rfl⟩ := h
  exact ⟨V.map (signalEmbedding a),by rw [Finset.map_insert],by rw [Finset.map_insert,permuteComplement]⟩

lemma Bi.permuteRoot {d : Bool} {x y : ℕ} {S U : Finset ℕ} (h : Bi (RZ [] 0) d x y S U)
    (a : Fin 10) : Bi (RZ [] 0) d (signalEmbedding a x) (signalEmbedding a y)
      (S.map (signalEmbedding a)) (U.map (signalEmbedding a)) := by
  obtain ⟨neq,V,rfl,rfl,allowed⟩ := h
  exact ⟨fun eq => neq ((signalEmbedding a).injective eq),V.map (signalEmbedding a),
    by simp only [Finset.map_insert],by rw [Finset.map_insert,permuteOperation],permuteAllowed a d x y allowed⟩

lemma Live.permuteRoot {k t : ℕ} {S : Finset ℕ} (h : Live (RZ [] 0) (mz 0) (tz 0) k t S) (a : Fin 10) :
    Live (RZ [] 0) (mz 0) (tz 0) k t (S.map (signalEmbedding a)) :=
  h.mapWithEmbedding (signalEmbedding a) (signalPerm_root a).2.1
    (permuteComplement a) (permuteOperation a) (permuteAllowed a)

lemma rawStockMap {S : Finset ℕ} (stock : (S : Set ℕ) ⊆ WZ [] 0) (a : Fin 10) :
    ((S.map (signalEmbedding a) : Finset ℕ) : Set ℕ) ⊆ WZ [] 0 := by
  intro w hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hw
  exact (signal_raw_iff a x).2 (stock hx)

def InitialUnary (k t input : ℕ) (S : Finset ℕ) : Prop :=
  (∃ k0 t0 d c S1 S2, k = k0+2 ∧ t = t0+1 ∧ Un (mz 0) input S S1 ∧
    Bi (RZ [] 0) d (input ^^^ mz 0) c S1 S2 ∧ Live (RZ [] 0) (mz 0) (tz 0) k0 t0 S2) ∨
  (∃ k0 t0 x d S1 S2 S3, k = k0+3 ∧ t = t0+2 ∧ Un (mz 0) input S S1 ∧ x ≠ input ^^^ mz 0 ∧
    Un (mz 0) x S1 S2 ∧ Bi (RZ [] 0) d (input ^^^ mz 0) (x ^^^ mz 0) S2 S3 ∧
    Live (RZ [] 0) (mz 0) (tz 0) k0 t0 S3)

lemma InitialUnary.permute {k t input : ℕ} {S : Finset ℕ} (move : InitialUnary k t input S) (a : Fin 10) :
    InitialUnary k t (signalEmbedding a input) (S.map (signalEmbedding a)) := by
  rcases move with ⟨k0,t0,d,c,S1,S2,hk,ht,un,bi,tail⟩ | ⟨k0,t0,x,d,S1,S2,S3,hk,ht,un,neq,un',bi,tail⟩
  · exact Or.inl ⟨k0,t0,d,signalEmbedding a c,S1.map (signalEmbedding a),S2.map (signalEmbedding a),
      hk,ht,un.permuteRoot a,by simpa only [permuteComplement] using bi.permuteRoot a,tail.permuteRoot a⟩
  · refine Or.inr ⟨k0,t0,signalEmbedding a x,d,S1.map (signalEmbedding a),S2.map (signalEmbedding a),
      S3.map (signalEmbedding a),hk,ht,un.permuteRoot a,?_,un'.permuteRoot a,?_,tail.permuteRoot a⟩
    · intro eq
      exact neq ((signalEmbedding a).injective (eq.trans (permuteComplement a input).symm))
    · simpa only [permuteComplement] using bi.permuteRoot a

lemma InitialUnary.first {k t input : ℕ} {S : Finset ℕ} (move : InitialUnary k t input S) : input ∈ S := by
  rcases move with ⟨_,_,_,_,_,_,_,_,un,_,_⟩ | ⟨_,_,_,_,_,_,_,_,_,un,_,_,_,_⟩ <;> exact un.sub.1

lemma canonicalUnary {k t : ℕ} {S : Finset ℕ}
    (stock : (S : Set ℕ) ⊆ WZ [] 0) (live : Live (RZ [] 0) (mz 0) (tz 0) k t S)
    (lower : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0))) :
    ∃ (U : Finset ℕ) (input : ℕ), (U : Set ℕ) ⊆ WZ [] 0 ∧
      Live (RZ [] 0) (mz 0) (tz 0) k t U ∧
      (input = rawSample 0 ∨ input = rawSample 1) ∧ InitialUnary k t input U := by
  have min : Min (RZ [] 0) (mz 0) (tz 0) k t S :=
    ⟨live,fun q hq h => lower q hq (h.mono le_rfl (C_mono stock))⟩
  have card : 2 ≤ S.card := by
    have pair : ({rawSample 0,rawSample 1} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact everyRawUsed stock live _ (rawSample_mem _)
    have distinct : rawSample 0 ≠ rawSample 1 := by decide +kernel
    have exactCard : ({rawSample 0,rawSample 1} : Finset ℕ).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simpa using distinct),Finset.card_singleton]
    simpa only [exactCard] using Finset.card_le_card pair
  have first : ∃ input, InitialUnary k t input S := by
    rcases first_move k t S min card with ⟨k0,d,x,y,U,hk,h,tail⟩ |
      ⟨k0,t0,x,d,c,U,V,hk,ht,hu,hb,hl⟩ | ⟨k0,t0,x,y,d,U,V,W,hk,ht,hu,neq,hu',hb,hl⟩
    · have xraw := stock h.sub.1
      have yraw := stock h.sub.2.1
      obtain ⟨_,_,_,_,allowed⟩ := h
      cases d <;> simp [Al,RZ,xraw,yraw] at allowed
    · exact ⟨x,Or.inl ⟨k0,t0,d,c,U,V,hk,ht,hu,hb,hl⟩⟩
    · exact ⟨x,Or.inr ⟨k0,t0,y,d,U,V,W,hk,ht,hu,neq,hu',hb,hl⟩⟩
  obtain ⟨x,move⟩ := first
  obtain ⟨i,rfl⟩ := rawSample_exists (stock move.first)
  obtain ⟨a,orbit⟩ := rootUnaryOrbit i
  refine ⟨S.map (signalEmbedding a),signalEmbedding a (rawSample i),
    rawStockMap stock a,live.permuteRoot a,?_,move.permute a⟩
  change signalPerm (route a).1 (rawSample i) = rawSample 0 ∨
    signalPerm (route a).1 (rawSample i) = rawSample 1
  rw [(signalPerm_root a).2.2]
  exact orbit.imp (congrArg rawSample) (congrArg rawSample)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludeCanonicalUnary {Q : List (ℕ × ℕ)} {k t : ℕ} {S : Finset ℕ}
    (okay : pOk 0 Q = true) (budget : k < 14)
    (grade : ∀ e ∈ Q, HasGrade t e)
    (strong : 2 ≤ t → ∀ e ∈ Q, HasGrade (t-1) (e.1,e.2+1))
    (spare : 2 ≤ t → ∀ e ∈ Q, e.2+1 ≤ 13-t)
    (stock : (S : Set ℕ) ⊆ WZ [] 0)
    (live : Live (RZ [] 0) (mz 0) (tz 0) k t S)
    (lower : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)))
    (checked : ∀ w ∈ avl (PZ Q) (mz 0) (rawL []),
      (w.s = rawSample 0 ∨ w.s = rawSample 1) → negationBranch Q t w = false) : False := by
  obtain ⟨U,input,sub,rotated,rep,move⟩ := canonicalUnary stock live lower
  have used := everyRawUsed sub rotated
  have min : Min (RZ [] 0) (mz 0) (tz 0) k t U :=
    ⟨rotated,fun q hq h => lower q hq (h.mono le_rfl (C_mono sub))⟩
  apply BinarySearch.withRootState (L := 14) okay (by decide) budget grade sub
    (rotated.rel (fun d a b _ => al0 d a b)) lower
  intro v g z X hv hg hz hs reps _ _
  have full : v = avl (PZ Q) (mz 0) (rawL []) := by
    rw [hv]
    refine List.filter_eq_self.mpr (fun w hw => decide_eq_true ?_)
    obtain ⟨x,hx,rfl⟩ := (avl_spec (PZ Q) (mz 0) (rawL [])).2.1 w hw
    exact used _ ⟨x,hx,rfl⟩
  clear hv
  subst g
  subst z
  subst v
  refine BinarySearch.knownUnary X (RZ_R [] 0) (BinarySearch.look_sound X (RZ_R [] 0) 13)
    hs (fun w hw => Or.inr (reps w hw)) (by omega) min (rootArm Q t) ?_ ?_ move
  · intro w hw identity
    exact checked w hw (rep.imp (identity.trans) (identity.trans))
  · intro kk tt zo w U' rs ek et hw step state d hd hmin
    by_cases more : 2 ≤ t
    · have ek' : kk = 12 := by omega
      have et' : tt = t-1 := by omega
      subst kk tt
      rw [rootArm,if_pos more]
      exact armBudget_valid X (strong more) grade (spare more) (by omega) sub (hs.wok w hw) step state hd hmin
    · rw [rootArm,if_neg more]
      exact state


def orbitEmbedding : List (Fin 10) → ℕ ↪ ℕ
  | [] => Function.Embedding.refl ℕ
  | a :: r => (signalEmbedding a).trans (orbitEmbedding r)

def orbitAxis : List (Fin 10) → Fin 6 → Fin 6
  | [], i => i
  | a :: r, i => orbitAxis r (turn a i)

lemma orbitComplements (r : List (Fin 10)) (x : ℕ) :
    orbitEmbedding r (x ^^^ mz 0) = orbitEmbedding r x ^^^ mz 0 := by
  induction r generalizing x with
  | nil => rfl
  | cons a r ih =>
    change orbitEmbedding r (signalEmbedding a (x ^^^ mz 0)) =
      orbitEmbedding r (signalEmbedding a x) ^^^ mz 0
    rw [permuteComplement,ih]

lemma orbitOperation (r : List (Fin 10)) (d : Bool) (x y : ℕ) :
    orbitEmbedding r (op d x y) = op d (orbitEmbedding r x) (orbitEmbedding r y) := by
  induction r generalizing x y with
  | nil => rfl
  | cons a r ih =>
    change orbitEmbedding r (signalEmbedding a (op d x y)) =
      op d (orbitEmbedding r (signalEmbedding a x)) (orbitEmbedding r (signalEmbedding a y))
    rw [permuteOperation,ih]

lemma orbitTarget (r : List (Fin 10)) : orbitEmbedding r (tz 0) = tz 0 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change orbitEmbedding r (signalEmbedding a (tz 0)) = tz 0
    have h : signalEmbedding a (tz 0) = tz 0 := (signalPerm_root a).2.1
    rw [h,ih]

lemma orbitRaw (r : List (Fin 10)) (i : Fin 6) :
    orbitEmbedding r (rawSample i) = rawSample (orbitAxis r i) := by
  induction r generalizing i with
  | nil => rfl
  | cons a r ih =>
    change orbitEmbedding r (signalEmbedding a (rawSample i)) =
      rawSample (orbitAxis r (turn a i))
    have h : signalEmbedding a (rawSample i) = rawSample (turn a i) := (signalPerm_root a).2.2 i
    rw [h,ih]

lemma orbitAxis_onto (r : List (Fin 10)) : Function.Surjective (orbitAxis r) := by
  induction r with
  | nil => exact Function.surjective_id
  | cons a r ih =>
    intro i
    obtain ⟨j,hj⟩ := ih i
    obtain ⟨k,hk⟩ := turn_surj a j
    exact ⟨k,by simpa only [orbitAxis,hk] using hj⟩

lemma Live.orbitMap {k t : ℕ} {S : Finset ℕ}
    (h : Live Z0 (mz 0) (tz 0) k t S) (r : List (Fin 10)) :
    Live Z0 (mz 0) (tz 0) k t (S.map (orbitEmbedding r)) :=
  h.mapWithEmbedding _ (orbitTarget r) (orbitComplements r) (orbitOperation r)
    (fun d a b _ => al0 d _ _)

lemma Bi.orbitMap {d : Bool} {x y : ℕ} {S U : Finset ℕ} (h : Bi Z0 d x y S U)
    (r : List (Fin 10)) :
    Bi Z0 d (orbitEmbedding r x) (orbitEmbedding r y) (S.map (orbitEmbedding r)) (U.map (orbitEmbedding r)) := by
  obtain ⟨hne,V,rfl,rfl,_⟩ := h
  exact ⟨fun h => hne ((orbitEmbedding r).injective h),V.map (orbitEmbedding r),
    by simp only [Finset.map_insert],by rw [Finset.map_insert,orbitOperation],al0 d _ _⟩

def allRaw : Finset ℕ := Finset.univ.image rawSample

lemma allRaw_mem (x : ℕ) : x ∈ allRaw ↔ x ∈ WZ [] 0 := by
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact rawSample_mem i
  · intro hx
    obtain ⟨i,rfl⟩ := rawSample_exists hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

lemma orbitFullStock (r : List (Fin 10)) : allRaw.map (orbitEmbedding r) = allRaw := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨i,rfl⟩ := rawSample_exists ((allRaw_mem _).1 hy)
    rw [orbitRaw]
    exact (allRaw_mem _).2 (rawSample_mem _)
  · intro hx
    obtain ⟨i,rfl⟩ := rawSample_exists ((allRaw_mem _).1 hx)
    obtain ⟨j,hj⟩ := orbitAxis_onto r i
    exact Finset.mem_map.mpr ⟨rawSample j,(allRaw_mem _).2 (rawSample_mem j), by rw [orbitRaw,hj]⟩

def openingStock (d : Bool) (i j : Fin 6) : Finset ℕ :=
  insert (op d (rawSample i) (rawSample j)) allRaw

lemma openingStock_stable (d : Bool) (i j : Fin 6) (r : List (Fin 10))
    (stable : (orbitAxis r i = i ∧ orbitAxis r j = j) ∨ (orbitAxis r i = j ∧ orbitAxis r j = i)) :
    (openingStock d i j).map (orbitEmbedding r) = openingStock d i j := by
  unfold openingStock
  rw [Finset.map_insert,orbitFullStock,orbitOperation,orbitRaw,orbitRaw]
  rcases stable with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · rw [hi,hj]
  · rw [hi,hj,op_comm]

lemma orbitRawTag (r : List (Fin 10)) (x : ℕ) : RZ [] 0 (orbitEmbedding r x) = RZ [] 0 x := by
  have h : orbitEmbedding r x ∈ allRaw ↔ x ∈ allRaw := by
    nth_rw 1 [← orbitFullStock r]
    simp
  unfold RZ
  rw [← allRaw_mem,← allRaw_mem,h]

lemma orbitAl (r : List (Fin 10)) {d : Bool} {a b : ℕ} (h : Al (RZ [] 0) d a b) :
    Al (RZ [] 0) d (orbitEmbedding r a) (orbitEmbedding r b) := by
  simpa only [Al,orbitRawTag] using h

lemma Live.orbitMapTagged {k t : ℕ} {S : Finset ℕ}
    (h : Live (RZ [] 0) (mz 0) (tz 0) k t S) (r : List (Fin 10)) :
    Live (RZ [] 0) (mz 0) (tz 0) k t (S.map (orbitEmbedding r)) :=
  h.mapWithEmbedding _ (orbitTarget r) (orbitComplements r) (orbitOperation r)
    (fun _ _ _ hAl => orbitAl r hAl)

lemma Bi.orbitMapTagged {d : Bool} {x y : ℕ} {S U : Finset ℕ} (h : Bi (RZ [] 0) d x y S U)
    (r : List (Fin 10)) :
    Bi (RZ [] 0) d (orbitEmbedding r x) (orbitEmbedding r y) (S.map (orbitEmbedding r))
      (U.map (orbitEmbedding r)) := by
  obtain ⟨neq,V,rfl,rfl,hAl⟩ := h
  exact ⟨fun e => neq ((orbitEmbedding r).injective e),V.map (orbitEmbedding r),
    by simp only [Finset.map_insert],by rw [Finset.map_insert,orbitOperation],orbitAl r hAl⟩

lemma Un.orbitMap {x : ℕ} {S U : Finset ℕ} (h : Un (mz 0) x S U) (r : List (Fin 10)) :
    Un (mz 0) (orbitEmbedding r x) (S.map (orbitEmbedding r)) (U.map (orbitEmbedding r)) := by
  obtain ⟨V,rfl,rfl⟩ := h
  exact ⟨V.map (orbitEmbedding r),by simp only [Finset.map_insert],
    by rw [Finset.map_insert,orbitComplements]⟩

def picked (R : ℕ → ℕ) (keep : List ℕ) (x : ℕ) : Prop := R x = 0 ∨ keep.contains x = true

def FirstPicked (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) (keep : List ℕ) : Prop :=
    (∃ k0 d a b S1, k = k0 + 1 ∧ picked R keep a ∧ picked R keep b ∧
      Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ picked R keep a ∧
      Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ picked R keep a ∧
      Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3)

lemma firstPicked (keep : List ℕ) {k t : ℕ} {S : Finset ℕ}
    (choose : ∀ x, RZ [] 0 x ≠ 0 → ∃ r : List (Fin 10),
      S.map (orbitEmbedding r) = S ∧ keep.contains (orbitEmbedding r x) = true)
    (hm : Min (RZ [] 0) (mz 0) (tz 0) k t S) (len : 2 ≤ S.card) :
    FirstPicked (RZ [] 0) (mz 0) (tz 0) k t S keep := by
  have select (x : ℕ) : ∃ r : List (Fin 10), S.map (orbitEmbedding r) = S ∧
      picked (RZ [] 0) keep (orbitEmbedding r x) := by
    by_cases h : RZ [] 0 x = 0
    · exact ⟨[],by simp [orbitEmbedding],Or.inl h⟩
    · obtain ⟨r,stable,hr⟩ := choose x h
      exact ⟨r,stable,Or.inr hr⟩
  rcases first_move k t S hm len with
    ⟨k0,d,a,b,S1,rfl,hb,hl⟩ | ⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
    ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,neq,hu',hb,hl⟩
  · have hzero : RZ [] 0 a = 0 ∨ RZ [] 0 b = 0 := by
      by_contra h; push Not at h
      exact RZ_R [] 0 d a b h.1 h.2 (by obtain ⟨_,_,_,_,ha⟩ := hb; exact ha)
    rcases hzero with ha | hbb
    · obtain ⟨r,stable,hb'⟩ := select b
      have hmove := hb.orbitMapTagged r
      rw [stable] at hmove
      exact Or.inl ⟨_,d,_,_,_,rfl,Or.inl (by rw [orbitRawTag]; exact ha),hb',hmove,hl.orbitMapTagged r⟩
    · obtain ⟨r,stable,ha⟩ := select a
      have hmove := hb.orbitMapTagged r
      rw [stable] at hmove
      exact Or.inl ⟨_,d,_,_,_,rfl,ha,Or.inl (by rw [orbitRawTag]; exact hbb),hmove,hl.orbitMapTagged r⟩
  · obtain ⟨r,stable,hpick⟩ := select a
    have first := hu.orbitMap r
    have second := hb.orbitMapTagged r
    rw [stable] at first
    rw [orbitComplements] at second
    exact Or.inr (Or.inl ⟨_,_,_,d,_,_,_,rfl,rfl,hpick,first,second,hl.orbitMapTagged r⟩)
  · obtain ⟨r,stable,hpick⟩ := select a
    have first := hu.orbitMap r
    have second := hu'.orbitMap r
    have third := hb.orbitMapTagged r
    rw [stable] at first
    rw [orbitComplements,orbitComplements] at third
    have diff : orbitEmbedding r a' ≠ orbitEmbedding r a ^^^ mz 0 := by
      rw [← orbitComplements]; exact fun e => neq ((orbitEmbedding r).injective e)
    exact Or.inr (Or.inr ⟨_,_,_,_,d,_,_,_,rfl,rfl,hpick,first,diff,second,third,hl.orbitMapTagged r⟩)

namespace BinarySearch

noncomputable def pairsPicked (keep : List ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) ((fs xs).filter fun w => keep.contains w.s)) (fr xs)) true (pairs h (fr xs))

lemma pairsPicked_false {keep : List ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsPicked keep h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0)
    (pickedA : a.w.r = 0 ∨ keep.contains a.s = true)
    (pickedC : c.w.r = 0 ∨ keep.contains c.s = true) : h a c = false ∨ h c a = false := by
  simp only [pairsPicked, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (List.mem_filter.mpr ⟨fs_mem hc hrc,pickedC.resolve_left hrc⟩))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (List.mem_filter.mpr ⟨fs_mem ha hra,pickedA.resolve_left hra⟩))
def keptWires (keep : List ℕ) (v : List W) : List W :=
  v.filter fun w => (w.r == 0) || keep.contains w.s

lemma pickedRep {R : ℕ → ℕ} {keep : List ℕ} {x : ℕ} {w : W}
    (tag : w.r = 0 ∨ w.r = R w.s) (e : w.s = x) (choice : picked R keep x) :
    w.r = 0 ∨ keep.contains w.s = true := by
  rw [← e] at choice
  rcases tag with zero | equal
  · exact Or.inl zero
  · rcases choice with zero | keep
    · exact Or.inl (equal.trans zero)
    · exact Or.inr keep

lemma keptWires_mem {keep : List ℕ} {v : List W} {w : W} (mem : w ∈ v)
    (selected : w.r = 0 ∨ keep.contains w.s = true) : w ∈ keptWires keep v := by
  simp only [keptWires,List.mem_filter,Bool.or_eq_true,beq_iff_eq]
  exact ⟨mem,selected⟩

noncomputable def mvPicked (keep : List ℕ) (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => covGuard (pos s) l v (tstCore (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => covGuard (pos s) l v (tstCore (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v (keptWires keep v))) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v (pairsPicked keep))) v.length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mvPicked_false (keep : List ℕ) (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mvPicked keep F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (pairsPicked keep) = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => covGuard (pos' s) l v (tstCore (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => covGuard (pos' s) l v (tstCore (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v (keptWires keep v) = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => covGuard (pos s) l v (tstCore (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => covGuard (pos s) l v (tstCore (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v (keptWires keep v))) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v (pairsPicked keep)) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (pairsPicked keep) with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h

variable {P : List ℕ} {l m g T : ℕ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mvPicked_sound (X : Ctx P l m g T) (keep : List ℕ) (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (headed : ∀ q, Min R m T q t S → FirstPicked R m T q t S keep)
    (h : mvPicked keep F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mvPicked_false keep F l m g k t z v y h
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
  rcases headed k' hm with
    ⟨k0, d, a, b, S1, rfl, ea, eb, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, ea, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, ea, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsPicked_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
        (pickedRep (hcod a ha) hax ea) (pickedRep (hcod c hc) hcy eb)
      · intro e
        have : a.s = c.s := congrArg PEqualNP.Outside.L_meta_90311_aux.X.s e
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
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) (keptWires_mem hwa (pickedRep (hcod wa hwa) rfl ea)) h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := gradedCov_ok X hst1 hl1 hf1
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
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) (keptWires_mem hwa (pickedRep (hcod wa hwa) rfl ea)) h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := gradedCov_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := gradedCov_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)

end BinarySearch

def secondRoutes0 : List (List (Fin 10)) := [[], [1], [2], [1, 2], [3, 4], [3, 5], [3, 6], [4, 8]]
def secondHash0 : ℕ := 0x400000000101000000000000004000000000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondPairOrbit0 : ∀ a b : Fin 6, a ≠ b → ∃ r ∈ secondRoutes0,
    ((orbitAxis r 0 = 0 ∧ orbitAxis r 1 = 1) ∨ (orbitAxis r 0 = 1 ∧ orbitAxis r 1 = 0)) ∧
    hb secondHash0 (rawSample (orbitAxis r a)+rawSample (orbitAxis r b)) = true := by
  decide +kernel

def secondRoutes1 : List (List (Fin 10)) := [[], [2, 1], [3, 4], [4, 1], [5, 1], [6, 1], [9, 7]]
def secondHash1 : ℕ := 0x10000000400000000100001010000000000000000000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondPairOrbit1 : ∀ a b : Fin 6, a ≠ b → ∃ r ∈ secondRoutes1,
    ((orbitAxis r 1 = 1 ∧ orbitAxis r 2 = 2) ∨ (orbitAxis r 1 = 2 ∧ orbitAxis r 2 = 1)) ∧
    hb secondHash1 (rawSample (orbitAxis r a)+rawSample (orbitAxis r b)) = true := by
  decide +kernel


def mixedKeys0 : List ℕ := [rawSample 0, rawSample 1, rawSample 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mixedRoute0 : ∀ a : Fin 6, ∃ r ∈ secondRoutes0,
    ((orbitAxis r 0 = 0 ∧ orbitAxis r 1 = 1) ∨ (orbitAxis r 0 = 1 ∧ orbitAxis r 1 = 0)) ∧
    mixedKeys0.contains (rawSample (orbitAxis r a)) = true := by decide +kernel

def mixedKeys1 : List ℕ := [rawSample 0, rawSample 1, rawSample 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mixedRoute1 : ∀ a : Fin 6, ∃ r ∈ secondRoutes1,
    ((orbitAxis r 1 = 1 ∧ orbitAxis r 2 = 2) ∨ (orbitAxis r 1 = 2 ∧ orbitAxis r 2 = 1)) ∧
    mixedKeys1.contains (rawSample (orbitAxis r a)) = true := by decide +kernel


namespace BinarySearch

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma knownHashedBinary {R : ℕ → ℕ} {P : List ℕ} {l m g T : ℕ}
    (X : Ctx P l m g T) (hR : RR R)
    (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b)
    {f : ℕ → ℕ → ℕ → List W → Bool}
    (finish : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ),
      f k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S →
        (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {H k t z k0 a b : ℕ} {v : List W} {S S1 : Finset ℕ} {d : Bool}
    (cert : node (f (k-1) t) (pos' t) l m g (k-t) v.length z v (fun h xs => pairsC H h (fs xs)) = false)
    (data : StOk P T l k t z v S) (reps : ∀ w ∈ v, w.r = R w.s)
    (budget : k0+1 ≤ k) (ha : R a ≠ 0) (hb0 : R b ≠ 0)
    (move : Bi Z0 d a b S S1) (tail : Live Z0 m T k0 t S1)
    (minimal : ∀ q < k0+1, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hash : hb H (a+b) = true) : False := by
  refine knownBinary X hR hR2 (K := 13) finish data reps budget ha hb0 move tail minimal (Or.inl rfl) ?_
  intro wa hwa wb hwb ea eb diff ra rb
  refine ⟨_,by simpa only [Nat.sub_zero] using cert,fun h rejected => ?_⟩
  have hpw := pairsC_false rejected
  have symmetric : Std.Symm (fun a b : PEqualNP.Outside.L_meta_90311_aux.X =>
      hb H (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
    ⟨fun a b imp e => (imp (by rw [Nat.add_comm]; exact e)).symm⟩
  apply (hpw.imp (S := fun a b => hb H (a.s+b.s) = true →
    (h a b = false ∨ h b a = false)) (fun imp e => Or.inl (imp e))).forall
    (fs_mem (List.mem_map_of_mem hwa) ra) (fs_mem (List.mem_map_of_mem hwb) rb)
    (fun e => diff (congrArg PEqualNP.Outside.L_meta_90311_aux.X.s e))
  change hb H (wa.s + wb.s) = true
  rwa [ea,eb]

end BinarySearch

lemma rawSampleTagged (i : Fin 6) : RZ [] 0 (rawSample i) ≠ 0 := by
  change rawSample i ∈ {x | RZ [] 0 x ≠ 0}
  rw [RZ_set]
  exact rawSample_mem i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludeSecondOpening {Q : List (ℕ × ℕ)} {H t z k' : ℕ}
    {keep : List ℕ} {v : List W} {S : Finset ℕ} {firstOp : Bool} {i j : Fin 6}
    (X : Ctx (PZ Q) (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (tz 0))
    (stock : S = openingStock firstOp i j) (length : 2 ≤ v.length)
    (data : BinarySearch.StOk (PZ Q) (tz 0) (lz 0) 12 t z v S)
    (reps : ∀ w ∈ v, w.r = RZ [] 0 w.s) (budget : k' ≤ 12)
    (live : Live Z0 (mz 0) (tz 0) k' t S)
    (minimal : ∀ q < k', ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) ({x | RZ [] 0 x ≠ 0} ∪ (S : Set ℕ))))
    (orbit : ∀ a b : Fin 6, a ≠ b → ∃ r : List (Fin 10),
      ((orbitAxis r i = i ∧ orbitAxis r j = j) ∨ (orbitAxis r i = j ∧ orbitAxis r j = i)) ∧
      hb H (rawSample (orbitAxis r a) + rawSample (orbitAxis r b)) = true)
    (mixRoute : ∀ a : Fin 6, ∃ r : List (Fin 10),
      ((orbitAxis r i = i ∧ orbitAxis r j = j) ∨ (orbitAxis r i = j ∧ orbitAxis r j = i)) ∧
      keep.contains (rawSample (orbitAxis r a)) = true)
    (mixed : BinarySearch.mvPicked keep (BinarySearch.look (lz 0) (mz 0) (pL (Q.map fun _ => 16)) 13)
      (lz 0) (mz 0) (pL (Q.map fun _ => 16)) 12 t z v 0 = false)
    (pure : node (BinarySearch.look1 (lz 0) (mz 0) (pL (Q.map fun _ => 16)) 13 12 11 t)
      (pos' t) (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (12-t) v.length z v
      (fun h xs => pairsC H h (fs xs)) = false) : False := by
  rcases front (RZ_R2 [] 0) live minimal with rawFree |
    ⟨k0,gate,x,y,U,rfl,rx,ry,move,tail⟩
  · have min : Min (RZ [] 0) (mz 0) (tz 0) k' t S :=
      ⟨rawFree,fun q hq hs => minimal q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
    have choose : ∀ x, RZ [] 0 x ≠ 0 → ∃ r : List (Fin 10),
        S.map (orbitEmbedding r) = S ∧ keep.contains (orbitEmbedding r x) = true := by
      intro x hx
      change x ∈ {w | RZ [] 0 w ≠ 0} at hx
      rw [RZ_set] at hx
      obtain ⟨a,rfl⟩ := rawSample_exists hx
      obtain ⟨r,stable,pick⟩ := mixRoute a
      exact ⟨r,by rw [stock,openingStock_stable firstOp i j r stable],by rwa [orbitRaw]⟩
    have head q (hq : Min (RZ [] 0) (mz 0) (tz 0) q t S) :=
      firstPicked keep choose hq (by rw [data.rep.card]; exact length)
    exact BinarySearch.mvPicked_sound X keep (RZ_R [] 0) (BinarySearch.look_sound X (RZ_R [] 0) 13)
      data (fun w hw => Or.inr (reps w hw)) length head mixed k' budget min (Or.inl rfl)
  · have hx : x ∈ {u | RZ [] 0 u ≠ 0} := rx
    have hy : y ∈ {u | RZ [] 0 u ≠ 0} := ry
    rw [RZ_set] at hx hy
    obtain ⟨a,rfl⟩ := rawSample_exists hx
    obtain ⟨b,rfl⟩ := rawSample_exists hy
    have neq : a ≠ b := fun e => move.1 (congrArg rawSample e)
    obtain ⟨r,stable,hash⟩ := orbit a b neq
    have mappedStock : S.map (orbitEmbedding r) = S := by
      rw [stock,openingStock_stable firstOp i j r stable]
    have moved := move.orbitMap r
    rw [mappedStock,orbitRaw,orbitRaw] at moved
    exact BinarySearch.knownHashedBinary X (RZ_R [] 0) (RZ_R2 [] 0)
      (f := BinarySearch.look1 (lz 0) (mz 0) (pL (Q.map fun _ => 16)) 13 12)
      (k := 12) (t := t) (H := H) (k0 := k0)
      (BinarySearch.look1_sound X (RZ_R [] 0) (RZ_R2 [] 0) (K := 13) 12)
      pure data reps budget (rawSampleTagged _) (rawSampleTagged _) moved (tail.orbitMap r) minimal hash

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootFromRepresentativesCore {Q : List (ℕ × ℕ)} {k t H01 H12 : ℕ} {S : Finset ℕ}
    (okay : pOk 0 Q = true) (budget : k < 14)
    (grade : ∀ e ∈ Q, HasGrade t e)
    (strong : 2 ≤ t → ∀ e ∈ Q, HasGrade (t-1) (e.1,e.2+1))
    (spare : 2 ≤ t → ∀ e ∈ Q, e.2+1 ≤ 13-t)
    (stock : (S : Set ℕ) ⊆ WZ [] 0)
    (live : Live Z0 (mz 0) (tz 0) k t S)
    (minimal : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)))
    (notProof : ∀ w ∈ avl (PZ Q) (mz 0) (rawL []),
      (w.s = rawSample 0 ∨ w.s = rawSample 1) → negationBranch Q t w = false)
    (hash01 : hb H01 (rawSample 0 + rawSample 1) = true)
    (hash12 : hb H12 (rawSample 1 + rawSample 2) = true)
    (binaryProof : ∀ (H : ℕ), H = H01 ∨ H = H12 →
      ∀ (k0 : ℕ) (d : Bool) (x y : ℕ) (S U : Finset ℕ),
        k0+1 < 14 → (S : Set ℕ) ⊆ WZ [] 0 → Bi Z0 d x y S U →
        Live Z0 (mz 0) (tz 0) k0 t U →
        (∀ q < k0+1, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0))) →
        hb H (x+y) = true → False) : False := by
  have starts : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) ({x | RZ [] 0 x ≠ 0} ∪ (S : Set ℕ))) := by
    intro q hq sol
    rw [RZ_set] at sol
    exact minimal q hq (sol.mono le_rfl (C_mono (Set.union_subset subset_rfl stock)))
  rcases front (RZ_R2 [] 0) live starts with rawFree | ⟨k0,d,x,y,U',rfl,rx,ry,move,tail⟩
  · exact excludeCanonicalUnary okay budget grade strong spare stock rawFree minimal notProof
  · obtain ⟨i,rfl⟩ := rawSample_exists (stock move.sub.1)
    obtain ⟨j,rfl⟩ := rawSample_exists (stock move.sub.2.1)
    have hij : i ≠ j := fun h => move.1 (congrArg rawSample h)
    obtain ⟨a,orbit⟩ := rootBinaryOrbit i j hij
    obtain ⟨different,U,initial,after,_⟩ := move
    have sub : (U : Set ℕ) ⊆ WZ [] 0 := by
      intro w hw
      apply stock
      change w ∈ S
      rw [initial]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
    rw [after] at tail
    obtain ⟨V,vsub,neq,rotated⟩ := pullFirstBinary a i j U sub tail minimal
    obtain ⟨mask,yes,no⟩ : ∃ H : ℕ, hb H (rawSample (turn a i) + rawSample (turn a j)) = true ∧
        (H = H01 ∨ H = H12) := by
      rcases orbit with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
      · exact ⟨H01,by simpa only [hi,hj] using hash01,Or.inl rfl⟩
      · exact ⟨H01,by simpa only [hi,hj,Nat.add_comm] using hash01,Or.inl rfl⟩
      · exact ⟨H12,by simpa only [hi,hj] using hash12,Or.inr rfl⟩
      · exact ⟨H12,by simpa only [hi,hj,Nat.add_comm] using hash12,Or.inr rfl⟩
    let x := rawSample (turn a i)
    let y := rawSample (turn a j)
    let S2 := insert x (insert y V)
    have ss : (S2 : Set ℕ) ⊆ WZ [] 0 := by
      intro w hw
      simp only [S2,Finset.mem_coe,Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hw
      · exact rawSample_mem _
      · exact rawSample_mem _
      · exact vsub hw
    have step : Bi Z0 (flipBool a d) x y S2 (insert (op (flipBool a d) x y) V) :=
      ⟨neq,V,rfl,rfl,al0 _ _ _⟩
    exact binaryProof mask no k0 (flipBool a d) x y S2 _ (by omega) ss step rotated minimal yes

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootFromRepresentatives {Q : List (ℕ × ℕ)} {k t H01 H12 : ℕ} {S : Finset ℕ}
    (okay : pOk 0 Q = true) (budget : k < 14)
    (grade : ∀ e ∈ Q, HasGrade t e)
    (strong : 2 ≤ t → ∀ e ∈ Q, HasGrade (t-1) (e.1,e.2+1))
    (spare : 2 ≤ t → ∀ e ∈ Q, e.2+1 ≤ 13-t)
    (stock : (S : Set ℕ) ⊆ WZ [] 0)
    (live : Live Z0 (mz 0) (tz 0) k t S)
    (minimal : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)))
    (notProof : ∀ w ∈ avl (PZ Q) (mz 0) (rawL []),
      (w.s = rawSample 0 ∨ w.s = rawSample 1) → negationBranch Q t w = false)
    (hash01 : hb H01 (rawSample 0 + rawSample 1) = true)
    (hash12 : hb H12 (rawSample 1 + rawSample 2) = true)
    (pair01 : BinarySearch.chk [] Q 0 13 t H01 0 = false)
    (pair12 : BinarySearch.chk [] Q 0 13 t H12 0 = false) : False := by
  apply rootFromRepresentativesCore okay budget grade strong spare stock live minimal notProof hash01 hash12
  intro H choose k0 d x y S U cap ss move rotated lower yes
  have check : BinarySearch.chk [] Q 0 13 t H 0 = false := by
    rcases choose with rfl | rfl <;> assumption
  have ax : RZ [] 0 x ≠ 0 := by
    change x ∈ {w : ℕ | RZ [] 0 w ≠ 0}
    rw [RZ_set]
    exact ss move.sub.1
  have byy : RZ [] 0 y ≠ 0 := by
    change y ∈ {w : ℕ | RZ [] 0 w ≠ 0}
    rw [RZ_set]
    exact ss move.sub.2.1
  apply BinarySearch.withRootState (L := 14) okay (by decide) cap grade ss (move.live rotated) lower
  intro v g z X _ _ _ data reps top minimal
  exact BinarySearch.selectedTop X (RZ_R [] 0) (RZ_R2 [] 0)
    (top H 0 check) data reps (by omega) ax byy move rotated minimal yes

def wordEquals (a b : W) : Bool :=
  (a.s == b.s) && (a.a == b.a) && (a.b == b.b) && (a.c == b.c) && (a.r == b.r)

lemma wordEquals_spec {a b : W} (h : wordEquals a b = true) : a = b := by
  cases a
  cases b
  simp [wordEquals, Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨hs, ha⟩, hb⟩, hc⟩, hr⟩
  exact ⟨hs, ha, hb, hc, hr⟩

def frontierMissing (states : List (ℕ × List W)) (z : ℕ) (v : List W) : Bool :=
  !(states.any fun state => (z == state.1) && List.isEqv v state.2 wordEquals)

lemma frontierMissing_false {states : List (ℕ × List W)} {z : ℕ} {v : List W}
    (h : frontierMissing states z v = false) : (z, v) ∈ states := by
  simp only [frontierMissing, Bool.not_eq_false', List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨j, w⟩, membership, rfl, he⟩ := h
  have hw : v = w := by
    clear membership
    induction v generalizing w with
    | nil => cases w <;> simp_all [List.isEqv]
    | cons a v ih =>
      cases w with
      | nil => simp [List.isEqv] at he
      | cons b w =>
        simp only [List.isEqv, Bool.and_eq_true] at he
        rw [wordEquals_spec he.1, ih w he.2]
  rwa [hw]

noncomputable def rootBin (Q : List (ℕ × ℕ)) (t H : ℕ) (f : ℕ → List W → Bool) : Bool :=
  let v := avl (PZ Q) (mz 0) (rawL [])
  let g := pL (Q.map fun _ => 16)
  let z := pL (Q.map fun e => 16 + (13-t-e.2)) - sumc v
  node f true (lz 0) (mz 0) g (13-t) v.length z v (fun h xs => pairsC H h (fs xs))

noncomputable def rootedMixed (Q : List (ℕ × ℕ)) (keep : List ℕ) (t k : ℕ) (s : ℕ × List W) : Bool :=
  st (lz 0) (fun l => st (mz 0) (fun m => st (pL (Q.map fun _ => 16)) (fun g =>
    frc s.2 (fun v => st s.1 (fun z =>
      BinarySearch.mvPicked keep (BinarySearch.look l m g 13) l m g k t z v 0)))))

noncomputable def secondCheck (Q : List (ℕ × ℕ)) (H t : ℕ) (s : ℕ × List W) : Bool :=
  st (lz 0) (fun l => st (mz 0) (fun m => st (pL (Q.map fun _ => 16)) (fun g =>
    frc s.2 (fun v => st s.1 (fun z =>
      node (BinarySearch.look1 l m g 13 12 11 t) (pos t) l m g (12-t) v.length z v
        (fun h xs => pairsC H h (fs xs)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludeKnownFirst {Q : List (ℕ × ℕ)} {H t k0 a b : ℕ} {d : Bool} {S U : Finset ℕ}
    {openings : List (ℕ × List W)}
    (okay : pOk 0 Q = true) (budget : k0+1 < 14) (positive : 0 < t)
    (grade : ∀ e ∈ Q, HasGrade t e) (stock : (S : Set ℕ) ⊆ WZ [] 0)
    (move : Bi Z0 d a b S U) (tail : Live Z0 (mz 0) (tz 0) k0 t U)
    (lower : ∀ q < k0+1, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)))
    (hash : hb H (a+b) = true)
    (covered : rootBin Q t H (frontierMissing openings) = false)
    (continuation : ∀ z v U', (z,v) ∈ openings →
      ∀ X : Ctx (PZ Q) (lz 0) (mz 0) (pL (Q.map fun _ => 16)) (tz 0),
      BinarySearch.StOk (PZ Q) (tz 0) (lz 0) 12 t z v U' →
      (∀ w ∈ v, w.r = RZ [] 0 w.s) →
      ∀ k' ≤ 12, Live Z0 (mz 0) (tz 0) k' t U' →
      (∀ q < k', ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) ({x | RZ [] 0 x ≠ 0} ∪ (U' : Set ℕ)))) → False) : False := by
  have live := move.live tail
  have used := everyRawUsed stock live
  have ha : a ∈ {x | RZ [] 0 x ≠ 0} := by rw [RZ_set]; exact stock move.sub.1
  have hb0 : b ∈ {x | RZ [] 0 x ≠ 0} := by rw [RZ_set]; exact stock move.sub.2.1
  apply BinarySearch.withRootState (L := 14) okay (by decide) budget grade stock live lower
  intro v g z X hv hg hz data reps _ minimal
  have full : v = avl (PZ Q) (mz 0) (rawL []) := by
    rw [hv]
    refine List.filter_eq_self.mpr (fun w hw => decide_eq_true ?_)
    obtain ⟨x,hx,rfl⟩ := (avl_spec (PZ Q) (mz 0) (rawL [])).2.1 w hw
    exact used _ ⟨x,hx,rfl⟩
  clear hv
  subst g z v
  let f := fun (k u z : ℕ) (v : List W) =>
    if k = 12 ∧ u = t then frontierMissing openings z v else true
  have defF : f 12 t = frontierMissing openings := by
    funext z v
    simp only [f, true_and, and_self, if_pos, Nat.beq_refl]
  have p : pos' t = true := by rw [← pos_eq]; cases t <;> simp_all [pos]
  refine BinarySearch.knownHashedBinary X (RZ_R [] 0) (RZ_R2 [] 0) (f := f) (k := 13) (t := t) (H := H) (k0 := k0)
    ?_ ?_ data reps (by omega) ha hb0 move tail minimal hash
  · intro remaining signs zb wires nextStock valid nextData nextReps actual room nextLive nextMin
    by_cases dims : remaining = 12 ∧ signs = t
    · obtain ⟨firstEq,secondEq⟩ := dims
      subst remaining signs
      rw [defF] at valid
      exact continuation zb wires nextStock (frontierMissing_false valid) X nextData nextReps actual room nextLive nextMin
    · simp [f,dims] at valid
  · change node (f 12 t) (pos' t) (lz 0) (mz 0) _ (13-t) _ _ _
      (fun h xs => pairsC H h (fs xs)) = false
    rw [defF,p]
    exact covered

def first01 : ℕ := 2^142

def first12 : ℕ := 2^104

lemma first01_correct : hb first01 (rawSample 0 + rawSample 1) = true := by decide +kernel
lemma first12_correct : hb first12 (rawSample 1 + rawSample 2) = true := by decide +kernel
namespace Sign1

def rootWires : List W := avl (PZ bounds) (mz 0) (rawL [])
lemma rootWiresSize : rootWires.length = 6 := by decide +kernel

lemma negationCase0 :
    let w := rootWires[0]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

lemma negationCase1 :
    let w := rootWires[1]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

lemma negationCase2 :
    let w := rootWires[2]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

lemma negationCase3 :
    let w := rootWires[3]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma negationCase4 : negationBranch bounds 1 (rootWires[4]'(by rw [rootWiresSize]; decide)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma negationCase5 : negationBranch bounds 1 (rootWires[5]'(by rw [rootWiresSize]; decide)) = false := by decide +kernel

lemma unary : ∀ w ∈ avl (PZ bounds) (mz 0) (rawL []),
    (w.s = rawSample 0 ∨ w.s = rawSample 1) → negationBranch bounds 1 w = false := by
  intro w hw
  change w ∈ rootWires at hw
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
  have top : i < 6 := by simpa only [rootWiresSize] using hi
  interval_cases i
  · exact fun h => (negationCase0 h).elim
  · exact fun h => (negationCase1 h).elim
  · exact fun h => (negationCase2 h).elim
  · exact fun h => (negationCase3 h).elim
  · exact fun _ => negationCase4
  · exact fun _ => negationCase5

def rootCase0 : ℕ × List W := ⟨0x139ce7284e739c6b294a51ad6b3ad6759ce94a4e949d273, [
    ⟨0x7ffbffd7ffaafff5557ff000000000000000000003e05557e055f817e07e001f007c07c01f01f01f000000000000000001f80fc05f80abf01555f01f00000f8003e00f80f80ffd555ffd57ff5ffdffc00000000000000000000ffffffff00000000, 0x40000001000000842100000000210840000000, 0x1000000000000000000000000000000000000000000000, 0x1000000040000001000000842100000000210840000000, 0x3⟩,
    ⟨0x7ffbffd7ffaa0000000007ffaaabff8000000000039855579801c6071871855ce17387381cc1cc1cc00000000000000001c70e385c70ab0e00018e18f0aaac70031c0c70c70ffd555ffc0000000000157ff5ffdffc000000000ffff0000ffff0000, 0x2000000080000800008420000200002108000, 0x80000000000000000000000000000000000000000000, 0x80000002000000080000800008420000200002108000, 0x3⟩,
    ⟨0x7ffbffd00000fff5400007ffaa00002affe00000035454065455b5069469455ad06a46a45ab1ab1aa00000000000000001a4cd26524c02c995014994cca80a4caa930a4ca4cffd50000157ff000000157ff00000017ff7ff000ff00ff00ff00ff00, 0x100000004000040008001080010002000420, 0x4000000000000000000000000000000000000000000, 0x4000000100000004000040008001080010002000420, 0x3⟩,
    ⟨0x7ff80007ffa0fff4140007ffa0a00028000bff8002d2414552516495d2592516895b25a256a9689698000000000000000192a895192a82a550512552aa82892aa24aa92a92affd05000140005ffc00140005ffc0017ff0007fff0f0f0f0f0f0f0f0, 0x8000000200002000401004000800100401, 0x200000000000000000000000000000000000000000, 0x200000008000000200002000401004000800100401, 0x3⟩,
    ⟨0x3ffc7ff88fff1110007ff888800220008003ff9d111135144e453913d144e853a13b14e84ea4e940000000000000001096c4b18962292c44512d1962228968a25a896896ffc44400110004001ffd10004001ffd0007ff7ffcccccccccccccccc, 0x400000010000100020084000040008021, 0x10000000000000000000000000000000000000000, 0x10000000400000010000100020084000040008021, 0x3⟩,
    ⟨0x7ff0000003ff80ffe3ffbff82f00002f000bc02f02f0013c04f04f015c15c16c0000000000000000ffe7ff4ffea9ffd554ffcffeaaa7fea9ffa7fe7fe001555ffd57ff5ffdffd57ff5ffdffd7ff7ff7ffaaaaaaaaaaaaaaaa, 0x20000000000000000000000000000000, 0x800000001084210000000000000210842108421, 0x800000021084210000000000000210842108421, 0x3⟩,
    ⟨0x3ff80100000100004001001000040010010004004004000000000000000009644b08962092c44412c1962220968825a09609600044400110004001ffd10004001ffd0007ff7ff8888888888888888, 0x420000010000100020084000040008021, 0x0, 0x420000010000100020084000040008021, 0x0⟩]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase0Stock : (rootCase0.2.map W.s).toFinset = openingStock false 0 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase0Mixed : rootedMixed bounds mixedKeys0 1 12 rootCase0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase0Pure : secondCheck bounds secondHash0 1 rootCase0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase0Reject (X : Ctx (PZ bounds) (lz 0) (mz 0) (pL (bounds.map fun _ => 16)) (tz 0))
    {V : Finset ℕ} {k : ℕ} (data : BinarySearch.StOk (PZ bounds) (tz 0) (lz 0) 12 1 rootCase0.1 rootCase0.2 V)
    (reps : ∀ w ∈ rootCase0.2, w.r = RZ [] 0 w.s) (cap : k ≤ 12)
    (live : Live Z0 (mz 0) (tz 0) k 1 V)
    (lower : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) ({x | RZ [] 0 x ≠ 0} ∪ (V : Set ℕ)))) : False := by
  have shape : V = openingStock false 0 1 := data.rep.2.symm.trans rootCase0Stock
  apply excludeSecondOpening (keep := mixedKeys0) X shape (by decide +kernel) data reps cap live lower
  · intro a b distinct
    obtain ⟨r,_,fixed,chosen⟩ := secondPairOrbit0 a b distinct
    exact ⟨r,fixed,chosen⟩
  · intro a
    obtain ⟨r,_,fixed,chosen⟩ := mixedRoute0 a
    exact ⟨r,fixed,chosen⟩
  · simpa only [rootedMixed,st_eq,frc_eq] using rootCase0Mixed
  · simpa only [secondCheck,st_eq,frc_eq,pos_eq] using rootCase0Pure

def rootCase1 : ℕ × List W := ⟨0x139ce528ce738c6f39ce31ad673ace739ceb59ceb39ce73, [
    ⟨0x7ffbffd7ffaafff5557ff000000000000000000003e05557e055f817e07e001f007c07c01f01f01f000000000000000001f80fc05f80abf01555f01f00000f8003e00f80f80ffd555ffd57ff5ffdffc00000000000000000000ffffffff00000000, 0x40000001000000842100000000210840000000, 0x1000000000000000000000000000000000000000000000, 0x1000000040000001000000842100000000210840000000, 0x3⟩,
    ⟨0x7ffbffd7ffaa0000000007ffaaabff8000000000039855579801c6071871855ce17387381cc1cc1cc00000000000000001c70e385c70ab0e00018e18f0aaac70031c0c70c70ffd555ffc0000000000157ff5ffdffc000000000ffff0000ffff0000, 0x2000000080000800008420000200002108000, 0x80000000000000000000000000000000000000000000, 0x80000002000000080000800008420000200002108000, 0x3⟩,
    ⟨0x7ffbffd00000fff5400007ffaa00002affe00000035454065455b5069469455ad06a46a45ab1ab1aa00000000000000001a4cd26524c02c995014994cca80a4caa930a4ca4cffd50000157ff000000157ff00000017ff7ff000ff00ff00ff00ff00, 0x100000004000040008001080010002000420, 0x4000000000000000000000000000000000000000000, 0x4000000100000004000040008001080010002000420, 0x3⟩,
    ⟨0x7ff80007ffa0fff4140007ffa0a00028000bff8002d2414552516495d2592516895b25a256a9689698000000000000000192a895192a82a550512552aa82892aa24aa92a92affd05000140005ffc00140005ffc0017ff0007fff0f0f0f0f0f0f0f0, 0x8000000200002000401004000800100401, 0x200000000000000000000000000000000000000000, 0x200000008000000200002000401004000800100401, 0x3⟩,
    ⟨0x3ffc7ff88fff1110007ff888800220008003ff9d111135144e453913d144e853a13b14e84ea4e940000000000000001096c4b18962292c44512d1962228968a25a896896ffc44400110004001ffd10004001ffd0007ff7ffcccccccccccccccc, 0x400000010000100020084000040008021, 0x10000000000000000000000000000000000000000, 0x10000000400000010000100020084000040008021, 0x3⟩,
    ⟨0x7ff80fff0100007ff808000200008000000d001015040641190190406811a01a0468068069000000000000000010028011802028040410050820208028200a802802ffc04000100004000001000040000010000007ffc0c0c0c0c0c0c0c0, 0x8400000210002100421084000840108421, 0x0, 0x8400000210002100421084000840108421, 0x0⟩,
    ⟨0x7ff0000003ff80ffe3ffbff82f00002f000bc02f02f0013c04f04f015c15c16c0000000000000000ffe7ff4ffea9ffd554ffcffeaaa7fea9ffa7fe7fe001555ffd57ff5ffdffd57ff5ffdffd7ff7ff7ffaaaaaaaaaaaaaaaa, 0x20000000000000000000000000000000, 0x800000001084210000000000000210842108421, 0x800000021084210000000000000210842108421, 0x3⟩]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase1Stock : (rootCase1.2.map W.s).toFinset = openingStock false 1 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase1Mixed : rootedMixed bounds mixedKeys1 1 12 rootCase1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase1Pure : secondCheck bounds secondHash1 1 rootCase1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase1Reject (X : Ctx (PZ bounds) (lz 0) (mz 0) (pL (bounds.map fun _ => 16)) (tz 0))
    {V : Finset ℕ} {k : ℕ} (data : BinarySearch.StOk (PZ bounds) (tz 0) (lz 0) 12 1 rootCase1.1 rootCase1.2 V)
    (reps : ∀ w ∈ rootCase1.2, w.r = RZ [] 0 w.s) (cap : k ≤ 12)
    (live : Live Z0 (mz 0) (tz 0) k 1 V)
    (lower : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) ({x | RZ [] 0 x ≠ 0} ∪ (V : Set ℕ)))) : False := by
  have shape : V = openingStock false 1 2 := data.rep.2.symm.trans rootCase1Stock
  apply excludeSecondOpening (keep := mixedKeys1) X shape (by decide +kernel) data reps cap live lower
  · intro a b distinct
    obtain ⟨r,_,fixed,chosen⟩ := secondPairOrbit1 a b distinct
    exact ⟨r,fixed,chosen⟩
  · intro a
    obtain ⟨r,_,fixed,chosen⟩ := mixedRoute1 a
    exact ⟨r,fixed,chosen⟩
  · simpa only [rootedMixed,st_eq,frc_eq] using rootCase1Mixed
  · simpa only [secondCheck,st_eq,frc_eq,pos_eq] using rootCase1Pure

def rootCase2 : ℕ × List W := ⟨0x139ce318ce7394af39ce52ad694ad294a4eb5a52b4a5293, [
    ⟨0x7ffbffd7ffaafff5557ff000000000000000000003e05557e055f817e07e001f007c07c01f01f01f000000000000000001f80fc05f80abf01555f01f00000f8003e00f80f80ffd555ffd57ff5ffdffc00000000000000000000ffffffff00000000, 0x40000001000000842100000000210840000000, 0x1000000000000000000000000000000000000000000000, 0x1000000040000001000000842100000000210840000000, 0x3⟩,
    ⟨0x7ffbffd7ffaa0000000007ffaaabff8000000000039855579801c6071871855ce17387381cc1cc1cc00000000000000001c70e385c70ab0e00018e18f0aaac70031c0c70c70ffd555ffc0000000000157ff5ffdffc000000000ffff0000ffff0000, 0x2000000080000800008420000200002108000, 0x80000000000000000000000000000000000000000000, 0x80000002000000080000800008420000200002108000, 0x3⟩,
    ⟨0x7ffbffd00000fff5400007ffaa00002affe00000035454065455b5069469455ad06a46a45ab1ab1aa00000000000000001a4cd26524c02c995014994cca80a4caa930a4ca4cffd50000157ff000000157ff00000017ff7ff000ff00ff00ff00ff00, 0x100000004000040008001080010002000420, 0x4000000000000000000000000000000000000000000, 0x4000000100000004000040008001080010002000420, 0x3⟩,
    ⟨0x7ffbffc7ffa8fff5150007ffa8a8002a000bffbffbd351575355e4d7d37d355e8d7b37b35eadeade9c00000000000000019becdf19bea2b7d45537d3bea2a9beaa6fa9be9beffd45400150005ffdffd50005ffdffd7ff7ff7fffcfcfcfcfcfcfcfc, 0x4000000000001, 0x210000000000000000000000000000000000000000, 0x210000000000000000000000000004000000000001, 0x0⟩,
    ⟨0x7ff80007ffa0fff4140007ffa0a00028000bff8002d2414552516495d2592516895b25a256a9689698000000000000000192a895192a82a550512552aa82892aa24aa92a92affd05000140005ffc00140005ffc0017ff0007fff0f0f0f0f0f0f0f0, 0x8000000200002000401004000800100401, 0x200000000000000000000000000000000000000000, 0x200000008000000200002000401004000800100401, 0x3⟩,
    ⟨0x3ffc7ff88fff1110007ff888800220008003ff9d111135144e453913d144e853a13b14e84ea4e940000000000000001096c4b18962292c44512d1962228968a25a896896ffc44400110004001ffd10004001ffd0007ff7ffcccccccccccccccc, 0x400000010000100020084000040008021, 0x10000000000000000000000000000000000000000, 0x10000000400000010000100020084000040008021, 0x3⟩,
    ⟨0x7ff0000003ff80ffe3ffbff82f00002f000bc02f02f0013c04f04f015c15c16c0000000000000000ffe7ff4ffea9ffd554ffcffeaaa7fea9ffa7fe7fe001555ffd57ff5ffdffd57ff5ffdffd7ff7ff7ffaaaaaaaaaaaaaaaa, 0x20000000000000000000000000000000, 0x800000001084210000000000000210842108421, 0x800000021084210000000000000210842108421, 0x3⟩]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase2Stock : (rootCase2.2.map W.s).toFinset = openingStock true 1 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase2Mixed : rootedMixed bounds mixedKeys1 1 12 rootCase2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase2Pure : secondCheck bounds secondHash1 1 rootCase2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase2Reject (X : Ctx (PZ bounds) (lz 0) (mz 0) (pL (bounds.map fun _ => 16)) (tz 0))
    {V : Finset ℕ} {k : ℕ} (data : BinarySearch.StOk (PZ bounds) (tz 0) (lz 0) 12 1 rootCase2.1 rootCase2.2 V)
    (reps : ∀ w ∈ rootCase2.2, w.r = RZ [] 0 w.s) (cap : k ≤ 12)
    (live : Live Z0 (mz 0) (tz 0) k 1 V)
    (lower : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) ({x | RZ [] 0 x ≠ 0} ∪ (V : Set ℕ)))) : False := by
  have shape : V = openingStock true 1 2 := data.rep.2.symm.trans rootCase2Stock
  apply excludeSecondOpening (keep := mixedKeys1) X shape (by decide +kernel) data reps cap live lower
  · intro a b distinct
    obtain ⟨r,_,fixed,chosen⟩ := secondPairOrbit1 a b distinct
    exact ⟨r,fixed,chosen⟩
  · intro a
    obtain ⟨r,_,fixed,chosen⟩ := mixedRoute1 a
    exact ⟨r,fixed,chosen⟩
  · simpa only [rootedMixed,st_eq,frc_eq] using rootCase2Mixed
  · simpa only [secondCheck,st_eq,frc_eq,pos_eq] using rootCase2Pure

def firstCases01 : List (ℕ × List W) := [rootCase0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma firstCovered01 : rootBin bounds 1 first01 (frontierMissing firstCases01) = false := by decide +kernel

def firstCases12 : List (ℕ × List W) := [rootCase1, rootCase2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma firstCovered12 : rootBin bounds 1 first12 (frontierMissing firstCases12) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejectSpecificBinary (H : ℕ) (choose : H = first01 ∨ H = first12)
    (k0 : ℕ) (d : Bool) (x y : ℕ) (S U : Finset ℕ)
    (cap : k0+1 < 14) (stock : (S : Set ℕ) ⊆ WZ [] 0)
    (move : Bi Z0 d x y S U) (tail : Live Z0 (mz 0) (tz 0) k0 1 U)
    (lower : ∀ q < k0+1, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)))
    (hash : hb H (x+y) = true) : False := by
  rcases choose with rfl | rfl
  · apply excludeKnownFirst goodBounds cap (by decide) sound stock move tail lower hash firstCovered01
    intro z v U' selected X data reps k' room live min
    simp only [firstCases01,List.mem_singleton] at selected
    cases selected
    exact rootCase0Reject X data reps room live min
  · apply excludeKnownFirst goodBounds cap (by decide) sound stock move tail lower hash firstCovered12
    intro z v U' selected X data reps k' room live min
    simp only [firstCases12,List.mem_cons,List.not_mem_nil,or_false] at selected
    rcases selected with e | e
    · cases e
      exact rootCase1Reject X data reps room live min
    · cases e
      exact rootCase2Reject X data reps room live min

end Sign1

namespace Sign2

lemma stronger : ∀ e ∈ bounds, HasGrade (2-1) (e.1,e.2+1) := by
  intro e he
  have enough : 4 ≤ e.2 := by simpa using (List.mem_filter.mp he).2
  obtain ⟨row,hr,eq⟩ := List.mem_map.mp (List.mem_filter.mp he).1
  subst e
  have arithmetic : (gradedRow 2 row).2 + 1 = (gradedRow 1 row).2 := by
    simp only [gradedRow] at enough ⊢
    omega
  rw [arithmetic]
  exact Sign1.bank1_sound row hr

lemma spare : ∀ e ∈ bounds, e.2 + 1 ≤ 13-2 := by
  have check : bounds.all (fun e => decide (e.2+1 ≤ 13-2)) = true := by decide +kernel
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp check e he)

def rootWires : List W := avl (PZ bounds) (mz 0) (rawL [])
lemma rootWiresSize : rootWires.length = 6 := by decide +kernel

lemma negationCase0 :
    let w := rootWires[0]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

lemma negationCase1 :
    let w := rootWires[1]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

lemma negationCase2 :
    let w := rootWires[2]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

lemma negationCase3 :
    let w := rootWires[3]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma negationCase4 : negationBranch bounds 2 (rootWires[4]'(by rw [rootWiresSize]; decide)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma negationCase5 : negationBranch bounds 2 (rootWires[5]'(by rw [rootWiresSize]; decide)) = false := by decide +kernel

lemma unary : ∀ w ∈ avl (PZ bounds) (mz 0) (rawL []),
    (w.s = rawSample 0 ∨ w.s = rawSample 1) → negationBranch bounds 2 w = false := by
  intro w hw
  change w ∈ rootWires at hw
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
  have top : i < 6 := by simpa only [rootWiresSize] using hi
  interval_cases i
  · exact fun h => (negationCase0 h).elim
  · exact fun h => (negationCase1 h).elim
  · exact fun h => (negationCase2 h).elim
  · exact fun h => (negationCase3 h).elim
  · exact fun _ => negationCase4
  · exact fun _ => negationCase5

def rootCase0 : ℕ × List W := ⟨0x2739ce509ce738ca52946b5aceb59d673, [
    ⟨0x7ffbffd7ffaafff5557ff000000000000000000003e05557e055f817e07e001f007c07c01f01f01f000000000000000001f80fc05f80abf01555f01f00000f8003e00f80f80ffd555ffd57ff5ffdffc00000000000000000000ffffffff00000000, 0x800000400000210840000000, 0x20000000000000000000000000000000, 0x20000000800000400000210840000000, 0x3⟩,
    ⟨0x7ffbffd7ffaa0000000007ffaaabff8000000000039855579801c6071871855ce17387381cc1cc1cc00000000000000001c70e385c70ab0e00018e18f0aaac70031c0c70c70ffd555ffc0000000000157ff5ffdffc000000000ffff0000ffff0000, 0x40000020000200002108000, 0x1000000000000000000000000000000, 0x1000000040000020000200002108000, 0x3⟩,
    ⟨0x7ffbffd00000fff5400007ffaa00002affe00000035454065455b5069469455ad06a46a45ab1ab1aa00000000000000001a4cd26524c02c995014994cca80a4caa930a4ca4cffd50000157ff000000157ff00000017ff7ff000ff00ff00ff00ff00, 0x2000001000010002000420, 0x80000000000000000000000000000, 0x80000002000001000010002000420, 0x3⟩,
    ⟨0x7ff80007ffa0fff4140007ffa0a00028000bff8002d2414552516495d2592516895b25a256a9689698000000000000000192a895192a82a550512552aa82892aa24aa92a92affd05000140005ffc00140005ffc0017ff0007fff0f0f0f0f0f0f0f0, 0x100000080000800100401, 0x4000000000000000000000000000, 0x4000000100000080000800100401, 0x3⟩,
    ⟨0x3ffc7ff88fff1110007ff888800220008003ff9d111135144e453913d144e853a13b14e84ea4e940000000000000001096c4b18962292c44512d1962228968a25a896896ffc44400110004001ffd10004001ffd0007ff7ffcccccccccccccccc, 0x8000004000040008021, 0x200000000000000000000000000, 0x200000008000004000040008021, 0x3⟩,
    ⟨0x7ff0000003ff80ffe3ffbff82f00002f000bc02f02f0013c04f04f015c15c16c0000000000000000ffe7ff4ffea9ffd554ffcffeaaa7fea9ffa7fe7fe001555ffd57ff5ffdffd57ff5ffdffd7ff7ff7ffaaaaaaaaaaaaaaaa, 0x0, 0x10000000421084000000000000, 0x10000000421084000000000000, 0x3⟩,
    ⟨0x3ff80100000100004001001000040010010004004004000000000000000009644b08962092c44412c1962220968825a09609600044400110004001ffd10004001ffd0007ff7ff8888888888888888, 0x8000004000040008021, 0x0, 0x8000004000040008021, 0x0⟩]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase0Stock : (rootCase0.2.map W.s).toFinset = openingStock false 0 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase0Mixed : rootedMixed bounds mixedKeys0 2 12 rootCase0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase0Pure : secondCheck bounds secondHash0 2 rootCase0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase0Reject (X : Ctx (PZ bounds) (lz 0) (mz 0) (pL (bounds.map fun _ => 16)) (tz 0))
    {V : Finset ℕ} {k : ℕ} (data : BinarySearch.StOk (PZ bounds) (tz 0) (lz 0) 12 2 rootCase0.1 rootCase0.2 V)
    (reps : ∀ w ∈ rootCase0.2, w.r = RZ [] 0 w.s) (cap : k ≤ 12)
    (live : Live Z0 (mz 0) (tz 0) k 2 V)
    (lower : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) ({x | RZ [] 0 x ≠ 0} ∪ (V : Set ℕ)))) : False := by
  have shape : V = openingStock false 0 1 := data.rep.2.symm.trans rootCase0Stock
  apply excludeSecondOpening (keep := mixedKeys0) X shape (by decide +kernel) data reps cap live lower
  · intro a b distinct
    obtain ⟨r,_,fixed,chosen⟩ := secondPairOrbit0 a b distinct
    exact ⟨r,fixed,chosen⟩
  · intro a
    obtain ⟨r,_,fixed,chosen⟩ := mixedRoute0 a
    exact ⟨r,fixed,chosen⟩
  · simpa only [rootedMixed,st_eq,frc_eq] using rootCase0Mixed
  · simpa only [secondCheck,st_eq,frc_eq,pos_eq] using rootCase0Pure

def rootCase1 : ℕ × List W := ⟨0x2739ca519ce718ce738c6b59ceb39ce73, [
    ⟨0x7ffbffd7ffaafff5557ff000000000000000000003e05557e055f817e07e001f007c07c01f01f01f000000000000000001f80fc05f80abf01555f01f00000f8003e00f80f80ffd555ffd57ff5ffdffc00000000000000000000ffffffff00000000, 0x800000400000210840000000, 0x20000000000000000000000000000000, 0x20000000800000400000210840000000, 0x3⟩,
    ⟨0x7ffbffd7ffaa0000000007ffaaabff8000000000039855579801c6071871855ce17387381cc1cc1cc00000000000000001c70e385c70ab0e00018e18f0aaac70031c0c70c70ffd555ffc0000000000157ff5ffdffc000000000ffff0000ffff0000, 0x40000020000200002108000, 0x1000000000000000000000000000000, 0x1000000040000020000200002108000, 0x3⟩,
    ⟨0x7ffbffd00000fff5400007ffaa00002affe00000035454065455b5069469455ad06a46a45ab1ab1aa00000000000000001a4cd26524c02c995014994cca80a4caa930a4ca4cffd50000157ff000000157ff00000017ff7ff000ff00ff00ff00ff00, 0x2000001000010002000420, 0x80000000000000000000000000000, 0x80000002000001000010002000420, 0x3⟩,
    ⟨0x7ff80007ffa0fff4140007ffa0a00028000bff8002d2414552516495d2592516895b25a256a9689698000000000000000192a895192a82a550512552aa82892aa24aa92a92affd05000140005ffc00140005ffc0017ff0007fff0f0f0f0f0f0f0f0, 0x100000080000800100401, 0x4000000000000000000000000000, 0x4000000100000080000800100401, 0x3⟩,
    ⟨0x3ffc7ff88fff1110007ff888800220008003ff9d111135144e453913d144e853a13b14e84ea4e940000000000000001096c4b18962292c44512d1962228968a25a896896ffc44400110004001ffd10004001ffd0007ff7ffcccccccccccccccc, 0x8000004000040008021, 0x200000000000000000000000000, 0x200000008000004000040008021, 0x3⟩,
    ⟨0x7ff80fff0100007ff808000200008000000d001015040641190190406811a01a0468068069000000000000000010028011802028040410050820208028200a802802ffc04000100004000001000040000010000007ffc0c0c0c0c0c0c0c0, 0x108000084000840108421, 0x0, 0x108000084000840108421, 0x0⟩,
    ⟨0x7ff0000003ff80ffe3ffbff82f00002f000bc02f02f0013c04f04f015c15c16c0000000000000000ffe7ff4ffea9ffd554ffcffeaaa7fea9ffa7fe7fe001555ffd57ff5ffdffd57ff5ffdffd7ff7ff7ffaaaaaaaaaaaaaaaa, 0x0, 0x10000000421084000000000000, 0x10000000421084000000000000, 0x3⟩]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase1Stock : (rootCase1.2.map W.s).toFinset = openingStock false 1 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase1Mixed : rootedMixed bounds mixedKeys1 2 12 rootCase1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase1Pure : secondCheck bounds secondHash1 2 rootCase1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase1Reject (X : Ctx (PZ bounds) (lz 0) (mz 0) (pL (bounds.map fun _ => 16)) (tz 0))
    {V : Finset ℕ} {k : ℕ} (data : BinarySearch.StOk (PZ bounds) (tz 0) (lz 0) 12 2 rootCase1.1 rootCase1.2 V)
    (reps : ∀ w ∈ rootCase1.2, w.r = RZ [] 0 w.s) (cap : k ≤ 12)
    (live : Live Z0 (mz 0) (tz 0) k 2 V)
    (lower : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) ({x | RZ [] 0 x ≠ 0} ∪ (V : Set ℕ)))) : False := by
  have shape : V = openingStock false 1 2 := data.rep.2.symm.trans rootCase1Stock
  apply excludeSecondOpening (keep := mixedKeys1) X shape (by decide +kernel) data reps cap live lower
  · intro a b distinct
    obtain ⟨r,_,fixed,chosen⟩ := secondPairOrbit1 a b distinct
    exact ⟨r,fixed,chosen⟩
  · intro a
    obtain ⟨r,_,fixed,chosen⟩ := mixedRoute1 a
    exact ⟨r,fixed,chosen⟩
  · simpa only [rootedMixed,st_eq,frc_eq] using rootCase1Mixed
  · simpa only [secondCheck,st_eq,frc_eq,pos_eq] using rootCase1Pure

def rootCase2 : ℕ × List W := ⟨0x2739c6319ce7294e7394ab5a52b4a5293, [
    ⟨0x7ffbffd7ffaafff5557ff000000000000000000003e05557e055f817e07e001f007c07c01f01f01f000000000000000001f80fc05f80abf01555f01f00000f8003e00f80f80ffd555ffd57ff5ffdffc00000000000000000000ffffffff00000000, 0x800000400000210840000000, 0x20000000000000000000000000000000, 0x20000000800000400000210840000000, 0x3⟩,
    ⟨0x7ffbffd7ffaa0000000007ffaaabff8000000000039855579801c6071871855ce17387381cc1cc1cc00000000000000001c70e385c70ab0e00018e18f0aaac70031c0c70c70ffd555ffc0000000000157ff5ffdffc000000000ffff0000ffff0000, 0x40000020000200002108000, 0x1000000000000000000000000000000, 0x1000000040000020000200002108000, 0x3⟩,
    ⟨0x7ffbffd00000fff5400007ffaa00002affe00000035454065455b5069469455ad06a46a45ab1ab1aa00000000000000001a4cd26524c02c995014994cca80a4caa930a4ca4cffd50000157ff000000157ff00000017ff7ff000ff00ff00ff00ff00, 0x2000001000010002000420, 0x80000000000000000000000000000, 0x80000002000001000010002000420, 0x3⟩,
    ⟨0x7ffbffc7ffa8fff5150007ffa8a8002a000bffbffbd351575355e4d7d37d355e8d7b37b35eadeade9c00000000000000019becdf19bea2b7d45537d3bea2a9beaa6fa9be9beffd45400150005ffdffd50005ffdffd7ff7ff7fffcfcfcfcfcfcfcfc, 0x1, 0x4200000000000000000000000000, 0x4200000000000000000000000001, 0x0⟩,
    ⟨0x7ff80007ffa0fff4140007ffa0a00028000bff8002d2414552516495d2592516895b25a256a9689698000000000000000192a895192a82a550512552aa82892aa24aa92a92affd05000140005ffc00140005ffc0017ff0007fff0f0f0f0f0f0f0f0, 0x100000080000800100401, 0x4000000000000000000000000000, 0x4000000100000080000800100401, 0x3⟩,
    ⟨0x3ffc7ff88fff1110007ff888800220008003ff9d111135144e453913d144e853a13b14e84ea4e940000000000000001096c4b18962292c44512d1962228968a25a896896ffc44400110004001ffd10004001ffd0007ff7ffcccccccccccccccc, 0x8000004000040008021, 0x200000000000000000000000000, 0x200000008000004000040008021, 0x3⟩,
    ⟨0x7ff0000003ff80ffe3ffbff82f00002f000bc02f02f0013c04f04f015c15c16c0000000000000000ffe7ff4ffea9ffd554ffcffeaaa7fea9ffa7fe7fe001555ffd57ff5ffdffd57ff5ffdffd7ff7ff7ffaaaaaaaaaaaaaaaa, 0x0, 0x10000000421084000000000000, 0x10000000421084000000000000, 0x3⟩]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase2Stock : (rootCase2.2.map W.s).toFinset = openingStock true 1 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase2Mixed : rootedMixed bounds mixedKeys1 2 12 rootCase2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase2Pure : secondCheck bounds secondHash1 2 rootCase2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootCase2Reject (X : Ctx (PZ bounds) (lz 0) (mz 0) (pL (bounds.map fun _ => 16)) (tz 0))
    {V : Finset ℕ} {k : ℕ} (data : BinarySearch.StOk (PZ bounds) (tz 0) (lz 0) 12 2 rootCase2.1 rootCase2.2 V)
    (reps : ∀ w ∈ rootCase2.2, w.r = RZ [] 0 w.s) (cap : k ≤ 12)
    (live : Live Z0 (mz 0) (tz 0) k 2 V)
    (lower : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) ({x | RZ [] 0 x ≠ 0} ∪ (V : Set ℕ)))) : False := by
  have shape : V = openingStock true 1 2 := data.rep.2.symm.trans rootCase2Stock
  apply excludeSecondOpening (keep := mixedKeys1) X shape (by decide +kernel) data reps cap live lower
  · intro a b distinct
    obtain ⟨r,_,fixed,chosen⟩ := secondPairOrbit1 a b distinct
    exact ⟨r,fixed,chosen⟩
  · intro a
    obtain ⟨r,_,fixed,chosen⟩ := mixedRoute1 a
    exact ⟨r,fixed,chosen⟩
  · simpa only [rootedMixed,st_eq,frc_eq] using rootCase2Mixed
  · simpa only [secondCheck,st_eq,frc_eq,pos_eq] using rootCase2Pure

def firstCases01 : List (ℕ × List W) := [rootCase0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma firstCovered01 : rootBin bounds 2 first01 (frontierMissing firstCases01) = false := by decide +kernel

def firstCases12 : List (ℕ × List W) := [rootCase1, rootCase2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma firstCovered12 : rootBin bounds 2 first12 (frontierMissing firstCases12) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejectSpecificBinary (H : ℕ) (choose : H = first01 ∨ H = first12)
    (k0 : ℕ) (d : Bool) (x y : ℕ) (S U : Finset ℕ)
    (cap : k0+1 < 14) (stock : (S : Set ℕ) ⊆ WZ [] 0)
    (move : Bi Z0 d x y S U) (tail : Live Z0 (mz 0) (tz 0) k0 2 U)
    (lower : ∀ q < k0+1, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)))
    (hash : hb H (x+y) = true) : False := by
  rcases choose with rfl | rfl
  · apply excludeKnownFirst goodBounds cap (by decide) sound stock move tail lower hash firstCovered01
    intro z v U' selected X data reps k' room live min
    simp only [firstCases01,List.mem_singleton] at selected
    cases selected
    exact rootCase0Reject X data reps room live min
  · apply excludeKnownFirst goodBounds cap (by decide) sound stock move tail lower hash firstCovered12
    intro z v U' selected X data reps k' room live min
    simp only [firstCases12,List.mem_cons,List.not_mem_nil,or_false] at selected
    rcases selected with e | e
    · cases e
      exact rootCase1Reject X data reps room live min
    · cases e
      exact rootCase2Reject X data reps room live min

end Sign2

namespace Sign3

lemma stronger : ∀ e ∈ bounds, HasGrade (3-1) (e.1,e.2+1) := by
  intro e he
  have enough : 4 ≤ e.2 := by simpa using (List.mem_filter.mp he).2
  obtain ⟨row,hr,eq⟩ := List.mem_map.mp (List.mem_filter.mp he).1
  subst e
  have arithmetic : (gradedRow 3 row).2 + 1 = (gradedRow 2 row).2 := by
    simp only [gradedRow] at enough ⊢
    omega
  rw [arithmetic]
  exact Sign2.bank1_sound row hr

lemma spare : ∀ e ∈ bounds, e.2 + 1 ≤ 13-3 := by
  have check : bounds.all (fun e => decide (e.2+1 ≤ 13-3)) = true := by decide +kernel
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp check e he)

def rootWires : List W := avl (PZ bounds) (mz 0) (rawL [])
lemma rootWiresSize : rootWires.length = 6 := by decide +kernel

lemma negationCase0 :
    let w := rootWires[0]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

lemma negationCase1 :
    let w := rootWires[1]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

lemma negationCase2 :
    let w := rootWires[2]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

lemma negationCase3 :
    let w := rootWires[3]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma negationCase4 : negationBranch bounds 3 (rootWires[4]'(by rw [rootWiresSize]; decide)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma negationCase5 : negationBranch bounds 3 (rootWires[5]'(by rw [rootWiresSize]; decide)) = false := by decide +kernel

lemma unary : ∀ w ∈ avl (PZ bounds) (mz 0) (rawL []),
    (w.s = rawSample 0 ∨ w.s = rawSample 1) → negationBranch bounds 3 w = false := by
  intro w hw
  change w ∈ rootWires at hw
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
  have top : i < 6 := by simpa only [rootWiresSize] using hi
  interval_cases i
  · exact fun h => (negationCase0 h).elim
  · exact fun h => (negationCase1 h).elim
  · exact fun h => (negationCase2 h).elim
  · exact fun h => (negationCase3 h).elim
  · exact fun _ => negationCase4
  · exact fun _ => negationCase5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma binary01 : BinarySearch.chk [] bounds 0 13 3 first01 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma binary12 : BinarySearch.chk [] bounds 0 13 3 first12 0 = false := by decide +kernel

end Sign3

namespace Sign4

def empty : List (ℕ × ℕ) := []

lemma emptySound : ∀ e ∈ empty, HasGrade 4 (gradedRow 4 e) := by simp [empty]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_0_grade_check : pins4_0.all (gradeTest 4 empty) = true := by decide +kernel

lemma pins4_0_grade_sound : ∀ e ∈ pins4_0, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins4_0_sound emptySound pins4_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_1_grade_check : pins4_1.all (gradeTest 4 empty) = true := by decide +kernel

lemma pins4_1_grade_sound : ∀ e ∈ pins4_1, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins4_1_sound emptySound pins4_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_2_grade_check : pins4_2.all (gradeTest 4 empty) = true := by decide +kernel

lemma pins4_2_grade_sound : ∀ e ∈ pins4_2, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins4_2_sound emptySound pins4_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_3_grade_check : pins4_3.all (gradeTest 4 empty) = true := by decide +kernel

lemma pins4_3_grade_sound : ∀ e ∈ pins4_3, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins4_3_sound emptySound pins4_3_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins4_4_grade_check : pins4_4.all (gradeTest 4 empty) = true := by decide +kernel

lemma pins4_4_grade_sound : ∀ e ∈ pins4_4, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins4_4_sound emptySound pins4_4_grade_check

def bank4 := ((empty ++ (pins4_0 ++ pins4_1)) ++ (pins4_2 ++ (pins4_3 ++ pins4_4)))

lemma bank4_sound : ∀ e ∈ bank4, HasGrade 4 (gradedRow 4 e) :=
  (joinGrades (joinGrades emptySound (joinGrades pins4_0_grade_sound pins4_1_grade_sound)) (joinGrades pins4_2_grade_sound (joinGrades pins4_3_grade_sound pins4_4_grade_sound)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_0_grade_check : pins3_0.all (gradeTest 4 bank4) = true := by decide +kernel

lemma pins3_0_grade_sound : ∀ e ∈ pins3_0, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins3_0_sound bank4_sound pins3_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_1_grade_check : pins3_1.all (gradeTest 4 bank4) = true := by decide +kernel

lemma pins3_1_grade_sound : ∀ e ∈ pins3_1, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins3_1_sound bank4_sound pins3_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_2_grade_check : pins3_2.all (gradeTest 4 bank4) = true := by decide +kernel

lemma pins3_2_grade_sound : ∀ e ∈ pins3_2, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins3_2_sound bank4_sound pins3_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_3_grade_check : pins3_3.all (gradeTest 4 bank4) = true := by decide +kernel

lemma pins3_3_grade_sound : ∀ e ∈ pins3_3, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins3_3_sound bank4_sound pins3_3_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_4_grade_check : pins3_4.all (gradeTest 4 bank4) = true := by decide +kernel

lemma pins3_4_grade_sound : ∀ e ∈ pins3_4, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins3_4_sound bank4_sound pins3_4_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins3_5_grade_check : pins3_5.all (gradeTest 4 bank4) = true := by decide +kernel

lemma pins3_5_grade_sound : ∀ e ∈ pins3_5, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins3_5_sound bank4_sound pins3_5_grade_check

def bank3 := ((bank4 ++ (pins3_0 ++ pins3_1)) ++ ((pins3_2 ++ pins3_3) ++ (pins3_4 ++ pins3_5)))

lemma bank3_sound : ∀ e ∈ bank3, HasGrade 4 (gradedRow 4 e) :=
  (joinGrades (joinGrades bank4_sound (joinGrades pins3_0_grade_sound pins3_1_grade_sound)) (joinGrades (joinGrades pins3_2_grade_sound pins3_3_grade_sound) (joinGrades pins3_4_grade_sound pins3_5_grade_sound)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_0_grade_check : pins2_0.all (gradeTest 4 bank3) = true := by decide +kernel

lemma pins2_0_grade_sound : ∀ e ∈ pins2_0, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins2_0_sound bank3_sound pins2_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_1_grade_check : pins2_1.all (gradeTest 4 bank3) = true := by decide +kernel

lemma pins2_1_grade_sound : ∀ e ∈ pins2_1, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins2_1_sound bank3_sound pins2_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_2_grade_check : pins2_2.all (gradeTest 4 bank3) = true := by decide +kernel

lemma pins2_2_grade_sound : ∀ e ∈ pins2_2, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins2_2_sound bank3_sound pins2_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins2_3_grade_check : pins2_3.all (gradeTest 4 bank3) = true := by decide +kernel

lemma pins2_3_grade_sound : ∀ e ∈ pins2_3, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins2_3_sound bank3_sound pins2_3_grade_check

def bank2 := ((bank3 ++ pins2_0) ++ (pins2_1 ++ (pins2_2 ++ pins2_3)))

lemma bank2_sound : ∀ e ∈ bank2, HasGrade 4 (gradedRow 4 e) :=
  (joinGrades (joinGrades bank3_sound pins2_0_grade_sound) (joinGrades pins2_1_grade_sound (joinGrades pins2_2_grade_sound pins2_3_grade_sound)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_0_grade_check : pins1_0.all (gradeTest 4 bank2) = true := by decide +kernel

lemma pins1_0_grade_sound : ∀ e ∈ pins1_0, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins1_0_sound bank2_sound pins1_0_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_1_grade_check : pins1_1.all (gradeTest 4 bank2) = true := by decide +kernel

lemma pins1_1_grade_sound : ∀ e ∈ pins1_1, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins1_1_sound bank2_sound pins1_1_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_2_grade_check : pins1_2.all (gradeTest 4 bank2) = true := by decide +kernel

lemma pins1_2_grade_sound : ∀ e ∈ pins1_2, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins1_2_sound bank2_sound pins1_2_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_3_grade_check : pins1_3.all (gradeTest 4 bank2) = true := by decide +kernel

lemma pins1_3_grade_sound : ∀ e ∈ pins1_3, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins1_3_sound bank2_sound pins1_3_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_4_grade_check : pins1_4.all (gradeTest 4 bank2) = true := by decide +kernel

lemma pins1_4_grade_sound : ∀ e ∈ pins1_4, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins1_4_sound bank2_sound pins1_4_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_5_grade_check : pins1_5.all (gradeTest 4 bank2) = true := by decide +kernel

lemma pins1_5_grade_sound : ∀ e ∈ pins1_5, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins1_5_sound bank2_sound pins1_5_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_6_grade_check : pins1_6.all (gradeTest 4 bank2) = true := by decide +kernel

lemma pins1_6_grade_sound : ∀ e ∈ pins1_6, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins1_6_sound bank2_sound pins1_6_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_7_grade_check : pins1_7.all (gradeTest 4 bank2) = true := by decide +kernel

lemma pins1_7_grade_sound : ∀ e ∈ pins1_7, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins1_7_sound bank2_sound pins1_7_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_8_grade_check : pins1_8.all (gradeTest 4 bank2) = true := by decide +kernel

lemma pins1_8_grade_sound : ∀ e ∈ pins1_8, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins1_8_sound bank2_sound pins1_8_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_9_grade_check : pins1_9.all (gradeTest 4 bank2) = true := by decide +kernel

lemma pins1_9_grade_sound : ∀ e ∈ pins1_9, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins1_9_sound bank2_sound pins1_9_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_10_grade_check : pins1_10.all (gradeTest 4 bank2) = true := by decide +kernel

lemma pins1_10_grade_sound : ∀ e ∈ pins1_10, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins1_10_sound bank2_sound pins1_10_grade_check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pins1_11_grade_check : pins1_11.all (gradeTest 4 bank2) = true := by decide +kernel

lemma pins1_11_grade_sound : ∀ e ∈ pins1_11, HasGrade 4 (gradedRow 4 e) :=
  addGrades pins1_11_sound bank2_sound pins1_11_grade_check

def bank1 := (((bank2 ++ (pins1_0 ++ pins1_1)) ++ (pins1_2 ++ (pins1_3 ++ pins1_4))) ++ ((pins1_5 ++ (pins1_6 ++ pins1_7)) ++ ((pins1_8 ++ pins1_9) ++ (pins1_10 ++ pins1_11))))

lemma bank1_sound : ∀ e ∈ bank1, HasGrade 4 (gradedRow 4 e) :=
  (joinGrades (joinGrades (joinGrades bank2_sound (joinGrades pins1_0_grade_sound pins1_1_grade_sound)) (joinGrades pins1_2_grade_sound (joinGrades pins1_3_grade_sound pins1_4_grade_sound))) (joinGrades (joinGrades pins1_5_grade_sound (joinGrades pins1_6_grade_sound pins1_7_grade_sound)) (joinGrades (joinGrades pins1_8_grade_sound pins1_9_grade_sound) (joinGrades pins1_10_grade_sound pins1_11_grade_sound))))

def bounds : List (ℕ × ℕ) := (bank1.map (gradedRow 4)).filter (fun e => decide (3 ≤ e.2))

lemma sound : ∀ e ∈ bounds, HasGrade 4 e := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter he)
  exact bank1_sound a ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma goodBounds : pOk 0 bounds = true := by decide +kernel


lemma stronger : ∀ e ∈ bounds, HasGrade (4-1) (e.1,e.2+1) := by
  intro e he
  have enough : 3 ≤ e.2 := by simpa using (List.mem_filter.mp he).2
  obtain ⟨row,hr,eq⟩ := List.mem_map.mp (List.mem_filter.mp he).1
  subst e
  have arithmetic : (gradedRow 4 row).2 + 1 = (gradedRow 3 row).2 := by
    simp only [gradedRow] at enough ⊢
    omega
  rw [arithmetic]
  exact Sign3.bank1_sound row hr

lemma spare : ∀ e ∈ bounds, e.2 + 1 ≤ 13-4 := by
  have check : bounds.all (fun e => decide (e.2+1 ≤ 13-4)) = true := by decide +kernel
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp check e he)

def rootWires : List W := avl (PZ bounds) (mz 0) (rawL [])
lemma rootWiresSize : rootWires.length = 6 := by decide +kernel

lemma negationCase0 :
    let w := rootWires[0]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

lemma negationCase1 :
    let w := rootWires[1]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

lemma negationCase2 :
    let w := rootWires[2]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

lemma negationCase3 :
    let w := rootWires[3]'(by rw [rootWiresSize]; decide)
    ¬ (w.s = rawSample 0 ∨ w.s = rawSample 1) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma negationCase4 : negationBranch bounds 4 (rootWires[4]'(by rw [rootWiresSize]; decide)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma negationCase5 : negationBranch bounds 4 (rootWires[5]'(by rw [rootWiresSize]; decide)) = false := by decide +kernel

lemma unary : ∀ w ∈ avl (PZ bounds) (mz 0) (rawL []),
    (w.s = rawSample 0 ∨ w.s = rawSample 1) → negationBranch bounds 4 w = false := by
  intro w hw
  change w ∈ rootWires at hw
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
  have top : i < 6 := by simpa only [rootWiresSize] using hi
  interval_cases i
  · exact fun h => (negationCase0 h).elim
  · exact fun h => (negationCase1 h).elim
  · exact fun h => (negationCase2 h).elim
  · exact fun h => (negationCase3 h).elim
  · exact fun _ => negationCase4
  · exact fun _ => negationCase5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma binary01 : BinarySearch.chk [] bounds 0 13 4 first01 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma binary12 : BinarySearch.chk [] bounds 0 13 4 first12 0 = false := by decide +kernel

end Sign4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma large5 : chk [] rt 0 13 5 FF 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma large6 : chk [] rt 0 13 6 FF 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma large7 : chk [] rt 0 13 7 FF 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma large8 : chk [] rt 0 13 8 FF 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma large9 : chk [] rt 0 13 9 FF 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma large10 : chk [] rt 0 13 10 FF 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma large11 : chk [] rt 0 13 11 FF 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma large12 : chk [] rt 0 13 12 FF 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma large13 : chk [] rt 0 13 13 FF 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positiveRoot {k t : ℕ} {S : Finset ℕ} (budget : k < 14) (withNot : 0 < t)
    (stock : (S : Set ℕ) ⊆ WZ [] 0) (live : Live Z0 (mz 0) (tz 0) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  have min : Min Z0 (mz 0) (tz 0) k t S := ⟨live,fun j hj h => lower j hj (h.mono le_rfl (C_mono stock))⟩
  have cap : t ≤ 13 := by have := min.size.2; omega
  have ordinary (check : chk [] rt 0 13 t FF 1 = false) : False :=
    imp_of_live (L := 14) (Or.inl rfl) root_p (by decide) ir budget
      (fun x hx => Or.inl (stock hx)) live lower (Or.inr (one check))
  interval_cases t
  · exact rootFromRepresentativesCore Sign1.goodBounds budget Sign1.sound (by omega) (by omega) stock live lower
      Sign1.unary first01_correct first12_correct Sign1.rejectSpecificBinary
  · exact rootFromRepresentativesCore Sign2.goodBounds budget Sign2.sound (fun _ => Sign2.stronger) (fun _ => Sign2.spare) stock live lower
      Sign2.unary first01_correct first12_correct Sign2.rejectSpecificBinary
  · exact rootFromRepresentatives Sign3.goodBounds budget Sign3.sound (fun _ => Sign3.stronger) (fun _ => Sign3.spare) stock live lower
      Sign3.unary first01_correct first12_correct Sign3.binary01 Sign3.binary12
  · exact rootFromRepresentatives Sign4.goodBounds budget Sign4.sound (fun _ => Sign4.stronger) (fun _ => Sign4.spare) stock live lower
      Sign4.unary first01_correct first12_correct Sign4.binary01 Sign4.binary12
  · exact ordinary large5
  · exact ordinary large6
  · exact ordinary large7
  · exact ordinary large8
  · exact ordinary large9
  · exact ordinary large10
  · exact ordinary large11
  · exact ordinary large12
  · exact ordinary large13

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
def f (x : Fin 6 → Bool) : Bool := ((((((((((((x 0 && x 1) && x 2) || ((x 0 && x 1) && x 3)) || ((x 0 && x 2) && x 3)) || ((x 0 && x 1) && x 4)) || ((x 0 && x 2) && x 4)) || ((x 0 && x 3) && x 4)) || ((x 0 && x 1) && x 5)) || ((x 0 && x 2) && x 5)) || ((x 0 && x 3) && x 5)) || ((x 0 && x 4) && x 5)) || ((((x 1 && x 2) && x 3) && x 4) && x 5))
def EF : ℕ := ((((((((((((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 2 0) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 3 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 3 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 5 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 5 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 3 0) &&& rawP.getD 5 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 4 0) &&& rawP.getD 5 0)) ||| ((((rawP.getD 1 0 &&& rawP.getD 2 0) &&& rawP.getD 3 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 6 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 6 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 6 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
lemma ex_sol_not {T : ℕ} (m : ℕ) (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),
    (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ g ∈ gs, g.op = GateOp.not) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    Sol Z0 m T (gs.length - 1) S ∨ ∃ t, 1 ≤ t ∧ ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T gs.length t S0 := by
  induction gs with
  | nil => intro _ _ _ _ _ _ hnot; simp at hnot
  | cons g gs ih =>
    intro w S hw h0 hm hg hnot hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have hwm_stay : gv m w g ∈ S → ∀ x ∈ w ++ [gv m w g], x ∈ S := fun h x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact hw x hx; exact h
    have hwm_ins : ∀ x ∈ w ++ [gv m w g], x ∈ insert (gv m w g) S := fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact Or.inr (hw x hx); exact Or.inl rfl
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · have hnot' : ∃ g' ∈ gs, g'.op = GateOp.not := by
        rcases hnot with ⟨g', hg', ho⟩; simp only [List.mem_cons] at hg'; rcases hg' with rfl | hg'; simp at ho; exact ⟨g', hg', ho⟩
      match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and, []⟩]) S (hwm_stay hm) h0 hm hgs hT)
      | [i] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and, [i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
      | i :: j :: _ =>
        rcases ih (w ++ [gv m w ⟨.and, i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs | ⟨t, ht, S1, hS1, hl1⟩
        · exact Or.inl ((Sol.bi (d := false) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs <;> simp at hnot' ⊢) subset_rfl)
        · by_cases hz : op false (w.getD i 0) (w.getD j 0) ∈ S1
          · by_cases hab : w.getD i 0 = w.getD j 0
            · have hsub : (S1 : Set ℕ) ⊆ S := fun x hx => (hS1 hx).elim (fun e => by subst e; rw [hab, op_self]; exact rd j) id
              exact Or.inl (hl1.sol.mono le_rfl hsub)
            · refine Or.inr ⟨t, ht, insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))), ?_, Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
              intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨h1, h2⟩; exact rd i; exact rd j; exact (hS1 h1).resolve_left h2
          · exact Or.inl (hl1.sol.mono le_rfl (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))
    · have hnot' : ∃ g' ∈ gs, g'.op = GateOp.not := by
        rcases hnot with ⟨g', hg', ho⟩; simp only [List.mem_cons] at hg'; rcases hg' with rfl | hg'; simp at ho; exact ⟨g', hg', ho⟩
      match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or, []⟩]) S (hwm_stay h0) h0 hm hgs hT)
      | [i] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or, [i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
      | i :: j :: _ =>
        rcases ih (w ++ [gv m w ⟨.or, i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs | ⟨t, ht, S1, hS1, hl1⟩
        · exact Or.inl ((Sol.bi (d := true) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs <;> simp at hnot' ⊢) subset_rfl)
        · by_cases hz : op true (w.getD i 0) (w.getD j 0) ∈ S1
          · by_cases hab : w.getD i 0 = w.getD j 0
            · have hsub : (S1 : Set ℕ) ⊆ S := fun x hx => (hS1 hx).elim (fun e => by subst e; rw [hab, op_self]; exact rd j) id
              exact Or.inl (hl1.sol.mono le_rfl hsub)
            · refine Or.inr ⟨t, ht, insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))), ?_, Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
              intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨h1, h2⟩; exact rd i; exact rd j; exact (hS1 h1).resolve_left h2
          · exact Or.inl (hl1.sol.mono le_rfl (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))
    · match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.not, []⟩]) S (hwm_stay hm) h0 hm hgs hT)
      | i :: _ =>
        have go := ex_sol m gs (w ++ [gv m w ⟨.not, i :: _⟩]) (insert (w.getD i 0 ^^^ m) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hT
        obtain ⟨k, hk, t, S1, hS1, hl1⟩ := go.live
        by_cases hz : w.getD i 0 ^^^ m ∈ S1
        · have hsub : ((insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m)) : Finset ℕ) : Set ℕ) ⊆ S := by
            intro x hx; simp at hx; rcases hx with rfl | ⟨h1, h2⟩; exact rd i; exact (hS1 h1).resolve_left h2
          have hlu : Live Z0 m T (k + 1) (t + 1) (insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m))) := Live.un (by rwa [Finset.insert_erase hz])
          by_cases hkeq : k = gs.length
          · subst hkeq; exact Or.inr ⟨t + 1, by omega, _, hsub, hlu⟩
          · exact Or.inl (hlu.sol.mono (by simp; omega) hsub)
        · exact Or.inl (hl1.sol.mono (by simp; omega) (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))

theorem bridge_not (gates : List Gate) (o : ℕ) (hD : FanInTwo ⟨gates, o⟩) (hnot : ∃ g ∈ gates, g.op = GateOp.not)
    (hf : ∀ y : Fin 6 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) (gates.length - 1) (C (mz 0) (WZ [] 0)) ∨
    ∃ t, 1 ≤ t ∧ ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ C (mz 0) (WZ [] 0) ∧ Live Z0 (mz 0) (tz 0) gates.length t S0 := by
  let row : ℕ → Fin 6 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by intro x hx; simp only [init, List.mem_map] at hx; obtain ⟨w, _, rfl⟩ := hx; rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by intro x hx; simp only [init, List.mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx; exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by intro k hk; simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]; rw [row_list]
  have hout : (ex (mz 0) gates init).getD o 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) o
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1; rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]; rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn (row k))).getD o false = f (row k) at h
      rw [h]; exact (f_bit k).symm
  exact ex_sol_not (mz 0) gates init (C (mz 0) (WZ [] 0)) hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) hD hnot ⟨o, hout⟩

section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target : (Fin 6 → Bool) → Bool := fun x => Nat.testBit (3937053352 * 2 ^ 32 + 2863179904) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem f_target : ∀ x : Fin 6 → Bool, f x = target x := by
  decide +kernel

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [16, 5]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [17, 18]⟩], 19⟩

theorem witness_mono : Monotone2 witness := by
  simp [Monotone2, witness]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

lemma liveMonotone {m T k t : ℕ} {S : Finset ℕ} (live : Live Z0 m T k t S) :
    ∀ (w : List ℕ), t = 0 → (∀ x ∈ S, x ∈ w) →
      ∃ (gs : List Gate) (out : ℕ), gs.length = k ∧
        (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        (ex m gs w).getD out 0 = T := by
  induction live with
  | stop =>
    intro w _ includes
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (includes T (by simp))
    refine ⟨[], i, rfl, by simp, ?_⟩
    simpa only [ex, List.foldl_nil, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some] using hget
  | un => intro w hzero; omega
  | @bi k t d a b U _ _ _ ih =>
    intro w hzero includes
    have ha : a ∈ w := includes a (by simp)
    have hb : b ∈ w := includes b (by simp)
    obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hb
    let gate : Gate := ⟨bif d then GateOp.or else GateOp.and, [i,j]⟩
    have ev : gv m w gate = op d a b := by
      cases d <;> simp [gate, gv, op, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, ei, ej]
    obtain ⟨gs, out, len, mono, done⟩ := ih (w ++ [gv m w gate]) hzero (by
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp [ev]
      · exact List.mem_append_left _ (includes x (by simp [hx])))
    refine ⟨gate :: gs, out, by simp [len], ?_, done⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · cases d <;> simp [gate]
    · exact mono _ hg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allRows : ∀ x : Fin 6 → Bool, ∃ i : Fin 64, (mz 0).testBit i.val = true ∧
    (fun v : Fin 6 => (rawP.getD v.val 0).testBit i.val) = x := by
  decide +kernel

lemma monotoneFromLive {k : ℕ} {S : Finset ℕ}
    (inputs : (S : Set ℕ) ⊆ WZ [] 0) (live : Live Z0 (mz 0) (tz 0) k 0 S) :
    ∃ D : Circuit, Monotone2 D ∧ D.size = k ∧
      ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = target x := by
  let w := rawP.map (· &&& mz 0)
  obtain ⟨gs, out, size, mono, ev⟩ := liveMonotone live w rfl (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := inputs hx
    refine List.mem_map.mpr ⟨a, ?_, rfl⟩
    simpa [rawL] using ha)
  have hg : FanInTwo ⟨gs,out⟩ := by
    intro g hm
    obtain ⟨op, len⟩ := mono g hm
    exact ⟨op.elim Or.inl (fun h => Or.inr (Or.inl h)), len⟩
  refine ⟨⟨gs,out⟩, ?_, size, ?_⟩
  · intro g hmem
    obtain ⟨op,hlen⟩ := mono g hmem
    rcases op with h | h <;> simp [h,hlen]
  · intro x
    obtain ⟨i, hi, row⟩ := allRows x
    have wbits : w.map (fun a => a.testBit i.val) = List.ofFn x := by
      simp only [w, List.map_map, Function.comp_def, Nat.testBit_and, hi, Bool.and_true]
      rw [← row_list, row]
    have hout := congrArg (fun a : ℕ => a.testBit i.val) ev
    change ((ex (mz 0) gs w).getD out 0).testBit i.val = (tz 0).testBit i.val at hout
    rw [← getD_map, ex_bit (mz 0) hi gs w hg, wbits] at hout
    change (Circuit.eval ⟨gs,out⟩ (List.ofFn x)) = (tz 0).testBit i.val at hout
    have hf := congrArg (fun a : ℕ => a.testBit i.val) EF_ok
    simp only [Nat.testBit_and, hi, Bool.and_true, f_bit, row] at hf
    exact hout.trans (hf.symm.trans (f_target x))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma minimalMonotone (s : ℕ) (h : HasCircuitSize 6 target s)
    (positive : ∀ {k t : ℕ} {S : Finset ℕ}, k < 14 → 0 < t →
      (S : Set ℕ) ⊆ WZ [] 0 → Live Z0 (mz 0) (tz 0) k t S →
      (∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) → False) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧
      ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = target x := by
  classical
  by_cases whole : 14 ≤ s
  · exact ⟨witness, witness_mono, whole, witness_eval⟩
  obtain ⟨D, valid, budget, computes⟩ := h
  obtain ⟨gates,o⟩ := D
  change gates.length ≤ s at budget
  by_cases none : ¬ ∃ g ∈ gates, g.op = GateOp.not
  · refine ⟨⟨gates,o⟩,?_,budget,computes⟩
    intro g hg
    obtain ⟨op,len⟩ := valid g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢
    rcases op with a | b | n
    · exact ⟨Or.inl a,len⟩
    · exact ⟨Or.inr b,len⟩
    · exact (none ⟨g,hg,n⟩).elim
  have notGate : ∃ g ∈ gates, g.op = GateOp.not := not_not.mp none
  let U := C (mz 0) (WZ [] 0)
  have known : Sol Z0 (mz 0) (tz 0) gates.length U := by
    rcases bridge_not gates o valid notGate (fun x => (computes x).trans (f_target x).symm) with small | ⟨t,_,S,sub,hl⟩
    · exact small.mono (Nat.sub_le gates.length 1) subset_rfl
    · exact hl.sol.mono le_rfl sub
  have has : ∃ q, Sol Z0 (mz 0) (tz 0) q U := ⟨gates.length, known⟩
  have least : Nat.find has ≤ gates.length := Nat.find_min' has known
  obtain ⟨k, hk, t, S, sub, hl⟩ := (Nat.find_spec has).live
  have kmin : k = Nat.find has :=
    le_antisymm hk (Nat.find_min' has (hl.sol.mono le_rfl sub))
  have lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j U :=
    fun j hj => Nat.find_min has (kmin ▸ hj)
  have isMin : Min Z0 (mz 0) (tz 0) k t S := ⟨hl, fun j hj smaller =>
    lower j hj (smaller.mono le_rfl (by
      rintro x (hx | hx)
      · exact sub hx
      · exact Or.inr hx))⟩
  have bounded : ∀ x ∈ S, x &&& mz 0 = x := by
    intro x hx
    rcases sub hx with ⟨w,_,rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h
      rcases h with rfl | rfl <;> simp
  have bits : tz 0 &&& mz 0 = tz 0 := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have nonzero : tz 0 ≠ 0 := by decide +kernel
  have nonfull : tz 0 ≠ mz 0 := by decide +kernel
  obtain ⟨nozero, nofull⟩ := isMin.proper bits nonzero nonfull bounded
  have hs : (S : Set ℕ) ⊆ WZ [] 0 := by
    intro x hx
    rcases sub hx with known | h
    · exact known
    · simp at h
      rcases h with rfl | rfl
      · exact ((nozero hx).elim)
      · exact ((nofull hx).elim)
  cases t with
  | zero =>
    obtain ⟨C, mono, size, ev⟩ := monotoneFromLive hs hl
    exact ⟨C, mono, by omega, ev⟩
  | succ t =>
    exact (positive (by omega) (by omega) hs hl lower).elim

end sixin
end PEqualNP.Outside.L_meta_90311_aux


namespace PEqualNP.Outside.L_meta_90311_aux.Dual

open PEqualNP.CircuitLowerBounds

def dualGate (k : ℕ) : Gate → Gate
  | ⟨GateOp.and, l⟩ => if l.all (fun i => decide (i < k)) then ⟨GateOp.or, l⟩ else ⟨GateOp.and, []⟩
  | ⟨GateOp.or, l⟩ => ⟨GateOp.and, l.filter (fun i => decide (i < k))⟩
  | ⟨GateOp.not, l⟩ => if l.headD k < k then ⟨GateOp.not, l⟩ else ⟨GateOp.or, []⟩
  | ⟨GateOp.mod m, l⟩ => ⟨GateOp.mod m, l⟩
  | ⟨GateOp.maj, l⟩ => ⟨GateOp.maj, l⟩

def dualList : ℕ → List Gate → List Gate
  | _, [] => []
  | k, g :: gs => dualGate k g :: dualList (k + 1) gs

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma getD_snoc_lt (L : List Bool) (v : Bool) (j : ℕ) (hj : j < L.length) :
    (L ++ [v]).getD j false = L.getD j false := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj,
    List.getElem_append_left hj]

lemma getD_snoc_eq (L : List Bool) (v : Bool) (k : ℕ) (hk : L.length = k) :
    (L ++ [v]).getD k false = v := by
  subst hk
  simp

lemma any_neg (l : List ℕ) (k : ℕ) (W W' : List Bool)
    (hneg : ∀ i < k, W'.getD i false = !(W.getD i false)) (hl : ∀ i ∈ l, i < k) :
    (l.map fun i => W'.getD i false).any id = !((l.map fun i => W.getD i false).all id) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.any_cons, List.all_cons, id_eq]
    rw [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)), hneg a (hl a List.mem_cons_self)]
    cases W.getD a false <;> simp

lemma all_neg (l : List ℕ) (k : ℕ) (W W' : List Bool)
    (hneg : ∀ i < k, W'.getD i false = !(W.getD i false))
    (hbig : ∀ i, k ≤ i → W.getD i false = false) :
    ((l.filter fun i => decide (i < k)).map fun i => W'.getD i false).all id =
      !((l.map fun i => W.getD i false).any id) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a < k
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      simp only [List.map_cons, List.any_cons, List.all_cons, id_eq]
      rw [ih, hneg a ha]
      cases W.getD a false <;> simp
    · rw [List.filter_cons_of_neg (by simpa using ha)]
      simp only [List.map_cons, List.any_cons, id_eq]
      rw [ih, hbig a (by omega)]
      simp

lemma gate_dual (k : ℕ) (g : Gate)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (W W' : List Bool) (hW : W.length = k)
    (hneg : ∀ i < k, W'.getD i false = !(W.getD i false)) :
    (dualGate k g).op.eval ((dualGate k g).inputs.map fun i => W'.getD i false) =
      !(g.op.eval (g.inputs.map fun i => W.getD i false)) := by
  have hbig : ∀ i, k ≤ i → W.getD i false = false := by
    intro i hi
    rw [List.getD_eq_default _ _ (by omega)]
  obtain ⟨op, l⟩ := g
  simp only at hg
  rcases hg with h | h | h <;> subst h
  · by_cases hall : l.all (fun i => decide (i < k)) = true
    · simp only [dualGate, hall, if_true, GateOp.eval]
      apply any_neg l k W W' hneg
      intro i hi
      rw [List.all_eq_true] at hall
      simpa using hall i hi
    · simp only [dualGate, hall, GateOp.eval]
      simp only [Bool.false_eq_true, if_false, List.map_nil, List.all_nil]
      have hex : ∃ i ∈ l, ¬ i < k := by
        simp only [List.all_eq_true, decide_eq_true_eq, not_forall] at hall
        obtain ⟨i, hi, hik⟩ := hall
        exact ⟨i, hi, hik⟩
      obtain ⟨i, hi, hik⟩ := hex
      have hf : (l.map fun i => W.getD i false).all id = false := by
        rw [Bool.eq_false_iff]
        intro hcon
        rw [List.all_eq_true] at hcon
        have h1 := hcon (W.getD i false) (List.mem_map_of_mem hi)
        rw [hbig i (by omega)] at h1
        simp at h1
      rw [hf]
      rfl
  · simp only [dualGate, GateOp.eval]
    exact all_neg l k W W' hneg hbig
  · cases l with
    | nil =>
      simp [dualGate, GateOp.eval]
    | cons a t =>
      by_cases ha : a < k
      · simp only [dualGate, List.headD_cons, ha, if_true, GateOp.eval, List.map_cons]
        rw [hneg a ha]
      · simp only [dualGate, List.headD_cons, ha, if_false, GateOp.eval, List.map_cons]
        rw [hbig a (by omega)]
        rfl

lemma fold_dual (gs : List Gate)
    (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) :
    ∀ (k : ℕ) (W W' : List Bool), W.length = k → W'.length = k →
      (∀ i < k, W'.getD i false = !(W.getD i false)) →
      ∀ i < k + gs.length,
        ((dualList k gs).foldl step W').getD i false = !((gs.foldl step W).getD i false) := by
  induction gs with
  | nil =>
    intro k W W' hW hW' hneg i hi
    simp only [List.length_nil, Nat.add_zero] at hi
    exact hneg i hi
  | cons g gs ih =>
    intro k W W' hW hW' hneg i hi
    simp only [dualList, List.foldl_cons]
    apply ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) (k + 1)
    · simp [step, hW]
    · simp [step, hW']
    · intro j hj
      by_cases hjk : j < k
      · rw [step, step, getD_snoc_lt _ _ _ (by omega), getD_snoc_lt _ _ _ (by omega)]
        exact hneg j hjk
      · have hj' : j = k := by omega
        subst hj'
        rw [step, step, getD_snoc_eq _ _ _ hW, getD_snoc_eq _ _ _ hW']
        exact gate_dual j g (hg g List.mem_cons_self) W W' hW hneg
    · simp only [List.length_cons] at hi
      omega

lemma dualList_length : ∀ (k : ℕ) (gs : List Gate), (dualList k gs).length = gs.length
  | _, [] => rfl
  | k, g :: gs => by simp [dualList, dualList_length (k + 1) gs]

lemma mem_dualList : ∀ (gs : List Gate) (k : ℕ) (g' : Gate), g' ∈ dualList k gs →
    ∃ k' : ℕ, ∃ g ∈ gs, g' = dualGate k' g := by
  intro gs
  induction gs with
  | nil =>
    intro k g' h
    simp [dualList] at h
  | cons g gs ih =>
    intro k g' h
    simp only [dualList, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨k, g, List.mem_cons_self, h⟩
    · obtain ⟨k', g0, hg0, he⟩ := ih (k + 1) g' h
      exact ⟨k', g0, List.mem_cons_of_mem _ hg0, he⟩

lemma getElem?_dualList : ∀ (gs : List Gate) (k i : ℕ),
    (dualList k gs)[i]? = (gs[i]?).map (dualGate (k + i)) := by
  intro gs
  induction gs with
  | nil =>
    intro k i
    simp [dualList]
  | cons g gs ih =>
    intro k i
    cases i with
    | zero => simp [dualList]
    | succ i =>
      simp only [dualList, List.getElem?_cons_succ]
      rw [ih (k + 1) i]
      congr 2
      omega

lemma dualGate_ok (k : ℕ) (g : Gate)
    (h : (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    ((dualGate k g).op = GateOp.and ∨ (dualGate k g).op = GateOp.or ∨
      (dualGate k g).op = GateOp.not) ∧ (dualGate k g).inputs.length ≤ 2 := by
  obtain ⟨op, l⟩ := g
  obtain ⟨hop, hl⟩ := h
  simp only at hop hl
  rcases hop with h | h | h <;> subst h
  · simp only [dualGate]
    split <;> simp [hl]
  · simp only [dualGate]
    refine ⟨by simp, ?_⟩
    exact le_trans (List.length_filter_le _ _) hl
  · simp only [dualGate]
    split <;> simp [hl]

lemma dualGate_not (k : ℕ) (g : Gate) (h : (dualGate k g).op = GateOp.not) :
    g.op = GateOp.not := by
  obtain ⟨op, l⟩ := g
  cases op with
  | and =>
    simp only [dualGate] at h
    split at h <;> simp at h
  | or => simp [dualGate] at h
  | not => rfl
  | mod m => simp [dualGate] at h
  | maj => simp [dualGate] at h

lemma main : ∀ (n : ℕ) (gates : List PEqualNP.CircuitLowerBounds.Gate), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → ∃ gates' : List PEqualNP.CircuitLowerBounds.Gate, gates'.length = gates.length ∧ (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) ∧ (∀ (i : ℕ) (g' : PEqualNP.CircuitLowerBounds.Gate), gates'[i]? = some g' → g'.op = PEqualNP.CircuitLowerBounds.GateOp.not → ∃ g : PEqualNP.CircuitLowerBounds.Gate, gates[i]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ ∀ (w : ℕ) (x : Fin n → Bool), w < n + gates.length → (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates', 0⟩ (List.ofFn x)).getD w false = !((PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, 0⟩ (List.ofFn (fun p : Fin n => !x p))).getD w false) := by
  intro n gates hgates
  refine ⟨dualList n gates, dualList_length n gates, ?_, ?_, ?_⟩
  · intro g' hg'
    obtain ⟨k, g, hg, rfl⟩ := mem_dualList gates n g' hg'
    exact dualGate_ok k g (hgates g hg)
  · intro i g' hi hop
    rw [getElem?_dualList] at hi
    cases hgi : gates[i]? with
    | none => simp [hgi] at hi
    | some g =>
      rw [hgi] at hi
      simp only [Option.map_some, Option.some.injEq] at hi
      subst hi
      exact ⟨g, rfl, dualGate_not _ g hop⟩
  · intro w x hw
    have hneg : ∀ i < n, (List.ofFn x).getD i false =
        !((List.ofFn (fun p : Fin n => !x p)).getD i false) := by
      intro i hi
      rw [List.getD_eq_getElem _ _ (by simpa using hi),
        List.getD_eq_getElem _ _ (by simpa using hi)]
      simp
    exact fold_dual gates (fun g hg => (hgates g hg).1) n (List.ofFn (fun p : Fin n => !x p))
      (List.ofFn x) (by simp) (by simp) hneg w hw

end PEqualNP.Outside.L_meta_90311_aux.Dual


namespace PEqualNP.Outside.L_meta_90311_aux.Transfer

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def table (hi lo : ℕ) (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (hi * 2 ^ 32 + lo) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def current := table 4276808362 3937053352
def previous := table 3937053352 2863179904

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem dualTable : ∀ x : Fin 6 → Bool, (!current (fun i => !x i)) = previous x := by
  decide +kernel

theorem reverseTable (x : Fin 6 → Bool) : (!previous (fun i => !x i)) = current x := by
  rw [← dualTable]
  simp

theorem wireCount (gs : List Gate) (w : List Bool) :
    (gs.foldl (fun v (g : Gate) => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]) w).length =
      w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem transport {n : ℕ} (C : Circuit) (hfan : FanInTwo C)
    (hon : ∃ x : Fin n → Bool, C.eval (List.ofFn x) = true) :
    ∃ D : Circuit, FanInTwo D ∧ D.size = C.size ∧ (Monotone2 C → Monotone2 D) ∧
      ∀ x : Fin n → Bool, D.eval (List.ofFn x) = !(C.eval (List.ofFn fun i => !x i)) := by
  obtain ⟨gs, hlen, hvalid, hnot, hdual⟩ := PEqualNP.Outside.L_meta_90311_aux.Dual.main n C.gates
    (fun g hg => by simpa using hfan g hg)
  have hout : C.output < n + C.gates.length := by
    obtain ⟨x,hx⟩ := hon
    by_contra! h
    have hlength : (C.wires (List.ofFn x)).length = n + C.gates.length := by
      simpa [Circuit.wires] using wireCount C.gates (List.ofFn x)
    change (C.wires (List.ofFn x)).getD C.output false = true at hx
    rw [List.getD_eq_default _ _ (by omega)] at hx
    contradiction
  refine ⟨⟨gs,C.output⟩, fun g hg => by simpa using hvalid g hg, hlen, ?_, ?_⟩
  · intro hmono g hg
    obtain ⟨ops,inputs⟩ := hvalid g hg
    have hn : g.op ≠ GateOp.not := by
      intro hn
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hg
      obtain ⟨old,hold,hop⟩ := hnot i g hi hn
      have ok := (hmono old (List.mem_of_getElem? hold)).1
      simp [hop] at ok
    refine ⟨?_, inputs⟩
    rcases ops with h | h | h
    · simp [h]
    · simp [h]
    · exact (hn h).elim
  · intro x
    exact hdual C.output x hout

theorem solve (source : ∀ s, HasCircuitSize 6 previous s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = previous x)
    (s : ℕ) (h : HasCircuitSize 6 current s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = current x := by
  obtain ⟨C,hfan,hsize,hev⟩ := h
  obtain ⟨D,hD,hDC,_,hd⟩ := transport (n := 6) C hfan
    ⟨fun _ => true, (hev _).trans (by decide +kernel)⟩
  obtain ⟨M,hM,hMs,hMe⟩ := source s
    ⟨D,hD,hDC.trans_le hsize,fun x => by rw [hd, hev, dualTable]⟩
  have hMf : FanInTwo M := by
    intro g hg
    obtain ⟨ho,hl⟩ := hM g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho ⊢
    exact ⟨ho.imp_right Or.inl,hl⟩
  obtain ⟨E,_,hEM,hm,he⟩ := transport (n := 6) M hMf
    ⟨fun _ => true, (hMe _).trans (by decide +kernel)⟩
  exact ⟨E, hm hM, hEM.trans_le hMs, fun x => by rw [he,hMe,reverseTable]⟩

end PEqualNP.Outside.L_meta_90311_aux.Transfer


theorem PEqualNP.Outside.L_meta_90311 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808362 * 2 ^ 32 + 3937053352) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808362 * 2 ^ 32 + 3937053352) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_90311_aux.Transfer.solve
    (fun s h => PEqualNP.Outside.L_meta_90311_aux.minimalMonotone s h PEqualNP.Outside.L_meta_90311_aux.positiveRoot)
