import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker theory adapted from open-goat/pequalnp-proofs pull request #139811
   (V_meta_124867__k14.lean) by artemkolmykov. Namespace, row constants and projection plan changed. -/

namespace PEqualNP.Outside.L_meta_135988_aux
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (_ : Bool) (a b : ℕ) : Prop := R a = 0 ∨ R b = 0
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := Or.symm h
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := Or.inl rfl
def gkey (ra rb : ℕ) (d : Bool) : ℕ :=
  bif Nat.ble ra rb then ra * 32 + rb * 2 + (bif d then 1 else 0)
  else rb * 32 + ra * 2 + (bif d then 1 else 0)
lemma gkey_comm (ra rb : ℕ) (d : Bool) : gkey ra rb d = gkey rb ra d := by
  unfold gkey
  cases h1 : Nat.ble ra rb <;> cases h2 : Nat.ble rb ra
  · have : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
    have : ra < rb := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
    omega
  · simp
  · simp
  · have : ra = rb := le_antisymm (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
    subst this; simp
lemma gkey_inj {ra rb ra' rb' : ℕ} {d d' : Bool} (ha : ra ≤ 12) (hb : rb ≤ 12) (ha' : ra' ≤ 12) (hb' : rb' ≤ 12)
    (he : gkey ra rb d = gkey ra' rb' d') : d = d' ∧ ((ra = ra' ∧ rb = rb') ∨ (ra = rb' ∧ rb = ra')) := by
  unfold gkey at he
  cases d <;> cases d' <;> cases h1 : Nat.ble ra rb <;> cases h2 : Nat.ble ra' rb' <;>
    simp only [h1, h2, Bool.cond_true, Bool.cond_false] at he
  all_goals first
    | (have q1 := Nat.le_of_ble_eq_true h1; have q2 := Nat.le_of_ble_eq_true h2; refine ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
    | (have q1 : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
       have q2 := Nat.le_of_ble_eq_true h2; refine ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
    | (have q1 := Nat.le_of_ble_eq_true h1
       have q2 : rb' < ra' := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
       refine ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
    | (have q1 : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
       have q2 : rb' < ra' := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
       refine ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
    | omega
inductive LiveL (R : ℕ → ℕ) (lb : ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : LiveL R lb m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : LiveL R lb m T k t (insert (a ^^^ m) U) →
      LiveL R lb m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → (R a = 0 ∨ R b = 0 ∨ lb ≤ gkey (R a) (R b) d) →
      LiveL R lb m T k t (insert (op d a b) U) → LiveL R lb m T (k + 1) t (insert a (insert b U))
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {q u : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q u S
  | un {q u : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q u (insert (a ^^^ m) S) → Sol R m T (q + 1) (u + 1) S
  | bi {q u : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q u (insert (op d a b) S) → Sol R m T (q + 1) u S
lemma Sol.mono {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) :
    ∀ {q' u' : ℕ} {S' : Set ℕ}, q ≤ q' → u ≤ u' → S ⊆ S' → Sol R m T q' u' S' := by
  induction h with
  | done h => intro q' u' S' _ _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, u' = v + 1 := ⟨u' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) hu (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q u S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) : Sol Z0 m T q u S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma LiveL.rel {R : ℕ → ℕ} {lb lb' m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) (hle : lb' ≤ lb) :
    LiveL R lb' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hal.imp id (Or.imp id fun hh => le_trans hle hh)) ih
lemma LiveL.toZ0 {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
lemma LiveL.ofZ0 {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live Z0 m T k t S) : LiveL R 0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (Or.inr (Or.inr (Nat.zero_le _))) ih
lemma LiveL.ofR {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : LiveL R lb m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hal.imp id Or.inl) ih
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k t (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) :
    ∃ k ≤ q, ∃ t ≤ u, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q u S h => exact ⟨0, by omega, 0, by omega, {T}, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, by omega, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q u S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, ht, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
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
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q t (C m S)
lemma Un.sol {m T a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q u (C m S')) :
    Sol Z0 m T (q + 1) (u + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q u (C m S')) :
    Sol Z0 m T (q + 1) u (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (t + 1) (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q t (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (t + 1) (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl (Nat.le_succ t) fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q t (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl le_rfl fun x hx => ?_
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
      intro c k2 t2 S2 h2 hl2 hk ht2
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl (by omega) fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk, ← ht2]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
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
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl (by omega) fun x hx => ?_))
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
lemma Un.im {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (u + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) : Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q t (C n (Im n S)) := by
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
    · refine ⟨q, ?_, (hu.kill hn hc hs).mono le_rfl (Nat.le_succ t) subset_rfl⟩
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
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q t (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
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
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (t + 1) (C m ((insert a U : Finset ℕ) : Set ℕ)))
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
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q 0 (C m (S : Set ℕ)))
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
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m (S : Set ℕ)))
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
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m (S : Set ℕ)))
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
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m (S : Set ℕ)))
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
def NN : Nat := 677
def AA : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 60) 0x7fffbfffdfffeff) 60) 0xff7fffbfffdfffe) 60) 0xffff7fffbfffdff) 60) 0xfeffff7fffbfffd) 60) 0xfffeffff7fffbff) 60) 0xfdfffefffff7fff) 60) 0xfbffffdffffefff) 60) 0xff7ffffbffffdff) 60) 0xffefffff7ffffbf) 60) 0xfffdffffefffff7) 60) 0xffffbffffdffffe)
def HX : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000008000 60) 0x40000200001000) 60) 0x8000040000200) 60) 0x1000008000040) 60) 0x200001000008) 60) 0x40000200000)
def HY : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10000 60) 0x800040002000100) 60) 0x8000400020001) 60) 0x80004000200) 60) 0x10000800040002) 60) 0x100008000400) 60) 0x20000000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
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
def badPol (l o : Nat) (w : W) : Bool :=
  (fun u => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.land u w.s) u)) false (Nat.beq (Nat.land u w.s) 0)) (Nat.land (sp true l w.s) o)
def anyBadPol (l o : Nat) (v : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (badPol l o w)) v
def twoBadPol (l o : Nat) (v : List W) : Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun _ => false)
    (fun w _ ih seen => Bool.rec (motive := fun _ => Bool) (ih seen) (Bool.rec (motive := fun _ => Bool) (ih true) true seen) (badPol l o w)) v
def rawTst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star))
          (F 1)
          (Bool.rec (motive := fun _ => Bool) false (twoBadPol l (wst d l v) v false) d))
        false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v []))
      false
      (Bool.rec (motive := fun _ => Bool) false (anyBadPol l (wst d l v) v) d))
    (Nat.beq n e)) v.length
def feasible (d : Bool) (l e : Nat) (v : List W) : Bool :=
  Nat.ble v.length e && Nat.beq (cov d l v) l
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  Bool.rec false (rawTst d l e v F) (feasible d l e v)
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun k t _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
def pairO (lb : Nat) (h : Nat → W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (h (Nat.succ (gkey a.r c.r true)) a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b))
        (Nat.ble lb (gkey a.r c.r true)))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (h (Nat.succ (gkey a.r c.r false)) a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b))
        (Nat.ble lb (gkey a.r c.r false)))) c) a
def nodeO (lb : Nat) (f : Nat → Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f0 (h nl))) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f1 (h nl))) xs) (go (pairO lb (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (fun nl => mid (f nl) m g e (Nat.pred n) z v)
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun k t _ _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t lb z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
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
def segsX : List (ℕ × ℕ) := [(0, 21), (21, 42), (42, 63), (63, 84), (84, 105), (105, 126), (126, 147), (147, 168), (168, 189), (189, 210), (210, 231), (231, 252), (252, 273), (273, 294), (294, 315), (315, 336)]
def segsY : List (ℕ × ℕ) := [(336, 353), (353, 370), (370, 387), (387, 404), (404, 421), (421, 438), (438, 455), (455, 472), (472, 489), (489, 506), (506, 523), (523, 540), (540, 557), (557, 574), (574, 591), (591, 608), (608, 625), (625, 642), (642, 659), (659, 676)]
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
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q t (C (P.getD j 0) (Im (P.getD j 0) S))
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
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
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
lemma nodeO_eq (lb : ℕ) (f : ℕ → ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeO lb f d l m g e n z v go = go (pairO lb (fun nl => modeF n e (mid (f nl) m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold nodeO modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma pairO_false {lb : ℕ} {h : ℕ → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pairO lb h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) (hlb : lb ≤ gkey a.r c.r d') :
    h (gkey a.r c.r d' + 1) a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pairO, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  have hb := Nat.ble_eq_true_of_le hlb
  cases d'
  · rw [hb, Bool.cond_true] at h1; exact h1
  · rw [hb, Bool.cond_true] at hp; exact hp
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
lemma feasible_of_live {k k' t z : ℕ} {v : List W} {S : Finset ℕ}
    (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    feasible (pos' t) l (k + 1 - t) v = true := by
  have hl := hm.1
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
  have hsz := hm.size
  have hcard := hs.rep.card
  have hle : v.length ≤ k + 1 - t := by omega
  simp only [feasible, Nat.ble_eq_true_of_le hle, hcov, Bool.and_self]
omit X in
lemma badPol_spec {l o : ℕ} {v : List W} {S : Finset ℕ} (hr : Rep v S) {w : W} (hw : w ∈ v)
    (ho : o = wst true l v) (hb : badPol l o w = true) :
    ∃ i j, l.testBit i = true ∧ l.testBit j = true ∧ Uq NN true S w.s i ∧ Uq NN true S w.s j ∧ w.s.testBit i ≠ w.s.testBit j := by
  subst ho
  unfold badPol at hb
  dsimp only at hb
  rw [bR, bR] at hb
  generalize hu : Nat.land (sp true l w.s) (wst true l v) = u at hb
  cases h0 : Nat.beq (Nat.land u w.s) 0 with
  | true => rw [h0] at hb; simp at hb
  | false =>
    cases h1 : Nat.beq (Nat.land u w.s) u with
    | true => rw [h0, h1] at hb; simp at hb
    | false =>
      have hne0 : (u &&& w.s) ≠ 0 := fun e => by rw [nl, e] at h0; simp at h0
      have hneu : (u &&& w.s) ≠ u := fun e => by rw [nl, e] at h1; simp at h1
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne0
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      have hne2 : ∃ j, (u &&& w.s).testBit j ≠ u.testBit j := by
        by_contra hc; push Not at hc; exact hneu (Nat.eq_of_testBit_eq hc)
      obtain ⟨j, hj⟩ := hne2
      rw [Nat.testBit_and] at hj
      have huj : u.testBit j = true := by
        cases h : u.testBit j <;> simp [h] at hj ⊢
      have hwj : w.s.testBit j = false := by
        cases h : w.s.testBit j <;> simp [h, huj] at hj ⊢
      subst hu
      obtain ⟨li, ui⟩ := uq_of hr hw hi.1
      obtain ⟨lj, uj⟩ := uq_of hr hw huj
      exact ⟨i, j, li, lj, ui, uj, by rw [hi.2, hwj]; decide⟩
omit X in
lemma anyBadPol_true {l o : ℕ} : ∀ {v : List W}, anyBadPol l o v = true → ∃ w ∈ v, badPol l o w = true
  | [], h => by simp [anyBadPol] at h
  | w :: v, h => by
    change (Bool.rec (motive := fun _ => Bool) (anyBadPol l o v) true (badPol l o w) : Bool) = true at h
    rw [bR] at h
    cases hb : badPol l o w with
    | true => exact ⟨w, by simp, hb⟩
    | false =>
      rw [hb, Bool.cond_false] at h
      obtain ⟨w', hw', h'⟩ := anyBadPol_true h
      exact ⟨w', by simp [hw'], h'⟩
omit X in
lemma twoBadPol_true_aux {l o : ℕ} : ∀ {v : List W} {seen : Bool}, twoBadPol l o v seen = true →
    (seen = true ∧ ∃ w ∈ v, badPol l o w = true) ∨
    (∃ w1 w2, [w1, w2].Sublist v ∧ badPol l o w1 = true ∧ badPol l o w2 = true)
  | [], _, h => by simp [twoBadPol] at h
  | w :: v, seen, h => by
    change (Bool.rec (motive := fun _ => Bool) (twoBadPol l o v seen) (Bool.rec (motive := fun _ => Bool) (twoBadPol l o v true) true seen) (badPol l o w) : Bool) = true at h
    rw [bR, bR] at h
    cases hb : badPol l o w with
    | false =>
      rw [hb, Bool.cond_false] at h
      rcases twoBadPol_true_aux h with ⟨hs, w', hw', h'⟩ | ⟨w1, w2, hsub, h1, h2⟩
      · exact Or.inl ⟨hs, w', by simp [hw'], h'⟩
      · exact Or.inr ⟨w1, w2, hsub.cons w, h1, h2⟩
    | true =>
      rw [hb, Bool.cond_true] at h
      cases seen with
      | true => exact Or.inl ⟨rfl, w, by simp, hb⟩
      | false =>
        rw [Bool.cond_false] at h
        rcases twoBadPol_true_aux h with ⟨_, w', hw', h'⟩ | ⟨w1, w2, hsub, h1, h2⟩
        · exact Or.inr ⟨w, w', (List.singleton_sublist.2 hw').cons_cons w, hb, h'⟩
        · exact Or.inr ⟨w1, w2, hsub.cons w, h1, h2⟩
lemma anyBadPol_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) (htp : pos' t = true) : anyBadPol l (wst (pos' t) l r) r = false := by
  cases h : anyBadPol l (wst (pos' t) l r) r with
  | false => rfl
  | true =>
    exfalso
    rw [htp] at h
    obtain ⟨w, hw, hbp⟩ := anyBadPol_true h
    obtain ⟨i, j, li, lj, ui, uj, hne⟩ := badPol_spec hr.rep hw rfl hbp
    have hs := hm.size
    have hcard := hr.rep.card
    have htight : S.card + t = k' + 1 := by omega
    exact hne (polar hm.1 hm.2 htight (X.lg _ li).1 (X.lg _ lj).1 (hr.rep.mem.2 ⟨w, hw, rfl⟩) ui uj)
lemma nk_pol_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (htp : pos' t = true) (h2 : twoBadPol l (wst (pos' t) l v) v false = true) : NK R m T k' t S := by
  rw [htp] at h2
  have htwo : ∃ w1 w2, [w1, w2].Sublist v ∧ badPol l (wst true l v) w1 = true ∧ badPol l (wst true l v) w2 = true := by
    rcases twoBadPol_true_aux h2 with ⟨hc, _⟩ | h
    · simp at hc
    · exact h
  obtain ⟨w1, w2, hsub, hb1, hb2⟩ := htwo
  have hw1 : w1 ∈ v := hsub.subset (by simp)
  have hw2 : w2 ∈ v := hsub.subset (by simp)
  have hne12 : w1.s ≠ w2.s := by
    have hne : w1 ≠ w2 := by have := hs.rep.nodup.sublist hsub; simpa using this
    exact fun e => hne (hs.rep.inj hw1 hw2 e)
  have av : ∀ a : ℕ, ∃ p ∈ S, p ≠ a ∧ ∃ i j, Lg NN m T i ∧ Lg NN m T j ∧ Uq NN true S p i ∧ Uq NN true S p j ∧ p.testBit i ≠ p.testBit j := by
    intro a
    by_cases h1 : w1.s = a
    · obtain ⟨i, j, li, lj, ui, uj, hne⟩ := badPol_spec hs.rep hw2 rfl hb2
      exact ⟨w2.s, hs.rep.mem.2 ⟨w2, hw2, rfl⟩, fun e => hne12 (h1.trans e.symm), i, j, (X.lg _ li).1, (X.lg _ lj).1, ui, uj, hne⟩
    · obtain ⟨i, j, li, lj, ui, uj, hne⟩ := badPol_spec hs.rep hw1 rfl hb1
      exact ⟨w1.s, hs.rep.mem.2 ⟨w1, hw1, rfl⟩, h1, i, j, (X.lg _ li).1, (X.lg _ lj).1, ui, uj, hne⟩
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    have hmin := hb.min hl hm.2
    have hsz1 := hmin.size.1
    rw [Finset.card_insert_of_notMem hf] at hsz1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    have htight : (insert (op d a b) U).card + t = k0 + 1 := by rw [Finset.card_insert_of_notMem hf]; omega
    obtain ⟨p, hp, hpa, i, j, li, lj, ui, uj, hne⟩ := av a
    have vi := bi_uq2 (Or.inl rfl) hl li hp (fun e => absurd e hpa) (fun _ => hbU) ui
    have vj := bi_uq2 (Or.inl rfl) hl lj hp (fun e => absurd e hpa) (fun _ => hbU) uj
    have hpol := polar hl hmin.2 htight li lj (phi_mem (g := op d a b) hp) vi vj
    rw [pol_phi hab ui vi, pol_phi hab uj vj] at hpol
    exact hne hpol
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
    have hmin := hu.min hl hm.2
    have hsz1 := hmin.size.1
    rw [Finset.card_insert_of_notMem hf] at hsz1
    rw [eS] at hx
    have htight : (insert (a ^^^ m) U).card + t0 = k0 + 1 := by rw [Finset.card_insert_of_notMem hf]; omega
    obtain ⟨p, hp, hpa, i, j, li, lj, ui, uj, hne⟩ := av a
    have vi := un_uq2 li (fun e => absurd e hpa) hp ui
    have vj := un_uq2 lj (fun e => absurd e hpa) hp uj
    simp only [hpa, if_false] at vi vj
    have mp : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    exact hne (polar hl hmin.2 htight li lj mp vi vj)
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F =
      bif Nat.beq v.length (k + 1 - t) then
        (bif (bif pos' t then anyBadPol l (wst (pos' t) l v) v else false) then false else
          (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0))
      else
        (bif Nat.beq (v.length + 1) (k + 1 - t) then
          (bif bip l (wst (pos' t) l v) v [] then false else
            (bif (bif pos' t then twoBadPol l (wst (pos' t) l v) v false else false) then F 1 else
              (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)))
        else F 0) := by
    intro F
    simp only [tst, feasible_of_live X hs hm hk]
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star))
            (F 1)
            (Bool.rec (motive := fun _ => Bool) false (twoBadPol l (wst (pos' t) l v) v false) (pos' t)))
          false (bip l (wst (pos' t) l v) v []))
        (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v []))
        false
        (Bool.rec (motive := fun _ => Bool) false (anyBadPol l (wst (pos' t) l v) v) (pos' t)))
      (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hbp : (bif pos' t then anyBadPol l (wst (pos' t) l v) v else false) = false := by
      cases htp : pos' t with
      | false => rfl
      | true => simpa [htp] using anyBadPol_ok X hs hm hk (by omega) htp
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hbp, hr]; rfl, Or.inl rfl⟩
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
      cases hp2 : (bif pos' t then twoBadPol l (wst (pos' t) l v) v false else false) with
      | true =>
        have htp : pos' t = true := by
          cases h : pos' t <;> simp [h] at hp2 ⊢
        have h2t : twoBadPol l (wst (pos' t) l v) v false = true := by simpa [htp] using hp2
        exact ⟨1, fun F => by rw [e, h1, h2, hbip, hp2]; rfl, Or.inr ⟨rfl, by omega, nk_pol_ok X hs hm (by omega) htp h2t⟩⟩
      | false =>
        cases h3 : flk l (wst (pos' t) l v) v star with
        | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, hp2, h3]; rfl, Or.inl rfl⟩
        | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, hp2, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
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
lemma gate_sound_core {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : modeF n e (mid f m g e (Nat.pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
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
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - a.c - (bif ka then a.c else 0)) r S' := by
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
  have hcl' : Cl P T k t b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ ((hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol).mono le_rfl (Nat.le_succ t) subset_rfl)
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
  have : Std.Symm (fun a c : L_meta_135988_aux.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
    {go : (L_meta_135988_aux.X → L_meta_135988_aux.X → Bool) → List L_meta_135988_aux.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma nodeO_bi {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_135988_aux.X → L_meta_135988_aux.X → Bool) → List L_meta_135988_aux.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hlb : ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → lb ≤ gkey a.r c.r d')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeO lb f d l m g e n z v go = false) :
    ∃ a c, a ∈ v ∧ c ∈ v ∧ a.s = x ∧ c.s = y ∧ ∃ z' r, f (gkey a.r c.r d' + 1) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeO_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  have hlb' := hlb a c ha hc rfl rfl
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pairO_false h d' hlb')
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · have hlb2 : lb ≤ gkey c.r a.r d' := by rw [gkey_comm]; exact hlb'
    obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pairO_false h d' hlb2)
    rw [gkey_comm] at h1
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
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
        have : a.s = c.s := congrArg L_meta_135988_aux.X.s e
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
  | zero =>
    intro k t z v S h hs _ k' hk hm
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs hm hk] at h; contradiction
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
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k t Q := hl.sol.mono le_rfl le_rfl hQ
lemma front_ord {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {m T lb k t : ℕ} {S : Finset ℕ} (hl : LiveL R lb m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨
    ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ lb ≤ gkey (R a) (R b) d ∧ Bi Z0 d a b S S1 ∧
      LiveL R (gkey (R a) (R b) d + 1) m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.toZ0.sol.mono le_rfl (Nat.le_succ t) fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q t (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hlb, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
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
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy, hlb,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.toZ0.sol.mono le_rfl le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q t (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hlb_xy, ⟨hxy, V, e1, rfl, _⟩, hl1⟩
    · by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have hlb0 : lb ≤ gkey (R a) (R b) d0 := by
          rcases hal0 with h' | h' | h'
          · exact absurd h' hW.1
          · exact absurd h' hW.2
          · exact h'
        refine Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hlb0, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, LiveL.ofR h⟩
      · have har : Al R d0 a b := by
          by_contra hc; simp only [Al, not_or] at hc; exact hW hc
        exact Or.inl (.bi hab har h)
    · have swap_xy : ∀ (hal_next : R a = 0 ∨ R b = 0 ∨ gkey (R x) (R y) d + 1 ≤ gkey (R a) (R b) d0),
          ∃ k1 d1 a1 b1 S1', k0 + 1 + 1 = k1 + 1 ∧ R a1 ≠ 0 ∧ R b1 ≠ 0 ∧ lb ≤ gkey (R a1) (R b1) d1 ∧ Bi Z0 d1 a1 b1 (insert a (insert b U)) S1' ∧
            LiveL R (gkey (R a1) (R b1) d1 + 1) m T k1 t S1' := by
        intro hal_next
        set o := op d0 a b with ho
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
        refine ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hlb_xy,
          ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, al0 _ _ _⟩, ?_⟩
        · rw [eU]; ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
        · ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
        · refine .bi hab hal_next ?_
          have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
            rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
          rw [this]; exact hl1
      by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have hlb0 : lb ≤ gkey (R a) (R b) d0 := by
          rcases hal0 with h' | h' | h'
          · exact absurd h' hW.1
          · exact absurd h' hW.2
          · exact h'
        rcases Nat.lt_trichotomy (gkey (R a) (R b) d0) (gkey (R x) (R y) d) with hlt | heq | hgt
        · refine Or.inr ⟨k0 + 1, d0, a, b, _, rfl, hW.1, hW.2, hlb0, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, ?_⟩
          rw [e1]
          exact .bi hxy (Or.inr (Or.inr (Nat.succ_le_of_lt hlt))) (hl1.rel (by omega))
        · exfalso
          obtain ⟨rfl, ⟨e1', e2'⟩ | ⟨e1', e2'⟩⟩ := gkey_inj (hRle a) (hRle b) (hRle x) (hRle y) heq
          · have e1a : a = x := hRinj a x hW.1 e1'
            have e2b : b = y := hRinj b y hW.2 e2'
            subst e1a e2b
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert a (insert b V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
          · have e1a : a = y := hRinj a y hW.1 e1'
            have e2b : b = x := hRinj b x hW.2 e2'
            subst e1a e2b
            rw [op_comm d0 b a] at hl1
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert b (insert a V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
        · exact Or.inr (swap_xy (Or.inr (Or.inr hgt)))
      · have har : R a = 0 ∨ R b = 0 := by
          by_contra hc; push Not at hc; exact hW hc
        exact Or.inr (swap_xy (har.imp id Or.inl))
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb' m T k' t S → (∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_135988_aux.X → L_meta_135988_aux.X → Bool) → List L_meta_135988_aux.X → Bool,
      nodeO lb (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front_ord hRle hRinj hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlb, hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, ewa⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, ewb⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb (by rw [ewa, ewb]; exact hb.1) (by rw [hcod wa hwa, ewa]; exact ha) (by rw [hcod wb hwb, ewb]; exact hb')
    obtain ⟨a', c', ha', hc', ea', ec', z', r, hf, hst, hmem⟩ := nodeO_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1.toZ0 hy) hb hl1.toZ0
      (fun w1 w2 hw1 hw2 ew1 ew2 => by
        obtain rfl := hs.rep.inj hw1 hwa (ew1.trans ewa.symm)
        obtain rfl := hs.rep.inj hw2 hwb (ew2.trans ewb.symm)
        rw [hcod w1 hw1, hcod w2 hw2, ewa, ewb]; exact hlb)
      (fun h xs hp w1 w2 hw1 hw2 ew1 ew2 hxs => by
        subst hxs
        obtain rfl := hs.rep.inj hw1 hwa (ew1.trans ewa.symm)
        obtain rfl := hs.rep.inj hw2 hwb (ew2.trans ewb.symm)
        exact hg2 h hp) hg1
    have hwa' : wa = a' := hs.rep.inj hwa ha' (ewa.trans ea'.symm)
    have hwb' : wb = c' := hs.rep.inj hwb hc' (ewb.trans ec'.symm)
    rw [← hwa', ← hwb', hcod wa hwa, hcod wb hwb, ewa, ewb] at hf
    have hfr : R (op d a b) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ S1 hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl le_rfl ?_))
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
theorem look1_sound (hR : RR R) (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k t lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t lb z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t lb z v S h hs _ k' hk hl hmW
    have hm : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t lb z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hRle hRinj ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_135988_aux.X.s e))
end sound
def rawP : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffd 60) 0xfffeffff7fffbff) 60) 0xfc0003e0001f000) 60) 0xf80007c0003e00) 60) 0x1f0000f80007c0) 60) 0x3e0001f0000f8) 60) 0x7c0003e0001f) 60) 0xf80007c0001) 60) 0x80004000200) 60) 0x10000800040002) 60) 0x100008000400) 60) 0x20001000080004) 60) 0x200010000800) 60) 0x40002000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x1ffffe), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffdff 60) 0xfeffff7fff80000) 60) 0x0) 60) 0x3c0001e0000) 60) 0xf0000780003c000) 60) 0x1e0000f00007800) 60) 0x3c0001e0000f00) 60) 0x780003c0001e0) 60) 0xf00007800006) 60) 0x300018000c00) 60) 0x6000300018000c) 60) 0x600030001800) 60) 0xc0006000300018) 60) 0xc00060003000) 60) 0x18000c000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x7) 60) 0xffffbffffc00000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffdfffe 60) 0xffff7fff8000000) 60) 0x0) 60) 0x0) 60) 0x3c0001e0000f) 60) 0x780003c0001) 60) 0xe0000f000078000) 60) 0x3c0001e0000f000) 60) 0x780003c0001e00) 60) 0xf000078000018) 60) 0xc00060003000) 60) 0x18000c000600030) 60) 0x18000c0006000) 60) 0x300018000c00060) 60) 0x300018000c000) 60) 0x600030000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x1ffffefffff0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff 60) 0xff7fff800000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0xc00006000030) 60) 0x180000c00006) 60) 0x30000180000) 60) 0xc00006000030000) 60) 0x180000c00006000) 60) 0x300001800001e0) 60) 0xf00078003c001) 60) 0xe000f00078003c0) 60) 0x1e000f00078003) 60) 0xc001e000f000780) 60) 0x3c001e000f0007) 60) 0x8003c0000000000) 60) 0x0) 60) 0x1ff) 60) 0xffefffff7ffffbf) 60) 0xfffc00000000000) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffdfffe00 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x30000180000c0) 60) 0x600003000018) 60) 0xc0000600003) 60) 0x180000c0000) 60) 0x600003000018000) 60) 0xc0000600001e00) 60) 0xf00078003c001e) 60) 0xf00078003c00) 60) 0x1e000f00078003c) 60) 0x1e000f0007800) 60) 0x3c001e000f00078) 60) 0x3c00000000000) 60) 0x1ffffefff) 60) 0xff7ffffbffffc00) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffeffff 60) 0x7fff80000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x1c0000e0000700) 60) 0x380001c0000e0) 60) 0x70000380001c) 60) 0xe0000700003) 60) 0x80001c0000e0000) 60) 0x70000380000e000) 60) 0x700038001c000e0) 60) 0x700038001c000) 60) 0xe000700038001c0) 60) 0xe000700038001) 60) 0xc000e0007000380) 60) 0x1c000fffff7fff) 60) 0xfbffffc00000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff800000000 60) 0x7fff8000000) 60) 0x7fff80000) 60) 0x3ff) 60) 0xfc0444202221011) 60) 0x108088840444202) 60) 0x221011108088840) 60) 0x444202221011108) 60) 0x88840444202221) 60) 0x11108088842200) 60) 0x110008800440022) 60) 0x1100088004400) 60) 0x220011000880044) 60) 0x2200110008800) 60) 0x440022001100088) 60) 0x4400000000000) 60) 0x3ffffc00000000) 60) 0x3ffffc00) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffe00 60) 0x0) 60) 0xffff00000000000) 60) 0xffff000000000) 60) 0x7fff800) 60) 0x1088408442042) 60) 0x210211081088408) 60) 0x442042210211081) 60) 0x88408442042210) 60) 0x211081088408442) 60) 0x42210211084020) 60) 0x201010080804040) 60) 0x202010100808040) 60) 0x402020101008080) 60) 0x404020201010080) 60) 0x804040202010100) 60) 0x808040000007fff) 60) 0xf80000000000000) 60) 0x0) 60) 0x3f) 60) 0xfffc00000000000) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff 60) 0xff0000000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x800004000020) 60) 0x100000800004) 60) 0x20000100000) 60) 0x800004000020000) 60) 0x100000800004000) 60) 0x2000010000840b) 60) 0x4205a102d081684) 60) 0xb4205a102d0816) 60) 0x840b4205a102d08) 60) 0x16840b4205a102d) 60) 0x816840b4205a10) 60) 0x2d0816fffff0000) 60) 0x0) 60) 0x7ffff80000000) 60) 0x0) 60) 0xfffff0) 60) 0x3ffffdffffe), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffbfffc000000 60) 0x0) 60) 0x1ff) 60) 0xfe0000000000000) 60) 0xffff0000000) 60) 0x6010830084180) 60) 0x420c02106010830) 60) 0x84180420c02106) 60) 0x10830084180420) 60) 0xc02106010830084) 60) 0x180420c02100050) 60) 0x280014000a000) 60) 0x5000280014000a0) 60) 0x5000280014000) 60) 0xa00050002800140) 60) 0xa000500028001) 60) 0x4000a0000000000) 60) 0x0) 60) 0x0) 60) 0x7ffff80) 60) 0x1ffffe000000) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 60) 0x0) 60) 0x1fffe) 60) 0x3fffc00) 60) 0x1) 60) 0xfffe00000000000) 60) 0x8121040908204) 60) 0x841024208121040) 60) 0x908204841024208) 60) 0x121040908204841) 60) 0x24208121040908) 60) 0x204841024200880) 60) 0x44002200110008) 60) 0x800440022001100) 60) 0x88004400220011) 60) 0x880044002200) 60) 0x110008800440022) 60) 0x1100000000000) 60) 0xfff) 60) 0xff0000000000000) 60) 0xfffff0000000) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffe0000 60) 0x0) 60) 0x3fffc0000) 60) 0x0) 60) 0x3fffc) 60) 0x0) 60) 0x10202081010408) 60) 0x82040410202081) 60) 0x10408082040410) 60) 0x202081010408082) 60) 0x40410202081010) 60) 0x408082040401104) 60) 0x88204410220811) 60) 0x40882044102208) 60) 0x110408820441022) 60) 0x81104088204410) 60) 0x220811040882044) 60) 0x102208000000000) 60) 0x1ffffe000) 60) 0x1ff) 60) 0xffe000000000000) 60) 0x7) 60) 0xffff80000000000)]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 0
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := AA
def kz (Z : ℕ) : ℕ := (List.range 12).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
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
def rIdxAux (P : List ℕ) (m s k : ℕ) : ℕ := match P with
  | [] => 0
  | w :: ws => bif Nat.beq (Nat.land w m) s then k else rIdxAux ws m s (k + 1)
def rIdx (m s : ℕ) : ℕ := rIdxAux rawP m s 1
lemma rIdxAux_bound (P : List ℕ) (m s k : ℕ) : rIdxAux P m s k = 0 ∨ (k ≤ rIdxAux P m s k ∧ rIdxAux P m s k < k + P.length) := by
  induction P generalizing k with
  | nil => simp [rIdxAux]
  | cons w ws ih =>
    unfold rIdxAux
    cases Nat.beq (Nat.land w m) s
    · simp only [Bool.cond_false, List.length_cons]
      rcases ih (k + 1) with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩
    · simp only [Bool.cond_true, List.length_cons]; exact Or.inr ⟨le_rfl, by omega⟩
lemma rIdxAux_inj (P : List ℕ) (m : ℕ) : ∀ {s s' k : ℕ}, 1 ≤ k → rIdxAux P m s k ≠ 0 → rIdxAux P m s k = rIdxAux P m s' k → s = s' := by
  induction P with
  | nil => intro s s' k _ h1; simp [rIdxAux] at h1
  | cons w ws ih =>
    intro s s' k hk h1 he
    unfold rIdxAux at h1 he
    cases c1 : Nat.beq (Nat.land w m) s <;> cases c2 : Nat.beq (Nat.land w m) s' <;> simp only [c1, c2, Bool.cond_true, Bool.cond_false] at h1 he
    · exact ih (by omega) h1 he
    · rcases rIdxAux_bound ws m s (k + 1) with h0 | ⟨hb, _⟩
      · exact absurd h0 h1
      · omega
    · rcases rIdxAux_bound ws m s' (k + 1) with h0 | ⟨hb, _⟩
      · rw [he] at h1; exact absurd h0 h1
      · omega
    · exact (Nat.eq_of_beq_eq_true c1).symm.trans (Nat.eq_of_beq_eq_true c2)
lemma rIdxAux_pos (P : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, 1 ≤ k → (∃ w ∈ P, w &&& m = s) → rIdxAux P m s k ≠ 0 := by
  induction P with
  | nil => rintro k _ ⟨w, hw, _⟩; simp at hw
  | cons w ws ih =>
    intro k hk ⟨w', hw', he⟩
    unfold rIdxAux
    cases c1 : Nat.beq (Nat.land w m) s
    · simp only [Bool.cond_false]
      refine ih (by omega) ⟨w', ?_, he⟩
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · rw [nl, he, Nat.beq_refl] at c1; simp at c1
      · exact hw'
    · simp only [Bool.cond_true]; omega
lemma rIdxAux_mem (P : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, rIdxAux P m s k ≠ 0 → ∃ w ∈ P, w &&& m = s := by
  induction P with
  | nil => intro k h; simp [rIdxAux] at h
  | cons w ws ih =>
    intro k h
    unfold rIdxAux at h
    cases c1 : Nat.beq (Nat.land w m) s <;> simp only [c1, Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨w', hw', he⟩ := ih h; exact ⟨w', by simp [hw'], he⟩
    · exact ⟨w, by simp, Nat.eq_of_beq_eq_true c1⟩
lemma rIdx_le (m s : ℕ) : rIdx m s ≤ 12 := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = 12 := rfl
    change rIdx m s < 1 + rawP.length at h; omega
lemma rIdx_inj (m x y : ℕ) (hx : rIdx m x ≠ 0) (he : rIdx m x = rIdx m y) : x = y :=
  rIdxAux_inj rawP m (by omega) hx he
lemma rIdx_iff (m s : ℕ) : rIdx m s ≠ 0 ↔ ∃ w ∈ rawP, w &&& m = s :=
  ⟨rIdxAux_mem rawP m s, rIdxAux_pos rawP m s (by omega)⟩
lemma rIdx_R (m : ℕ) : RR (rIdx m) := by
  intro d a b ha hb h; rcases h with h | h; exact ha h; exact hb h
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (m s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), rIdx m s⟩
lemma mkW_ok (P : List ℕ) (m s : ℕ) : WOk P (mkW P m s) := by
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
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P m (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun c h => Bool.rec false (h []) (Nat.beq c l))
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 181
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)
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
    intro c h hc hh r hr hcov
    obtain rfl := List.sublist_nil.1 hr
    have eq : c = l := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases hl : l.testBit i with
      | false =>
        cases hb : c.testBit i with
        | false => rfl
        | true => have bad := hc i hb; simp [hl] at bad
      | true =>
        rcases hcov i hl with good | bad
        · exact good
        · simp [cov] at bad
    simpa [anySub, eq] using hh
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
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P m (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P m (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P m (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P m (x &&& m) := fun w hw => by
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
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P m (Nat.land y m)) i1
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
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl, fun q hq sq => hmW q hq (sq.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hRle hRinj (K := K) (lb := 0) (f := look1 l m g K K) (look1_sound X hR hRle hRinj (K := K) K) hs hcod (un p0 hp0).1 hk (LiveL.ofZ0 hl) hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_135988_aux.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_135988_aux.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def UNOT : ℕ := 1
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q UNOT (C (mz Z) (WZ E Z))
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
lemma rIdx_WZ (Z : ℕ) : {x | rIdx (mz Z) x ≠ 0} = WZ [] Z := by
  ext x; simp only [Set.mem_setOf_eq, rIdx_iff, WZ, rawL, List.map_nil, List.append_nil]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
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
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < min L (UNOT + 1), ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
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
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q UNOT (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, ht1, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl ht1 hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl ht1 hCS)⟩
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
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q t (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl ht1 (C_mono (Im_WZ h3 hSW)))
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
      refine hraw k (by omega) (hl.sol.mono le_rfl ht1 ?_)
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
  have hE0 : E = [] := by
    rcases hE with rfl | ⟨e, he, _⟩
    · rfl
    · simp [six] at he
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _ _
  have hcod : ∀ w ∈ v, w.r = rIdx (mz Z) w.s := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); rfl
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
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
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
  refine topC_sound X (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [rIdx_WZ, ← hE0] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ht1 ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 16 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range (min e.2 (UNOT + 1))))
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
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool := pOk Z (pr T Z) && Nat.ble L 16 && (List.range (min L (UNOT + 1))).all (fun t => mFull (selT M t))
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
def isNotOp : GateOp → Bool
  | .not => true
  | _ => false
def ncL (gs : List Gate) : ℕ := (gs.filter fun g => isNotOp g.op).length
lemma ncL_eq (C : Circuit) : ncL C.gates = PEqualNP.NotBracket.notCount C := by
  unfold ncL PEqualNP.NotBracket.notCount
  congr 1; apply List.filter_congr; intro g _; cases g.op <;> rfl
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length (ncL gs) S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length (ncL (g :: gs)) S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) (by unfold ncL; simp only [List.filter_cons]; split_ifs <;> simp) subset_rfl
    have go : Sol Z0 m T gs.length (ncL gs) (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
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
      | i :: j :: r =>
        have : ncL ({ op := GateOp.and, inputs := i :: j :: r } :: gs) = ncL gs := rfl
        rw [this]; exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: r =>
        have : ncL ({ op := GateOp.or, inputs := i :: j :: r } :: gs) = ncL gs := rfl
        rw [this]; exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: r =>
        have : ncL ({ op := GateOp.not, inputs := i :: r } :: gs) = ncL gs + 1 := rfl
        rw [this]; exact .un (rd i) go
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

def inputs : List ℕ := rawP.map (· &&& mz 0)
def question (i j : Fin 6) : List Bool := PEqualNP.Represents.oneEach i j
def answer (i j : Fin 6) : Bool := (8420641028 : ℕ).testBit (6 * i.val + j.val)
def pairedRows : ℕ := 0x238e38e38e38e38e38e38e38c08a28a28a28a28a28a28a28a20218618618618618618618618406db6db6db6db6db6db6db6db01965965965965965965965964051451451451451451451451401249249249249249249249248045145145145145145145145101041041041041041041041040034d34d34d34d34d34d34d34d00c30c30c30c30c30c30c30c30028a28a28a28a28a28a28a28a0092492492492492492492492401c71c71c71c71c71c71c71c70061861861861861861861861801451451451451451451451450041041041041041041041041000c30c30c30c30c30c30c30c30010410410410410410410410400000000000000000000000000238a16d951245034c2891c61440c10008e285b65449140d30a2471851030400238a16d951245034c2891c61440c10008e285b65449140d30a2471851030400238a16d951245034c2891c61440c10008e285b65449140d30a2471851030400238a16d951245034c2891c61440c10008e285b65449140d30a2471851030400238a16d951245034c2891c61440c10008e285b65449140d30a2471851030400238a16d951245034c2891c61440c10008e285b65449140d30a2471851030400238a16d951245034c2891c61440c10008e285b65449140d30a2471851030400238a16d951245034c2891c61440c10008e285b65449140d30a24718510304000081f79d71a6175954cf38b2020207de75c6985d65533ce2c808081f79d71a6175954cf38b2020207de75c6985d65533ce2c808081f79d71a6175954cf38b2020207de75c6985d65533ce2c808081f79d71a6175954cf38b2020207de75c6985d65533ce2c808081f79d71a6175954cf38b2020207de75c6985d65533ce2c808081f79d71a6175954cf38b2020207de75c6985d65533ce2c808081f79d71a6175954cf38b2020207de75c6985d65533ce2c808081f79d71a6175954cf38b2020207de75c6985d65533ce2c808081f79d71a6175954cf38b2020207de75c6985d65533ce2c808081f79d71a6175954cf38b2020207de75c6985d65533ce2c808082082082082082082082082082082001f7df7df7df7df7df7df7df7df7df7c079e79e79e79e79e79e79e79e79e79e01d75d75d75d75d75d75d75d75d75d74071c71c71c71c71c71c71c71c71c71c01a69a69a69a69a69a69a69a69a69a6806186186186186186186186186186180175d75d75d75d75d75d75d75d75d75c05965965965965965965965965965960155555555555555555555555555555404d34d34d34d34d34d34d34d34d34d300f3cf3cf3cf3cf3cf3cf3cf3cf3cf3c038e38e38e38e38e38e38e38e38e38e00b2cb2cb2cb2cb2cb2cb2cb2cb2cb2c0208208208208208208208208208208002082082082082082082082082082080
def chosenPair (k : ℕ) : Fin 6 × Fin 6 :=
  let code := (pairedRows >>> (6 * k)) % 64
  (⟨(code / 6) % 6, Nat.mod_lt _ (by decide)⟩, ⟨code % 6, Nat.mod_lt _ (by decide)⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows : ∀ k : Fin 1354, (mz 0).testBit k.val = true →
    inputs.map (fun x => x.testBit k.val) = question (chosenPair k.val).1 (chosenPair k.val).2 ∧
      answer (chosenPair k.val).1 (chosenPair k.val).2 = (tz 0).testBit k.val := by decide +kernel

lemma onRows (D : Circuit) (fan : FanInTwo D) (hnot : PEqualNP.NotBracket.notCount D ≤ UNOT)
    (right : ∀ (i j : Fin 6), D.eval (question i j) = answer i j) :
    Sol Z0 (mz 0) (tz 0) D.size UNOT (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gs, out⟩ := D
  have sub : ∀ x ∈ inputs, x &&& mz 0 = x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [Nat.and_assoc, Nat.and_self]
  have initial : ∀ x ∈ inputs, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact Or.inl ⟨w, by simpa [rawL] using hw, rfl⟩
  refine (ex_sol (mz 0) gs inputs _ initial (Or.inr (Set.mem_insert _ _))
    (Or.inr (Set.mem_insert_of_mem _ rfl)) fan ⟨out, ?_⟩).mono le_rfl (by simpa [ncL_eq ⟨gs, out⟩] using hnot) subset_rfl
  have outSub := getD_mem (S := {x | x &&& mz 0 = x}) (ex_sub (mz 0) sub (gs := gs))
    (by simp) out
  have targetSub : tz 0 &&& mz 0 = tz 0 := by simp [tz, nl, Nat.and_assoc]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases active : (mz 0).testBit k = true
  · have within : k < 1354 := by
      by_contra! large
      have small : mz 0 < 2 ^ 1354 := by decide +kernel
      have off := Nat.testBit_lt_two_pow (lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) large))
      simp [active] at off
    obtain ⟨hq, ha⟩ := rows ⟨k, within⟩ active
    rw [← getD_map, ex_bit (mz 0) active gs inputs fan, hq]
    exact (right (chosenPair k).1 (chosenPair k).2).trans ha
  · have off := Bool.eq_false_iff.mpr active
    have left := congrArg (fun n : ℕ => n.testBit k) outSub
    have rhs := congrArg (fun n : ℕ => n.testBit k) targetSub
    simp only [Nat.testBit_and, off, Bool.and_false] at left rhs
    exact left.symm.trans rhs

def refs1223 : List (Nat × Nat) := []
theorem refs1223ok : ∀ e∈refs1223, Imp [] e.1 e.2 := by
  simp [refs1223]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1223 : Imp [] 1223 6 := imp_okE (e:=(1223,6)) (E:=[]) (Q:=refs1223) (Or.inl rfl) (by decide +kernel) refs1223ok
def refs1235 : List (Nat × Nat) := []
theorem refs1235ok : ∀ e∈refs1235, Imp [] e.1 e.2 := by
  simp [refs1235]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1235 : Imp [] 1235 6 := imp_okE (e:=(1235,6)) (E:=[]) (Q:=refs1235) (Or.inl rfl) (by decide +kernel) refs1235ok
def refs1237 : List (Nat × Nat) := []
theorem refs1237ok : ∀ e∈refs1237, Imp [] e.1 e.2 := by
  simp [refs1237]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1237 : Imp [] 1237 6 := imp_okE (e:=(1237,6)) (E:=[]) (Q:=refs1237) (Or.inl rfl) (by decide +kernel) refs1237ok
def refs1251 : List (Nat × Nat) := []
theorem refs1251ok : ∀ e∈refs1251, Imp [] e.1 e.2 := by
  simp [refs1251]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1251 : Imp [] 1251 6 := imp_okE (e:=(1251,6)) (E:=[]) (Q:=refs1251) (Or.inl rfl) (by decide +kernel) refs1251ok
def refs1254 : List (Nat × Nat) := []
theorem refs1254ok : ∀ e∈refs1254, Imp [] e.1 e.2 := by
  simp [refs1254]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1254 : Imp [] 1254 6 := imp_okE (e:=(1254,6)) (E:=[]) (Q:=refs1254) (Or.inl rfl) (by decide +kernel) refs1254ok
def refs1265 : List (Nat × Nat) := []
theorem refs1265ok : ∀ e∈refs1265, Imp [] e.1 e.2 := by
  simp [refs1265]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1265 : Imp [] 1265 6 := imp_okE (e:=(1265,6)) (E:=[]) (Q:=refs1265) (Or.inl rfl) (by decide +kernel) refs1265ok
def refs1266 : List (Nat × Nat) := []
theorem refs1266ok : ∀ e∈refs1266, Imp [] e.1 e.2 := by
  simp [refs1266]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1266 : Imp [] 1266 6 := imp_okE (e:=(1266,6)) (E:=[]) (Q:=refs1266) (Or.inl rfl) (by decide +kernel) refs1266ok
def refs1415 : List (Nat × Nat) := []
theorem refs1415ok : ∀ e∈refs1415, Imp [] e.1 e.2 := by
  simp [refs1415]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1415 : Imp [] 1415 6 := imp_okE (e:=(1415,6)) (E:=[]) (Q:=refs1415) (Or.inl rfl) (by decide +kernel) refs1415ok
def refs1419 : List (Nat × Nat) := []
theorem refs1419ok : ∀ e∈refs1419, Imp [] e.1 e.2 := by
  simp [refs1419]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1419 : Imp [] 1419 6 := imp_okE (e:=(1419,6)) (E:=[]) (Q:=refs1419) (Or.inl rfl) (by decide +kernel) refs1419ok
def refs1427 : List (Nat × Nat) := []
theorem refs1427ok : ∀ e∈refs1427, Imp [] e.1 e.2 := by
  simp [refs1427]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1427 : Imp [] 1427 6 := imp_okE (e:=(1427,6)) (E:=[]) (Q:=refs1427) (Or.inl rfl) (by decide +kernel) refs1427ok
def refs1429 : List (Nat × Nat) := []
theorem refs1429ok : ∀ e∈refs1429, Imp [] e.1 e.2 := by
  simp [refs1429]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1429 : Imp [] 1429 6 := imp_okE (e:=(1429,6)) (E:=[]) (Q:=refs1429) (Or.inl rfl) (by decide +kernel) refs1429ok
def refs1443 : List (Nat × Nat) := []
theorem refs1443ok : ∀ e∈refs1443, Imp [] e.1 e.2 := by
  simp [refs1443]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1443 : Imp [] 1443 6 := imp_okE (e:=(1443,6)) (E:=[]) (Q:=refs1443) (Or.inl rfl) (by decide +kernel) refs1443ok
def refs1449 : List (Nat × Nat) := []
theorem refs1449ok : ∀ e∈refs1449, Imp [] e.1 e.2 := by
  simp [refs1449]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1449 : Imp [] 1449 6 := imp_okE (e:=(1449,6)) (E:=[]) (Q:=refs1449) (Or.inl rfl) (by decide +kernel) refs1449ok
def refs1607 : List (Nat × Nat) := []
theorem refs1607ok : ∀ e∈refs1607, Imp [] e.1 e.2 := by
  simp [refs1607]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1607 : Imp [] 1607 6 := imp_okE (e:=(1607,6)) (E:=[]) (Q:=refs1607) (Or.inl rfl) (by decide +kernel) refs1607ok
def refs1619 : List (Nat × Nat) := []
theorem refs1619ok : ∀ e∈refs1619, Imp [] e.1 e.2 := by
  simp [refs1619]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1619 : Imp [] 1619 6 := imp_okE (e:=(1619,6)) (E:=[]) (Q:=refs1619) (Or.inl rfl) (by decide +kernel) refs1619ok
def refs1621 : List (Nat × Nat) := []
theorem refs1621ok : ∀ e∈refs1621, Imp [] e.1 e.2 := by
  simp [refs1621]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1621 : Imp [] 1621 6 := imp_okE (e:=(1621,6)) (E:=[]) (Q:=refs1621) (Or.inl rfl) (by decide +kernel) refs1621ok
def refs1622 : List (Nat × Nat) := []
theorem refs1622ok : ∀ e∈refs1622, Imp [] e.1 e.2 := by
  simp [refs1622]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1622 : Imp [] 1622 6 := imp_okE (e:=(1622,6)) (E:=[]) (Q:=refs1622) (Or.inl rfl) (by decide +kernel) refs1622ok
def refs1635 : List (Nat × Nat) := []
theorem refs1635ok : ∀ e∈refs1635, Imp [] e.1 e.2 := by
  simp [refs1635]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1635 : Imp [] 1635 6 := imp_okE (e:=(1635,6)) (E:=[]) (Q:=refs1635) (Or.inl rfl) (by decide +kernel) refs1635ok
def refs1638 : List (Nat × Nat) := []
theorem refs1638ok : ∀ e∈refs1638, Imp [] e.1 e.2 := by
  simp [refs1638]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1638 : Imp [] 1638 6 := imp_okE (e:=(1638,6)) (E:=[]) (Q:=refs1638) (Or.inl rfl) (by decide +kernel) refs1638ok
def refs1649 : List (Nat × Nat) := []
theorem refs1649ok : ∀ e∈refs1649, Imp [] e.1 e.2 := by
  simp [refs1649]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1649 : Imp [] 1649 6 := imp_okE (e:=(1649,6)) (E:=[]) (Q:=refs1649) (Or.inl rfl) (by decide +kernel) refs1649ok
def refs1683 : List (Nat × Nat) := []
theorem refs1683ok : ∀ e∈refs1683, Imp [] e.1 e.2 := by
  simp [refs1683]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1683 : Imp [] 1683 6 := imp_okE (e:=(1683,6)) (E:=[]) (Q:=refs1683) (Or.inl rfl) (by decide +kernel) refs1683ok
def refs1685 : List (Nat × Nat) := []
theorem refs1685ok : ∀ e∈refs1685, Imp [] e.1 e.2 := by
  simp [refs1685]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1685 : Imp [] 1685 6 := imp_okE (e:=(1685,6)) (E:=[]) (Q:=refs1685) (Or.inl rfl) (by decide +kernel) refs1685ok
def refs1686 : List (Nat × Nat) := []
theorem refs1686ok : ∀ e∈refs1686, Imp [] e.1 e.2 := by
  simp [refs1686]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1686 : Imp [] 1686 6 := imp_okE (e:=(1686,6)) (E:=[]) (Q:=refs1686) (Or.inl rfl) (by decide +kernel) refs1686ok
def refs1799 : List (Nat × Nat) := []
theorem refs1799ok : ∀ e∈refs1799, Imp [] e.1 e.2 := by
  simp [refs1799]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1799 : Imp [] 1799 6 := imp_okE (e:=(1799,6)) (E:=[]) (Q:=refs1799) (Or.inl rfl) (by decide +kernel) refs1799ok
def refs1805 : List (Nat × Nat) := []
theorem refs1805ok : ∀ e∈refs1805, Imp [] e.1 e.2 := by
  simp [refs1805]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1805 : Imp [] 1805 6 := imp_okE (e:=(1805,6)) (E:=[]) (Q:=refs1805) (Or.inl rfl) (by decide +kernel) refs1805ok
def refs1813 : List (Nat × Nat) := []
theorem refs1813ok : ∀ e∈refs1813, Imp [] e.1 e.2 := by
  simp [refs1813]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1813 : Imp [] 1813 6 := imp_okE (e:=(1813,6)) (E:=[]) (Q:=refs1813) (Or.inl rfl) (by decide +kernel) refs1813ok
def refs2247 : List (Nat × Nat) := []
theorem refs2247ok : ∀ e∈refs2247, Imp [] e.1 e.2 := by
  simp [refs2247]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2247 : Imp [] 2247 6 := imp_okE (e:=(2247,6)) (E:=[]) (Q:=refs2247) (Or.inl rfl) (by decide +kernel) refs2247ok
def refs2259 : List (Nat × Nat) := []
theorem refs2259ok : ∀ e∈refs2259, Imp [] e.1 e.2 := by
  simp [refs2259]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2259 : Imp [] 2259 6 := imp_okE (e:=(2259,6)) (E:=[]) (Q:=refs2259) (Or.inl rfl) (by decide +kernel) refs2259ok
def refs2275 : List (Nat × Nat) := []
theorem refs2275ok : ∀ e∈refs2275, Imp [] e.1 e.2 := by
  simp [refs2275]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2275 : Imp [] 2275 6 := imp_okE (e:=(2275,6)) (E:=[]) (Q:=refs2275) (Or.inl rfl) (by decide +kernel) refs2275ok
def refs2277 : List (Nat × Nat) := []
theorem refs2277ok : ∀ e∈refs2277, Imp [] e.1 e.2 := by
  simp [refs2277]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2277 : Imp [] 2277 6 := imp_okE (e:=(2277,6)) (E:=[]) (Q:=refs2277) (Or.inl rfl) (by decide +kernel) refs2277ok
def refs2278 : List (Nat × Nat) := []
theorem refs2278ok : ∀ e∈refs2278, Imp [] e.1 e.2 := by
  simp [refs2278]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2278 : Imp [] 2278 6 := imp_okE (e:=(2278,6)) (E:=[]) (Q:=refs2278) (Or.inl rfl) (by decide +kernel) refs2278ok
def refs2289 : List (Nat × Nat) := []
theorem refs2289ok : ∀ e∈refs2289, Imp [] e.1 e.2 := by
  simp [refs2289]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2289 : Imp [] 2289 6 := imp_okE (e:=(2289,6)) (E:=[]) (Q:=refs2289) (Or.inl rfl) (by decide +kernel) refs2289ok
def refs2290 : List (Nat × Nat) := []
theorem refs2290ok : ∀ e∈refs2290, Imp [] e.1 e.2 := by
  simp [refs2290]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2290 : Imp [] 2290 6 := imp_okE (e:=(2290,6)) (E:=[]) (Q:=refs2290) (Or.inl rfl) (by decide +kernel) refs2290ok
def refs2439 : List (Nat × Nat) := []
theorem refs2439ok : ∀ e∈refs2439, Imp [] e.1 e.2 := by
  simp [refs2439]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2439 : Imp [] 2439 6 := imp_okE (e:=(2439,6)) (E:=[]) (Q:=refs2439) (Or.inl rfl) (by decide +kernel) refs2439ok
def refs2443 : List (Nat × Nat) := []
theorem refs2443ok : ∀ e∈refs2443, Imp [] e.1 e.2 := by
  simp [refs2443]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2443 : Imp [] 2443 6 := imp_okE (e:=(2443,6)) (E:=[]) (Q:=refs2443) (Or.inl rfl) (by decide +kernel) refs2443ok
def refs2451 : List (Nat × Nat) := []
theorem refs2451ok : ∀ e∈refs2451, Imp [] e.1 e.2 := by
  simp [refs2451]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2451 : Imp [] 2451 6 := imp_okE (e:=(2451,6)) (E:=[]) (Q:=refs2451) (Or.inl rfl) (by decide +kernel) refs2451ok
def refs2467 : List (Nat × Nat) := []
theorem refs2467ok : ∀ e∈refs2467, Imp [] e.1 e.2 := by
  simp [refs2467]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2467 : Imp [] 2467 6 := imp_okE (e:=(2467,6)) (E:=[]) (Q:=refs2467) (Or.inl rfl) (by decide +kernel) refs2467ok
def refs2631 : List (Nat × Nat) := []
theorem refs2631ok : ∀ e∈refs2631, Imp [] e.1 e.2 := by
  simp [refs2631]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2631 : Imp [] 2631 6 := imp_okE (e:=(2631,6)) (E:=[]) (Q:=refs2631) (Or.inl rfl) (by decide +kernel) refs2631ok
def refs2643 : List (Nat × Nat) := []
theorem refs2643ok : ∀ e∈refs2643, Imp [] e.1 e.2 := by
  simp [refs2643]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2643 : Imp [] 2643 6 := imp_okE (e:=(2643,6)) (E:=[]) (Q:=refs2643) (Or.inl rfl) (by decide +kernel) refs2643ok
def refs2645 : List (Nat × Nat) := []
theorem refs2645ok : ∀ e∈refs2645, Imp [] e.1 e.2 := by
  simp [refs2645]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2645 : Imp [] 2645 6 := imp_okE (e:=(2645,6)) (E:=[]) (Q:=refs2645) (Or.inl rfl) (by decide +kernel) refs2645ok
def refs2646 : List (Nat × Nat) := []
theorem refs2646ok : ∀ e∈refs2646, Imp [] e.1 e.2 := by
  simp [refs2646]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2646 : Imp [] 2646 6 := imp_okE (e:=(2646,6)) (E:=[]) (Q:=refs2646) (Or.inl rfl) (by decide +kernel) refs2646ok
def refs2659 : List (Nat × Nat) := []
theorem refs2659ok : ∀ e∈refs2659, Imp [] e.1 e.2 := by
  simp [refs2659]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2659 : Imp [] 2659 6 := imp_okE (e:=(2659,6)) (E:=[]) (Q:=refs2659) (Or.inl rfl) (by decide +kernel) refs2659ok
def refs2661 : List (Nat × Nat) := []
theorem refs2661ok : ∀ e∈refs2661, Imp [] e.1 e.2 := by
  simp [refs2661]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2661 : Imp [] 2661 6 := imp_okE (e:=(2661,6)) (E:=[]) (Q:=refs2661) (Or.inl rfl) (by decide +kernel) refs2661ok
def refs2662 : List (Nat × Nat) := []
theorem refs2662ok : ∀ e∈refs2662, Imp [] e.1 e.2 := by
  simp [refs2662]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2662 : Imp [] 2662 6 := imp_okE (e:=(2662,6)) (E:=[]) (Q:=refs2662) (Or.inl rfl) (by decide +kernel) refs2662ok
def refs2707 : List (Nat × Nat) := []
theorem refs2707ok : ∀ e∈refs2707, Imp [] e.1 e.2 := by
  simp [refs2707]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2707 : Imp [] 2707 6 := imp_okE (e:=(2707,6)) (E:=[]) (Q:=refs2707) (Or.inl rfl) (by decide +kernel) refs2707ok
def refs2709 : List (Nat × Nat) := []
theorem refs2709ok : ∀ e∈refs2709, Imp [] e.1 e.2 := by
  simp [refs2709]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2709 : Imp [] 2709 6 := imp_okE (e:=(2709,6)) (E:=[]) (Q:=refs2709) (Or.inl rfl) (by decide +kernel) refs2709ok
def refs2710 : List (Nat × Nat) := []
theorem refs2710ok : ∀ e∈refs2710, Imp [] e.1 e.2 := by
  simp [refs2710]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2710 : Imp [] 2710 6 := imp_okE (e:=(2710,6)) (E:=[]) (Q:=refs2710) (Or.inl rfl) (by decide +kernel) refs2710ok
def refs2823 : List (Nat × Nat) := []
theorem refs2823ok : ∀ e∈refs2823, Imp [] e.1 e.2 := by
  simp [refs2823]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2823 : Imp [] 2823 6 := imp_okE (e:=(2823,6)) (E:=[]) (Q:=refs2823) (Or.inl rfl) (by decide +kernel) refs2823ok
def refs3143 : List (Nat × Nat) := []
theorem refs3143ok : ∀ e∈refs3143, Imp [] e.1 e.2 := by
  simp [refs3143]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3143 : Imp [] 3143 6 := imp_okE (e:=(3143,6)) (E:=[]) (Q:=refs3143) (Or.inl rfl) (by decide +kernel) refs3143ok
def refs3155 : List (Nat × Nat) := []
theorem refs3155ok : ∀ e∈refs3155, Imp [] e.1 e.2 := by
  simp [refs3155]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3155 : Imp [] 3155 6 := imp_okE (e:=(3155,6)) (E:=[]) (Q:=refs3155) (Or.inl rfl) (by decide +kernel) refs3155ok
def refs3157 : List (Nat × Nat) := []
theorem refs3157ok : ∀ e∈refs3157, Imp [] e.1 e.2 := by
  simp [refs3157]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3157 : Imp [] 3157 6 := imp_okE (e:=(3157,6)) (E:=[]) (Q:=refs3157) (Or.inl rfl) (by decide +kernel) refs3157ok
def refs3158 : List (Nat × Nat) := []
theorem refs3158ok : ∀ e∈refs3158, Imp [] e.1 e.2 := by
  simp [refs3158]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3158 : Imp [] 3158 6 := imp_okE (e:=(3158,6)) (E:=[]) (Q:=refs3158) (Or.inl rfl) (by decide +kernel) refs3158ok
def refs3171 : List (Nat × Nat) := []
theorem refs3171ok : ∀ e∈refs3171, Imp [] e.1 e.2 := by
  simp [refs3171]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3171 : Imp [] 3171 6 := imp_okE (e:=(3171,6)) (E:=[]) (Q:=refs3171) (Or.inl rfl) (by decide +kernel) refs3171ok
def refs3185 : List (Nat × Nat) := []
theorem refs3185ok : ∀ e∈refs3185, Imp [] e.1 e.2 := by
  simp [refs3185]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3185 : Imp [] 3185 6 := imp_okE (e:=(3185,6)) (E:=[]) (Q:=refs3185) (Or.inl rfl) (by decide +kernel) refs3185ok
def refs3186 : List (Nat × Nat) := []
theorem refs3186ok : ∀ e∈refs3186, Imp [] e.1 e.2 := by
  simp [refs3186]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3186 : Imp [] 3186 6 := imp_okE (e:=(3186,6)) (E:=[]) (Q:=refs3186) (Or.inl rfl) (by decide +kernel) refs3186ok
def refs3219 : List (Nat × Nat) := []
theorem refs3219ok : ∀ e∈refs3219, Imp [] e.1 e.2 := by
  simp [refs3219]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3219 : Imp [] 3219 6 := imp_okE (e:=(3219,6)) (E:=[]) (Q:=refs3219) (Or.inl rfl) (by decide +kernel) refs3219ok
def refs3221 : List (Nat × Nat) := []
theorem refs3221ok : ∀ e∈refs3221, Imp [] e.1 e.2 := by
  simp [refs3221]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3221 : Imp [] 3221 6 := imp_okE (e:=(3221,6)) (E:=[]) (Q:=refs3221) (Or.inl rfl) (by decide +kernel) refs3221ok
def refs3222 : List (Nat × Nat) := []
theorem refs3222ok : ∀ e∈refs3222, Imp [] e.1 e.2 := by
  simp [refs3222]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3222 : Imp [] 3222 6 := imp_okE (e:=(3222,6)) (E:=[]) (Q:=refs3222) (Or.inl rfl) (by decide +kernel) refs3222ok
def refs3235 : List (Nat × Nat) := []
theorem refs3235ok : ∀ e∈refs3235, Imp [] e.1 e.2 := by
  simp [refs3235]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3235 : Imp [] 3235 6 := imp_okE (e:=(3235,6)) (E:=[]) (Q:=refs3235) (Or.inl rfl) (by decide +kernel) refs3235ok
def refs3237 : List (Nat × Nat) := []
theorem refs3237ok : ∀ e∈refs3237, Imp [] e.1 e.2 := by
  simp [refs3237]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3237 : Imp [] 3237 6 := imp_okE (e:=(3237,6)) (E:=[]) (Q:=refs3237) (Or.inl rfl) (by decide +kernel) refs3237ok
def refs3238 : List (Nat × Nat) := []
theorem refs3238ok : ∀ e∈refs3238, Imp [] e.1 e.2 := by
  simp [refs3238]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3238 : Imp [] 3238 6 := imp_okE (e:=(3238,6)) (E:=[]) (Q:=refs3238) (Or.inl rfl) (by decide +kernel) refs3238ok
def refs3335 : List (Nat × Nat) := []
theorem refs3335ok : ∀ e∈refs3335, Imp [] e.1 e.2 := by
  simp [refs3335]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3335 : Imp [] 3335 6 := imp_okE (e:=(3335,6)) (E:=[]) (Q:=refs3335) (Or.inl rfl) (by decide +kernel) refs3335ok
def refs3339 : List (Nat × Nat) := []
theorem refs3339ok : ∀ e∈refs3339, Imp [] e.1 e.2 := by
  simp [refs3339]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3339 : Imp [] 3339 6 := imp_okE (e:=(3339,6)) (E:=[]) (Q:=refs3339) (Or.inl rfl) (by decide +kernel) refs3339ok
def refs3347 : List (Nat × Nat) := []
theorem refs3347ok : ∀ e∈refs3347, Imp [] e.1 e.2 := by
  simp [refs3347]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3347 : Imp [] 3347 6 := imp_okE (e:=(3347,6)) (E:=[]) (Q:=refs3347) (Or.inl rfl) (by decide +kernel) refs3347ok
def refs3363 : List (Nat × Nat) := []
theorem refs3363ok : ∀ e∈refs3363, Imp [] e.1 e.2 := by
  simp [refs3363]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3363 : Imp [] 3363 6 := imp_okE (e:=(3363,6)) (E:=[]) (Q:=refs3363) (Or.inl rfl) (by decide +kernel) refs3363ok
def refs3619 : List (Nat × Nat) := []
theorem refs3619ok : ∀ e∈refs3619, Imp [] e.1 e.2 := by
  simp [refs3619]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3619 : Imp [] 3619 6 := imp_okE (e:=(3619,6)) (E:=[]) (Q:=refs3619) (Or.inl rfl) (by decide +kernel) refs3619ok
def refs3621 : List (Nat × Nat) := []
theorem refs3621ok : ∀ e∈refs3621, Imp [] e.1 e.2 := by
  simp [refs3621]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3621 : Imp [] 3621 6 := imp_okE (e:=(3621,6)) (E:=[]) (Q:=refs3621) (Or.inl rfl) (by decide +kernel) refs3621ok
def refs3622 : List (Nat × Nat) := []
theorem refs3622ok : ∀ e∈refs3622, Imp [] e.1 e.2 := by
  simp [refs3622]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3622 : Imp [] 3622 6 := imp_okE (e:=(3622,6)) (E:=[]) (Q:=refs3622) (Or.inl rfl) (by decide +kernel) refs3622ok
def refs1047 : List (Nat × Nat) := []
theorem refs1047ok : ∀ e∈refs1047, Imp [] e.1 e.2 := by
  simp [refs1047]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1047 : Imp [] 1047 6 := imp_okE (e:=(1047,6)) (E:=[]) (Q:=refs1047) (Or.inl rfl) (by decide +kernel) refs1047ok
def refs1063 : List (Nat × Nat) := []
theorem refs1063ok : ∀ e∈refs1063, Imp [] e.1 e.2 := by
  simp [refs1063]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1063 : Imp [] 1063 6 := imp_okE (e:=(1063,6)) (E:=[]) (Q:=refs1063) (Or.inl rfl) (by decide +kernel) refs1063ok
def refs1099 : List (Nat × Nat) := []
theorem refs1099ok : ∀ e∈refs1099, Imp [] e.1 e.2 := by
  simp [refs1099]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1099 : Imp [] 1099 6 := imp_okE (e:=(1099,6)) (E:=[]) (Q:=refs1099) (Or.inl rfl) (by decide +kernel) refs1099ok
def refs1177 : List (Nat × Nat) := []
theorem refs1177ok : ∀ e∈refs1177, Imp [] e.1 e.2 := by
  simp [refs1177]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1177 : Imp [] 1177 6 := imp_okE (e:=(1177,6)) (E:=[]) (Q:=refs1177) (Or.inl rfl) (by decide +kernel) refs1177ok
def refs1329 : List (Nat × Nat) := []
theorem refs1329ok : ∀ e∈refs1329, Imp [] e.1 e.2 := by
  simp [refs1329]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1329 : Imp [] 1329 6 := imp_okE (e:=(1329,6)) (E:=[]) (Q:=refs1329) (Or.inl rfl) (by decide +kernel) refs1329ok
def refs1547 : List (Nat × Nat) := []
theorem refs1547ok : ∀ e∈refs1547, Imp [] e.1 e.2 := by
  simp [refs1547]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1547 : Imp [] 1547 6 := imp_okE (e:=(1547,6)) (E:=[]) (Q:=refs1547) (Or.inl rfl) (by decide +kernel) refs1547ok
def refs1697 : List (Nat × Nat) := []
theorem refs1697ok : ∀ e∈refs1697, Imp [] e.1 e.2 := by
  simp [refs1697]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1697 : Imp [] 1697 6 := imp_okE (e:=(1697,6)) (E:=[]) (Q:=refs1697) (Or.inl rfl) (by decide +kernel) refs1697ok
def refs1825 : List (Nat × Nat) := []
theorem refs1825ok : ∀ e∈refs1825, Imp [] e.1 e.2 := by
  simp [refs1825]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1825 : Imp [] 1825 6 := imp_okE (e:=(1825,6)) (E:=[]) (Q:=refs1825) (Or.inl rfl) (by decide +kernel) refs1825ok
def refs2071 : List (Nat × Nat) := []
theorem refs2071ok : ∀ e∈refs2071, Imp [] e.1 e.2 := by
  simp [refs2071]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2071 : Imp [] 2071 6 := imp_okE (e:=(2071,6)) (E:=[]) (Q:=refs2071) (Or.inl rfl) (by decide +kernel) refs2071ok
def refs2087 : List (Nat × Nat) := []
theorem refs2087ok : ∀ e∈refs2087, Imp [] e.1 e.2 := by
  simp [refs2087]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2087 : Imp [] 2087 6 := imp_okE (e:=(2087,6)) (E:=[]) (Q:=refs2087) (Or.inl rfl) (by decide +kernel) refs2087ok
def refs2123 : List (Nat × Nat) := []
theorem refs2123ok : ∀ e∈refs2123, Imp [] e.1 e.2 := by
  simp [refs2123]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2123 : Imp [] 2123 6 := imp_okE (e:=(2123,6)) (E:=[]) (Q:=refs2123) (Or.inl rfl) (by decide +kernel) refs2123ok
def refs2571 : List (Nat × Nat) := []
theorem refs2571ok : ∀ e∈refs2571, Imp [] e.1 e.2 := by
  simp [refs2571]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2571 : Imp [] 2571 6 := imp_okE (e:=(2571,6)) (E:=[]) (Q:=refs2571) (Or.inl rfl) (by decide +kernel) refs2571ok
def refs1095 : List (Nat × Nat) := [(1223, 6), (1607, 6), (3143, 6)]
theorem refs1095ok : ∀ e∈refs1095, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1095,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1223
  · exact res1607
  · exact res3143
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1095 : Imp [] 1095 7 := imp_okE (e:=(1095,7)) (E:=[]) (Q:=refs1095) (Or.inl rfl) (by decide +kernel) refs1095ok
def refs1107 : List (Nat × Nat) := [(1235, 6), (1619, 6), (3155, 6)]
theorem refs1107ok : ∀ e∈refs1107, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1107,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1235
  · exact res1619
  · exact res3155
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1107 : Imp [] 1107 7 := imp_okE (e:=(1107,7)) (E:=[]) (Q:=refs1107) (Or.inl rfl) (by decide +kernel) refs1107ok
def refs1109 : List (Nat × Nat) := [(1237, 6), (1621, 6), (3157, 6)]
theorem refs1109ok : ∀ e∈refs1109, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1109,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1237
  · exact res1621
  · exact res3157
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1109 : Imp [] 1109 7 := imp_okE (e:=(1109,7)) (E:=[]) (Q:=refs1109) (Or.inl rfl) (by decide +kernel) refs1109ok
def refs1123 : List (Nat × Nat) := [(1251, 6), (1635, 6), (3171, 6)]
theorem refs1123ok : ∀ e∈refs1123, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1123,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1251
  · exact res1635
  · exact res3171
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1123 : Imp [] 1123 7 := imp_okE (e:=(1123,7)) (E:=[]) (Q:=refs1123) (Or.inl rfl) (by decide +kernel) refs1123ok
def refs1137 : List (Nat × Nat) := [(1265, 6), (1649, 6), (3185, 6)]
theorem refs1137ok : ∀ e∈refs1137, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1137,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1265
  · exact res1649
  · exact res3185
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1137 : Imp [] 1137 7 := imp_okE (e:=(1137,7)) (E:=[]) (Q:=refs1137) (Or.inl rfl) (by decide +kernel) refs1137ok
def refs1159 : List (Nat × Nat) := [(1223, 6), (1415, 6)]
theorem refs1159ok : ∀ e∈refs1159, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1159,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1223
  · exact res1415
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1159 : Imp [] 1159 7 := imp_okE (e:=(1159,7)) (E:=[]) (Q:=refs1159) (Or.inl rfl) (by decide +kernel) refs1159ok
def refs1163 : List (Nat × Nat) := [(1419, 6)]
theorem refs1163ok : ∀ e∈refs1163, Imp [] e.1 e.2 := one1 res1419
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1163 : Imp [] 1163 7 := imp_okE (e:=(1163,7)) (E:=[]) (Q:=refs1163) (Or.inl rfl) (by decide +kernel) refs1163ok
def refs1174 : List (Nat × Nat) := [(1686, 6), (3222, 6)]
theorem refs1174ok : ∀ e∈refs1174, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1174,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1686
  · exact res3222
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1174 : Imp [] 1174 7 := imp_okE (e:=(1174,7)) (E:=[]) (Q:=refs1174) (Or.inl rfl) (by decide +kernel) refs1174ok
def refs1187 : List (Nat × Nat) := [(1251, 6), (1443, 6), (3235, 6)]
theorem refs1187ok : ∀ e∈refs1187, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1187,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1251
  · exact res1443
  · exact res3235
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1187 : Imp [] 1187 7 := imp_okE (e:=(1187,7)) (E:=[]) (Q:=refs1187) (Or.inl rfl) (by decide +kernel) refs1187ok
def refs1189 : List (Nat × Nat) := [(3237, 6)]
theorem refs1189ok : ∀ e∈refs1189, Imp [] e.1 e.2 := one1 res3237
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1189 : Imp [] 1189 7 := imp_okE (e:=(1189,7)) (E:=[]) (Q:=refs1189) (Or.inl rfl) (by decide +kernel) refs1189ok
def refs1190 : List (Nat × Nat) := [(1254, 6), (3238, 6)]
theorem refs1190ok : ∀ e∈refs1190, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1190,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1254
  · exact res3238
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1190 : Imp [] 1190 7 := imp_okE (e:=(1190,7)) (E:=[]) (Q:=refs1190) (Or.inl rfl) (by decide +kernel) refs1190ok
def refs1193 : List (Nat × Nat) := [(1449, 6)]
theorem refs1193ok : ∀ e∈refs1193, Imp [] e.1 e.2 := one1 res1449
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1193 : Imp [] 1193 7 := imp_okE (e:=(1193,7)) (E:=[]) (Q:=refs1193) (Or.inl rfl) (by decide +kernel) refs1193ok
def refs1201 : List (Nat × Nat) := [(1265, 6)]
theorem refs1201ok : ∀ e∈refs1201, Imp [] e.1 e.2 := one1 res1265
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1201 : Imp [] 1201 7 := imp_okE (e:=(1201,7)) (E:=[]) (Q:=refs1201) (Or.inl rfl) (by decide +kernel) refs1201ok
def refs1202 : List (Nat × Nat) := [(1266, 6)]
theorem refs1202ok : ∀ e∈refs1202, Imp [] e.1 e.2 := one1 res1266
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1202 : Imp [] 1202 7 := imp_okE (e:=(1202,7)) (E:=[]) (Q:=refs1202) (Or.inl rfl) (by decide +kernel) refs1202ok
def refs1219 : List (Nat × Nat) := [(1223, 6), (1235, 6), (1251, 6)]
theorem refs1219ok : ∀ e∈refs1219, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1219,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1223
  · exact res1235
  · exact res1251
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1219 : Imp [] 1219 7 := imp_okE (e:=(1219,7)) (E:=[]) (Q:=refs1219) (Or.inl rfl) (by decide +kernel) refs1219ok
def refs1233 : List (Nat × Nat) := [(1235, 6), (1237, 6), (1265, 6)]
theorem refs1233ok : ∀ e∈refs1233, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1233,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1235
  · exact res1237
  · exact res1265
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1233 : Imp [] 1233 7 := imp_okE (e:=(1233,7)) (E:=[]) (Q:=refs1233) (Or.inl rfl) (by decide +kernel) refs1233ok
def refs1250 : List (Nat × Nat) := [(1251, 6), (1254, 6), (1266, 6)]
theorem refs1250ok : ∀ e∈refs1250, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1250,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1251
  · exact res1254
  · exact res1266
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1250 : Imp [] 1250 7 := imp_okE (e:=(1250,7)) (E:=[]) (Q:=refs1250) (Or.inl rfl) (by decide +kernel) refs1250ok
def refs1287 : List (Nat × Nat) := [(1415, 6), (1799, 6), (3335, 6)]
theorem refs1287ok : ∀ e∈refs1287, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1287,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1415
  · exact res1799
  · exact res3335
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1287 : Imp [] 1287 7 := imp_okE (e:=(1287,7)) (E:=[]) (Q:=refs1287) (Or.inl rfl) (by decide +kernel) refs1287ok
def refs1291 : List (Nat × Nat) := [(1419, 6), (3339, 6)]
theorem refs1291ok : ∀ e∈refs1291, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1291,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1419
  · exact res3339
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1291 : Imp [] 1291 7 := imp_okE (e:=(1291,7)) (E:=[]) (Q:=refs1291) (Or.inl rfl) (by decide +kernel) refs1291ok
def refs1293 : List (Nat × Nat) := [(1805, 6)]
theorem refs1293ok : ∀ e∈refs1293, Imp [] e.1 e.2 := one1 res1805
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1293 : Imp [] 1293 7 := imp_okE (e:=(1293,7)) (E:=[]) (Q:=refs1293) (Or.inl rfl) (by decide +kernel) refs1293ok
def refs1299 : List (Nat × Nat) := [(1427, 6), (3347, 6)]
theorem refs1299ok : ∀ e∈refs1299, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1299,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1427
  · exact res3347
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1299 : Imp [] 1299 7 := imp_okE (e:=(1299,7)) (E:=[]) (Q:=refs1299) (Or.inl rfl) (by decide +kernel) refs1299ok
def refs1301 : List (Nat × Nat) := [(1429, 6), (1813, 6)]
theorem refs1301ok : ∀ e∈refs1301, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1301,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1429
  · exact res1813
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1301 : Imp [] 1301 7 := imp_okE (e:=(1301,7)) (E:=[]) (Q:=refs1301) (Or.inl rfl) (by decide +kernel) refs1301ok
def refs1315 : List (Nat × Nat) := [(1443, 6), (3363, 6)]
theorem refs1315ok : ∀ e∈refs1315, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1315,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1443
  · exact res3363
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1315 : Imp [] 1315 7 := imp_okE (e:=(1315,7)) (E:=[]) (Q:=refs1315) (Or.inl rfl) (by decide +kernel) refs1315ok
def refs1413 : List (Nat × Nat) := [(1415, 6), (1429, 6)]
theorem refs1413ok : ∀ e∈refs1413, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1413,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1415
  · exact res1429
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1413 : Imp [] 1413 7 := imp_okE (e:=(1413,7)) (E:=[]) (Q:=refs1413) (Or.inl rfl) (by decide +kernel) refs1413ok
def refs1414 : List (Nat × Nat) := [(1415, 6)]
theorem refs1414ok : ∀ e∈refs1414, Imp [] e.1 e.2 := one1 res1415
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1414 : Imp [] 1414 7 := imp_okE (e:=(1414,7)) (E:=[]) (Q:=refs1414) (Or.inl rfl) (by decide +kernel) refs1414ok
def refs1417 : List (Nat × Nat) := [(1419, 6), (1449, 6)]
theorem refs1417ok : ∀ e∈refs1417, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1417,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1419
  · exact res1449
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1417 : Imp [] 1417 7 := imp_okE (e:=(1417,7)) (E:=[]) (Q:=refs1417) (Or.inl rfl) (by decide +kernel) refs1417ok
def refs1425 : List (Nat × Nat) := [(1427, 6), (1429, 6)]
theorem refs1425ok : ∀ e∈refs1425, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1425,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1427
  · exact res1429
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1425 : Imp [] 1425 7 := imp_okE (e:=(1425,7)) (E:=[]) (Q:=refs1425) (Or.inl rfl) (by decide +kernel) refs1425ok
def refs1441 : List (Nat × Nat) := [(1443, 6), (1449, 6)]
theorem refs1441ok : ∀ e∈refs1441, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1441,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1443
  · exact res1449
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1441 : Imp [] 1441 7 := imp_okE (e:=(1441,7)) (E:=[]) (Q:=refs1441) (Or.inl rfl) (by decide +kernel) refs1441ok
def refs1442 : List (Nat × Nat) := [(1443, 6)]
theorem refs1442ok : ∀ e∈refs1442, Imp [] e.1 e.2 := one1 res1443
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1442 : Imp [] 1442 7 := imp_okE (e:=(1442,7)) (E:=[]) (Q:=refs1442) (Or.inl rfl) (by decide +kernel) refs1442ok
def refs1549 : List (Nat × Nat) := [(1805, 6)]
theorem refs1549ok : ∀ e∈refs1549, Imp [] e.1 e.2 := one1 res1805
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1549 : Imp [] 1549 7 := imp_okE (e:=(1549,7)) (E:=[]) (Q:=refs1549) (Or.inl rfl) (by decide +kernel) refs1549ok
def refs1555 : List (Nat × Nat) := [(1619, 6), (1683, 6)]
theorem refs1555ok : ∀ e∈refs1555, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1555,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1619
  · exact res1683
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1555 : Imp [] 1555 7 := imp_okE (e:=(1555,7)) (E:=[]) (Q:=refs1555) (Or.inl rfl) (by decide +kernel) refs1555ok
def refs1557 : List (Nat × Nat) := [(1621, 6), (1685, 6), (1813, 6)]
theorem refs1557ok : ∀ e∈refs1557, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1557,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1621
  · exact res1685
  · exact res1813
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1557 : Imp [] 1557 7 := imp_okE (e:=(1557,7)) (E:=[]) (Q:=refs1557) (Or.inl rfl) (by decide +kernel) refs1557ok
def refs1558 : List (Nat × Nat) := [(1622, 6), (1686, 6)]
theorem refs1558ok : ∀ e∈refs1558, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1558,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1622
  · exact res1686
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1558 : Imp [] 1558 7 := imp_okE (e:=(1558,7)) (E:=[]) (Q:=refs1558) (Or.inl rfl) (by decide +kernel) refs1558ok
def refs1571 : List (Nat × Nat) := [(1635, 6), (3619, 6)]
theorem refs1571ok : ∀ e∈refs1571, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1571,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1635
  · exact res3619
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1571 : Imp [] 1571 7 := imp_okE (e:=(1571,7)) (E:=[]) (Q:=refs1571) (Or.inl rfl) (by decide +kernel) refs1571ok
def refs1573 : List (Nat × Nat) := [(3621, 6)]
theorem refs1573ok : ∀ e∈refs1573, Imp [] e.1 e.2 := one1 res3621
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1573 : Imp [] 1573 7 := imp_okE (e:=(1573,7)) (E:=[]) (Q:=refs1573) (Or.inl rfl) (by decide +kernel) refs1573ok
def refs1574 : List (Nat × Nat) := [(1638, 6), (3622, 6)]
theorem refs1574ok : ∀ e∈refs1574, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1574,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1638
  · exact res3622
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1574 : Imp [] 1574 7 := imp_okE (e:=(1574,7)) (E:=[]) (Q:=refs1574) (Or.inl rfl) (by decide +kernel) refs1574ok
def refs1585 : List (Nat × Nat) := [(1649, 6)]
theorem refs1585ok : ∀ e∈refs1585, Imp [] e.1 e.2 := one1 res1649
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1585 : Imp [] 1585 7 := imp_okE (e:=(1585,7)) (E:=[]) (Q:=refs1585) (Or.inl rfl) (by decide +kernel) refs1585ok
def refs1603 : List (Nat × Nat) := [(1607, 6), (1619, 6), (1635, 6)]
theorem refs1603ok : ∀ e∈refs1603, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1603,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1607
  · exact res1619
  · exact res1635
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1603 : Imp [] 1603 7 := imp_okE (e:=(1603,7)) (E:=[]) (Q:=refs1603) (Or.inl rfl) (by decide +kernel) refs1603ok
def refs1606 : List (Nat × Nat) := [(1607, 6), (1622, 6), (1638, 6)]
theorem refs1606ok : ∀ e∈refs1606, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1606,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1607
  · exact res1622
  · exact res1638
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1606 : Imp [] 1606 7 := imp_okE (e:=(1606,7)) (E:=[]) (Q:=refs1606) (Or.inl rfl) (by decide +kernel) refs1606ok
def refs1617 : List (Nat × Nat) := [(1619, 6), (1621, 6), (1649, 6)]
theorem refs1617ok : ∀ e∈refs1617, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1617,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1619
  · exact res1621
  · exact res1649
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1617 : Imp [] 1617 7 := imp_okE (e:=(1617,7)) (E:=[]) (Q:=refs1617) (Or.inl rfl) (by decide +kernel) refs1617ok
def refs1667 : List (Nat × Nat) := [(1683, 6)]
theorem refs1667ok : ∀ e∈refs1667, Imp [] e.1 e.2 := one1 res1683
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1667 : Imp [] 1667 7 := imp_okE (e:=(1667,7)) (E:=[]) (Q:=refs1667) (Or.inl rfl) (by decide +kernel) refs1667ok
def refs1669 : List (Nat × Nat) := [(1685, 6)]
theorem refs1669ok : ∀ e∈refs1669, Imp [] e.1 e.2 := one1 res1685
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1669 : Imp [] 1669 7 := imp_okE (e:=(1669,7)) (E:=[]) (Q:=refs1669) (Or.inl rfl) (by decide +kernel) refs1669ok
def refs1670 : List (Nat × Nat) := [(1686, 6)]
theorem refs1670ok : ∀ e∈refs1670, Imp [] e.1 e.2 := one1 res1686
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1670 : Imp [] 1670 7 := imp_okE (e:=(1670,7)) (E:=[]) (Q:=refs1670) (Or.inl rfl) (by decide +kernel) refs1670ok
def refs1681 : List (Nat × Nat) := [(1683, 6), (1685, 6)]
theorem refs1681ok : ∀ e∈refs1681, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1681,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1683
  · exact res1685
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1681 : Imp [] 1681 7 := imp_okE (e:=(1681,7)) (E:=[]) (Q:=refs1681) (Or.inl rfl) (by decide +kernel) refs1681ok
def refs1795 : List (Nat × Nat) := [(1799, 6)]
theorem refs1795ok : ∀ e∈refs1795, Imp [] e.1 e.2 := one1 res1799
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1795 : Imp [] 1795 7 := imp_okE (e:=(1795,7)) (E:=[]) (Q:=refs1795) (Or.inl rfl) (by decide +kernel) refs1795ok
def refs1797 : List (Nat × Nat) := [(1799, 6), (1805, 6), (1813, 6)]
theorem refs1797ok : ∀ e∈refs1797, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1797,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1799
  · exact res1805
  · exact res1813
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1797 : Imp [] 1797 7 := imp_okE (e:=(1797,7)) (E:=[]) (Q:=refs1797) (Or.inl rfl) (by decide +kernel) refs1797ok
def refs1798 : List (Nat × Nat) := [(1799, 6)]
theorem refs1798ok : ∀ e∈refs1798, Imp [] e.1 e.2 := one1 res1799
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1798 : Imp [] 1798 7 := imp_okE (e:=(1798,7)) (E:=[]) (Q:=refs1798) (Or.inl rfl) (by decide +kernel) refs1798ok
def refs1801 : List (Nat × Nat) := [(1805, 6)]
theorem refs1801ok : ∀ e∈refs1801, Imp [] e.1 e.2 := one1 res1805
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1801 : Imp [] 1801 7 := imp_okE (e:=(1801,7)) (E:=[]) (Q:=refs1801) (Or.inl rfl) (by decide +kernel) refs1801ok
def refs1809 : List (Nat × Nat) := [(1813, 6)]
theorem refs1809ok : ∀ e∈refs1809, Imp [] e.1 e.2 := one1 res1813
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1809 : Imp [] 1809 7 := imp_okE (e:=(1809,7)) (E:=[]) (Q:=refs1809) (Or.inl rfl) (by decide +kernel) refs1809ok
def refs2119 : List (Nat × Nat) := [(2247, 6), (2631, 6), (3143, 6)]
theorem refs2119ok : ∀ e∈refs2119, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2119,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2247
  · exact res2631
  · exact res3143
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2119 : Imp [] 2119 7 := imp_okE (e:=(2119,7)) (E:=[]) (Q:=refs2119) (Or.inl rfl) (by decide +kernel) refs2119ok
def refs2131 : List (Nat × Nat) := [(2259, 6), (2643, 6), (3155, 6)]
theorem refs2131ok : ∀ e∈refs2131, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2131,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2259
  · exact res2643
  · exact res3155
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2131 : Imp [] 2131 7 := imp_okE (e:=(2131,7)) (E:=[]) (Q:=refs2131) (Or.inl rfl) (by decide +kernel) refs2131ok
def refs2147 : List (Nat × Nat) := [(2275, 6), (2659, 6), (3171, 6)]
theorem refs2147ok : ∀ e∈refs2147, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2147,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2275
  · exact res2659
  · exact res3171
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2147 : Imp [] 2147 7 := imp_okE (e:=(2147,7)) (E:=[]) (Q:=refs2147) (Or.inl rfl) (by decide +kernel) refs2147ok
def refs2183 : List (Nat × Nat) := [(2247, 6), (2439, 6)]
theorem refs2183ok : ∀ e∈refs2183, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2183,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2247
  · exact res2439
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2183 : Imp [] 2183 7 := imp_okE (e:=(2183,7)) (E:=[]) (Q:=refs2183) (Or.inl rfl) (by decide +kernel) refs2183ok
def refs2187 : List (Nat × Nat) := [(2443, 6)]
theorem refs2187ok : ∀ e∈refs2187, Imp [] e.1 e.2 := one1 res2443
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2187 : Imp [] 2187 7 := imp_okE (e:=(2187,7)) (E:=[]) (Q:=refs2187) (Or.inl rfl) (by decide +kernel) refs2187ok
def refs2197 : List (Nat × Nat) := [(2709, 6), (3221, 6)]
theorem refs2197ok : ∀ e∈refs2197, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2197,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2709
  · exact res3221
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2197 : Imp [] 2197 7 := imp_okE (e:=(2197,7)) (E:=[]) (Q:=refs2197) (Or.inl rfl) (by decide +kernel) refs2197ok
def refs2198 : List (Nat × Nat) := [(2710, 6), (3222, 6)]
theorem refs2198ok : ∀ e∈refs2198, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2198,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2710
  · exact res3222
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2198 : Imp [] 2198 7 := imp_okE (e:=(2198,7)) (E:=[]) (Q:=refs2198) (Or.inl rfl) (by decide +kernel) refs2198ok
def refs2211 : List (Nat × Nat) := [(2275, 6), (2467, 6), (3235, 6)]
theorem refs2211ok : ∀ e∈refs2211, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2211,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2275
  · exact res2467
  · exact res3235
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2211 : Imp [] 2211 7 := imp_okE (e:=(2211,7)) (E:=[]) (Q:=refs2211) (Or.inl rfl) (by decide +kernel) refs2211ok
def refs2213 : List (Nat × Nat) := [(2277, 6), (3237, 6)]
theorem refs2213ok : ∀ e∈refs2213, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2213,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2277
  · exact res3237
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2213 : Imp [] 2213 7 := imp_okE (e:=(2213,7)) (E:=[]) (Q:=refs2213) (Or.inl rfl) (by decide +kernel) refs2213ok
def refs2214 : List (Nat × Nat) := [(2278, 6), (3238, 6)]
theorem refs2214ok : ∀ e∈refs2214, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2214,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2278
  · exact res3238
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2214 : Imp [] 2214 7 := imp_okE (e:=(2214,7)) (E:=[]) (Q:=refs2214) (Or.inl rfl) (by decide +kernel) refs2214ok
def refs2225 : List (Nat × Nat) := [(2289, 6)]
theorem refs2225ok : ∀ e∈refs2225, Imp [] e.1 e.2 := one1 res2289
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2225 : Imp [] 2225 7 := imp_okE (e:=(2225,7)) (E:=[]) (Q:=refs2225) (Or.inl rfl) (by decide +kernel) refs2225ok
def refs2226 : List (Nat × Nat) := [(2290, 6)]
theorem refs2226ok : ∀ e∈refs2226, Imp [] e.1 e.2 := one1 res2290
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2226 : Imp [] 2226 7 := imp_okE (e:=(2226,7)) (E:=[]) (Q:=refs2226) (Or.inl rfl) (by decide +kernel) refs2226ok
def refs2243 : List (Nat × Nat) := [(2247, 6), (2259, 6), (2275, 6)]
theorem refs2243ok : ∀ e∈refs2243, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2243,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2247
  · exact res2259
  · exact res2275
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2243 : Imp [] 2243 7 := imp_okE (e:=(2243,7)) (E:=[]) (Q:=refs2243) (Or.inl rfl) (by decide +kernel) refs2243ok
def refs2273 : List (Nat × Nat) := [(2275, 6), (2277, 6), (2289, 6)]
theorem refs2273ok : ∀ e∈refs2273, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2273,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2275
  · exact res2277
  · exact res2289
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2273 : Imp [] 2273 7 := imp_okE (e:=(2273,7)) (E:=[]) (Q:=refs2273) (Or.inl rfl) (by decide +kernel) refs2273ok
def refs2274 : List (Nat × Nat) := [(2275, 6), (2278, 6), (2290, 6)]
theorem refs2274ok : ∀ e∈refs2274, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2274,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2275
  · exact res2278
  · exact res2290
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2274 : Imp [] 2274 7 := imp_okE (e:=(2274,7)) (E:=[]) (Q:=refs2274) (Or.inl rfl) (by decide +kernel) refs2274ok
def refs2311 : List (Nat × Nat) := [(2439, 6), (2823, 6), (3335, 6)]
theorem refs2311ok : ∀ e∈refs2311, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2311,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2439
  · exact res2823
  · exact res3335
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2311 : Imp [] 2311 7 := imp_okE (e:=(2311,7)) (E:=[]) (Q:=refs2311) (Or.inl rfl) (by decide +kernel) refs2311ok
def refs2315 : List (Nat × Nat) := [(2443, 6), (3339, 6)]
theorem refs2315ok : ∀ e∈refs2315, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2315,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2443
  · exact res3339
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2315 : Imp [] 2315 7 := imp_okE (e:=(2315,7)) (E:=[]) (Q:=refs2315) (Or.inl rfl) (by decide +kernel) refs2315ok
def refs2323 : List (Nat × Nat) := [(2451, 6), (3347, 6)]
theorem refs2323ok : ∀ e∈refs2323, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2323,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2451
  · exact res3347
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2323 : Imp [] 2323 7 := imp_okE (e:=(2323,7)) (E:=[]) (Q:=refs2323) (Or.inl rfl) (by decide +kernel) refs2323ok
def refs2339 : List (Nat × Nat) := [(2467, 6), (3363, 6)]
theorem refs2339ok : ∀ e∈refs2339, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2339,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2467
  · exact res3363
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2339 : Imp [] 2339 7 := imp_okE (e:=(2339,7)) (E:=[]) (Q:=refs2339) (Or.inl rfl) (by decide +kernel) refs2339ok
def refs2437 : List (Nat × Nat) := [(2439, 6)]
theorem refs2437ok : ∀ e∈refs2437, Imp [] e.1 e.2 := one1 res2439
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2437 : Imp [] 2437 7 := imp_okE (e:=(2437,7)) (E:=[]) (Q:=refs2437) (Or.inl rfl) (by decide +kernel) refs2437ok
def refs2438 : List (Nat × Nat) := [(2439, 6)]
theorem refs2438ok : ∀ e∈refs2438, Imp [] e.1 e.2 := one1 res2439
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2438 : Imp [] 2438 7 := imp_okE (e:=(2438,7)) (E:=[]) (Q:=refs2438) (Or.inl rfl) (by decide +kernel) refs2438ok
def refs2465 : List (Nat × Nat) := [(2467, 6)]
theorem refs2465ok : ∀ e∈refs2465, Imp [] e.1 e.2 := one1 res2467
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2465 : Imp [] 2465 7 := imp_okE (e:=(2465,7)) (E:=[]) (Q:=refs2465) (Or.inl rfl) (by decide +kernel) refs2465ok
def refs2466 : List (Nat × Nat) := [(2467, 6)]
theorem refs2466ok : ∀ e∈refs2466, Imp [] e.1 e.2 := one1 res2467
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2466 : Imp [] 2466 7 := imp_okE (e:=(2466,7)) (E:=[]) (Q:=refs2466) (Or.inl rfl) (by decide +kernel) refs2466ok
def refs2579 : List (Nat × Nat) := [(2643, 6), (2707, 6)]
theorem refs2579ok : ∀ e∈refs2579, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2579,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2643
  · exact res2707
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2579 : Imp [] 2579 7 := imp_okE (e:=(2579,7)) (E:=[]) (Q:=refs2579) (Or.inl rfl) (by decide +kernel) refs2579ok
def refs2581 : List (Nat × Nat) := [(2645, 6), (2709, 6)]
theorem refs2581ok : ∀ e∈refs2581, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2581,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2645
  · exact res2709
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2581 : Imp [] 2581 7 := imp_okE (e:=(2581,7)) (E:=[]) (Q:=refs2581) (Or.inl rfl) (by decide +kernel) refs2581ok
def refs2582 : List (Nat × Nat) := [(2646, 6), (2710, 6)]
theorem refs2582ok : ∀ e∈refs2582, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2582,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2646
  · exact res2710
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2582 : Imp [] 2582 7 := imp_okE (e:=(2582,7)) (E:=[]) (Q:=refs2582) (Or.inl rfl) (by decide +kernel) refs2582ok
def refs2595 : List (Nat × Nat) := [(2659, 6), (3619, 6)]
theorem refs2595ok : ∀ e∈refs2595, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2595,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2659
  · exact res3619
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2595 : Imp [] 2595 7 := imp_okE (e:=(2595,7)) (E:=[]) (Q:=refs2595) (Or.inl rfl) (by decide +kernel) refs2595ok
def refs2597 : List (Nat × Nat) := [(2661, 6), (3621, 6)]
theorem refs2597ok : ∀ e∈refs2597, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2597,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2661
  · exact res3621
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2597 : Imp [] 2597 7 := imp_okE (e:=(2597,7)) (E:=[]) (Q:=refs2597) (Or.inl rfl) (by decide +kernel) refs2597ok
def refs2598 : List (Nat × Nat) := [(2662, 6), (3622, 6)]
theorem refs2598ok : ∀ e∈refs2598, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2598,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2662
  · exact res3622
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2598 : Imp [] 2598 7 := imp_okE (e:=(2598,7)) (E:=[]) (Q:=refs2598) (Or.inl rfl) (by decide +kernel) refs2598ok
def refs2627 : List (Nat × Nat) := [(2631, 6), (2643, 6), (2659, 6)]
theorem refs2627ok : ∀ e∈refs2627, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2627,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2631
  · exact res2643
  · exact res2659
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2627 : Imp [] 2627 7 := imp_okE (e:=(2627,7)) (E:=[]) (Q:=refs2627) (Or.inl rfl) (by decide +kernel) refs2627ok
def refs2629 : List (Nat × Nat) := [(2631, 6), (2645, 6), (2661, 6)]
theorem refs2629ok : ∀ e∈refs2629, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2629,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2631
  · exact res2645
  · exact res2661
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2629 : Imp [] 2629 7 := imp_okE (e:=(2629,7)) (E:=[]) (Q:=refs2629) (Or.inl rfl) (by decide +kernel) refs2629ok
def refs2630 : List (Nat × Nat) := [(2631, 6), (2646, 6), (2662, 6)]
theorem refs2630ok : ∀ e∈refs2630, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2630,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2631
  · exact res2646
  · exact res2662
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2630 : Imp [] 2630 7 := imp_okE (e:=(2630,7)) (E:=[]) (Q:=refs2630) (Or.inl rfl) (by decide +kernel) refs2630ok
def refs2691 : List (Nat × Nat) := [(2707, 6)]
theorem refs2691ok : ∀ e∈refs2691, Imp [] e.1 e.2 := one1 res2707
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2691 : Imp [] 2691 7 := imp_okE (e:=(2691,7)) (E:=[]) (Q:=refs2691) (Or.inl rfl) (by decide +kernel) refs2691ok
def refs2693 : List (Nat × Nat) := [(2709, 6)]
theorem refs2693ok : ∀ e∈refs2693, Imp [] e.1 e.2 := one1 res2709
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2693 : Imp [] 2693 7 := imp_okE (e:=(2693,7)) (E:=[]) (Q:=refs2693) (Or.inl rfl) (by decide +kernel) refs2693ok
def refs2694 : List (Nat × Nat) := [(2710, 6)]
theorem refs2694ok : ∀ e∈refs2694, Imp [] e.1 e.2 := one1 res2710
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2694 : Imp [] 2694 7 := imp_okE (e:=(2694,7)) (E:=[]) (Q:=refs2694) (Or.inl rfl) (by decide +kernel) refs2694ok
def refs2819 : List (Nat × Nat) := [(2823, 6)]
theorem refs2819ok : ∀ e∈refs2819, Imp [] e.1 e.2 := one1 res2823
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2819 : Imp [] 2819 7 := imp_okE (e:=(2819,7)) (E:=[]) (Q:=refs2819) (Or.inl rfl) (by decide +kernel) refs2819ok
def refs2821 : List (Nat × Nat) := [(2823, 6)]
theorem refs2821ok : ∀ e∈refs2821, Imp [] e.1 e.2 := one1 res2823
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2821 : Imp [] 2821 7 := imp_okE (e:=(2821,7)) (E:=[]) (Q:=refs2821) (Or.inl rfl) (by decide +kernel) refs2821ok
def refs2822 : List (Nat × Nat) := [(2823, 6)]
theorem refs2822ok : ∀ e∈refs2822, Imp [] e.1 e.2 := one1 res2823
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2822 : Imp [] 2822 7 := imp_okE (e:=(2822,7)) (E:=[]) (Q:=refs2822) (Or.inl rfl) (by decide +kernel) refs2822ok
def refs3079 : List (Nat × Nat) := [(3143, 6), (3335, 6)]
theorem refs3079ok : ∀ e∈refs3079, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3079,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3143
  · exact res3335
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3079 : Imp [] 3079 7 := imp_okE (e:=(3079,7)) (E:=[]) (Q:=refs3079) (Or.inl rfl) (by decide +kernel) refs3079ok
def refs3083 : List (Nat × Nat) := [(3339, 6)]
theorem refs3083ok : ∀ e∈refs3083, Imp [] e.1 e.2 := one1 res3339
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3083 : Imp [] 3083 7 := imp_okE (e:=(3083,7)) (E:=[]) (Q:=refs3083) (Or.inl rfl) (by decide +kernel) refs3083ok
def refs3091 : List (Nat × Nat) := [(3155, 6), (3219, 6), (3347, 6)]
theorem refs3091ok : ∀ e∈refs3091, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3091,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res3155
  · exact res3219
  · exact res3347
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3091 : Imp [] 3091 7 := imp_okE (e:=(3091,7)) (E:=[]) (Q:=refs3091) (Or.inl rfl) (by decide +kernel) refs3091ok
def refs3093 : List (Nat × Nat) := [(3157, 6), (3221, 6)]
theorem refs3093ok : ∀ e∈refs3093, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3093,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3157
  · exact res3221
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3093 : Imp [] 3093 7 := imp_okE (e:=(3093,7)) (E:=[]) (Q:=refs3093) (Or.inl rfl) (by decide +kernel) refs3093ok
def refs3094 : List (Nat × Nat) := [(3158, 6), (3222, 6)]
theorem refs3094ok : ∀ e∈refs3094, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3094,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3158
  · exact res3222
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3094 : Imp [] 3094 7 := imp_okE (e:=(3094,7)) (E:=[]) (Q:=refs3094) (Or.inl rfl) (by decide +kernel) refs3094ok
def refs3109 : List (Nat × Nat) := [(3237, 6), (3621, 6)]
theorem refs3109ok : ∀ e∈refs3109, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3109,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3237
  · exact res3621
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3109 : Imp [] 3109 7 := imp_okE (e:=(3109,7)) (E:=[]) (Q:=refs3109) (Or.inl rfl) (by decide +kernel) refs3109ok
def refs3110 : List (Nat × Nat) := [(3238, 6), (3622, 6)]
theorem refs3110ok : ∀ e∈refs3110, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3110,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3238
  · exact res3622
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3110 : Imp [] 3110 7 := imp_okE (e:=(3110,7)) (E:=[]) (Q:=refs3110) (Or.inl rfl) (by decide +kernel) refs3110ok
def refs3121 : List (Nat × Nat) := [(3185, 6)]
theorem refs3121ok : ∀ e∈refs3121, Imp [] e.1 e.2 := one1 res3185
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3121 : Imp [] 3121 7 := imp_okE (e:=(3121,7)) (E:=[]) (Q:=refs3121) (Or.inl rfl) (by decide +kernel) refs3121ok
def refs3122 : List (Nat × Nat) := [(3186, 6)]
theorem refs3122ok : ∀ e∈refs3122, Imp [] e.1 e.2 := one1 res3186
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3122 : Imp [] 3122 7 := imp_okE (e:=(3122,7)) (E:=[]) (Q:=refs3122) (Or.inl rfl) (by decide +kernel) refs3122ok
def refs3139 : List (Nat × Nat) := [(3143, 6), (3155, 6), (3171, 6)]
theorem refs3139ok : ∀ e∈refs3139, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3139,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res3143
  · exact res3155
  · exact res3171
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3139 : Imp [] 3139 7 := imp_okE (e:=(3139,7)) (E:=[]) (Q:=refs3139) (Or.inl rfl) (by decide +kernel) refs3139ok
def refs3153 : List (Nat × Nat) := [(3155, 6), (3157, 6), (3185, 6)]
theorem refs3153ok : ∀ e∈refs3153, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3153,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res3155
  · exact res3157
  · exact res3185
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3153 : Imp [] 3153 7 := imp_okE (e:=(3153,7)) (E:=[]) (Q:=refs3153) (Or.inl rfl) (by decide +kernel) refs3153ok
def refs3154 : List (Nat × Nat) := [(3155, 6), (3158, 6), (3186, 6)]
theorem refs3154ok : ∀ e∈refs3154, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3154,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res3155
  · exact res3158
  · exact res3186
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3154 : Imp [] 3154 7 := imp_okE (e:=(3154,7)) (E:=[]) (Q:=refs3154) (Or.inl rfl) (by decide +kernel) refs3154ok
def refs3203 : List (Nat × Nat) := [(3219, 6), (3235, 6)]
theorem refs3203ok : ∀ e∈refs3203, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3203,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3219
  · exact res3235
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3203 : Imp [] 3203 7 := imp_okE (e:=(3203,7)) (E:=[]) (Q:=refs3203) (Or.inl rfl) (by decide +kernel) refs3203ok
def refs3217 : List (Nat × Nat) := [(3219, 6), (3221, 6)]
theorem refs3217ok : ∀ e∈refs3217, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3217,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3219
  · exact res3221
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3217 : Imp [] 3217 7 := imp_okE (e:=(3217,7)) (E:=[]) (Q:=refs3217) (Or.inl rfl) (by decide +kernel) refs3217ok
def refs3218 : List (Nat × Nat) := [(3219, 6), (3222, 6)]
theorem refs3218ok : ∀ e∈refs3218, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3218,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3219
  · exact res3222
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3218 : Imp [] 3218 7 := imp_okE (e:=(3218,7)) (E:=[]) (Q:=refs3218) (Or.inl rfl) (by decide +kernel) refs3218ok
def refs3233 : List (Nat × Nat) := [(3235, 6), (3237, 6)]
theorem refs3233ok : ∀ e∈refs3233, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3233,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3235
  · exact res3237
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3233 : Imp [] 3233 7 := imp_okE (e:=(3233,7)) (E:=[]) (Q:=refs3233) (Or.inl rfl) (by decide +kernel) refs3233ok
def refs3234 : List (Nat × Nat) := [(3235, 6), (3238, 6)]
theorem refs3234ok : ∀ e∈refs3234, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3234,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3235
  · exact res3238
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3234 : Imp [] 3234 7 := imp_okE (e:=(3234,7)) (E:=[]) (Q:=refs3234) (Or.inl rfl) (by decide +kernel) refs3234ok
def refs3333 : List (Nat × Nat) := [(3335, 6)]
theorem refs3333ok : ∀ e∈refs3333, Imp [] e.1 e.2 := one1 res3335
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3333 : Imp [] 3333 7 := imp_okE (e:=(3333,7)) (E:=[]) (Q:=refs3333) (Or.inl rfl) (by decide +kernel) refs3333ok
def refs3334 : List (Nat × Nat) := [(3335, 6)]
theorem refs3334ok : ∀ e∈refs3334, Imp [] e.1 e.2 := one1 res3335
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3334 : Imp [] 3334 7 := imp_okE (e:=(3334,7)) (E:=[]) (Q:=refs3334) (Or.inl rfl) (by decide +kernel) refs3334ok
def refs3345 : List (Nat × Nat) := [(3347, 6)]
theorem refs3345ok : ∀ e∈refs3345, Imp [] e.1 e.2 := one1 res3347
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3345 : Imp [] 3345 7 := imp_okE (e:=(3345,7)) (E:=[]) (Q:=refs3345) (Or.inl rfl) (by decide +kernel) refs3345ok
def refs3587 : List (Nat × Nat) := [(3619, 6)]
theorem refs3587ok : ∀ e∈refs3587, Imp [] e.1 e.2 := one1 res3619
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3587 : Imp [] 3587 7 := imp_okE (e:=(3587,7)) (E:=[]) (Q:=refs3587) (Or.inl rfl) (by decide +kernel) refs3587ok
def refs3589 : List (Nat × Nat) := [(3621, 6)]
theorem refs3589ok : ∀ e∈refs3589, Imp [] e.1 e.2 := one1 res3621
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3589 : Imp [] 3589 7 := imp_okE (e:=(3589,7)) (E:=[]) (Q:=refs3589) (Or.inl rfl) (by decide +kernel) refs3589ok
def refs3590 : List (Nat × Nat) := [(3622, 6)]
theorem refs3590ok : ∀ e∈refs3590, Imp [] e.1 e.2 := one1 res3622
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3590 : Imp [] 3590 7 := imp_okE (e:=(3590,7)) (E:=[]) (Q:=refs3590) (Or.inl rfl) (by decide +kernel) refs3590ok
def refs1171 : List (Nat × Nat) := [(1235, 6), (1427, 6), (1683, 6), (3219, 6)]
theorem refs1171ok : ∀ e∈refs1171, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1171,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1235
  · exact res1427
  · exact res1683
  · exact res3219
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1171 : Imp [] 1171 8 := imp_okE (e:=(1171,8)) (E:=[]) (Q:=refs1171) (Or.inl rfl) (by decide +kernel) refs1171ok
def refs1173 : List (Nat × Nat) := [(1237, 6), (1429, 6), (1685, 6), (3221, 6)]
theorem refs1173ok : ∀ e∈refs1173, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1173,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1237
  · exact res1429
  · exact res1685
  · exact res3221
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1173 : Imp [] 1173 8 := imp_okE (e:=(1173,8)) (E:=[]) (Q:=refs1173) (Or.inl rfl) (by decide +kernel) refs1173ok
def refs1411 : List (Nat × Nat) := [(1415, 6), (1419, 6), (1427, 6), (1443, 6)]
theorem refs1411ok : ∀ e∈refs1411, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1411,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1415
  · exact res1419
  · exact res1427
  · exact res1443
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1411 : Imp [] 1411 8 := imp_okE (e:=(1411,8)) (E:=[]) (Q:=refs1411) (Or.inl rfl) (by decide +kernel) refs1411ok
def refs2195 : List (Nat × Nat) := [(2259, 6), (2451, 6), (2707, 6), (3219, 6)]
theorem refs2195ok : ∀ e∈refs2195, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2195,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2259
  · exact res2451
  · exact res2707
  · exact res3219
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2195 : Imp [] 2195 8 := imp_okE (e:=(2195,8)) (E:=[]) (Q:=refs2195) (Or.inl rfl) (by decide +kernel) refs2195ok
def refs2435 : List (Nat × Nat) := [(2439, 6), (2443, 6), (2451, 6), (2467, 6)]
theorem refs2435ok : ∀ e∈refs2435, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2435,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2439
  · exact res2443
  · exact res2451
  · exact res2467
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2435 : Imp [] 2435 8 := imp_okE (e:=(2435,8)) (E:=[]) (Q:=refs2435) (Or.inl rfl) (by decide +kernel) refs2435ok
def refs3107 : List (Nat × Nat) := [(3171, 6), (3235, 6), (3363, 6), (3619, 6)]
theorem refs3107ok : ∀ e∈refs3107, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3107,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res3171
  · exact res3235
  · exact res3363
  · exact res3619
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3107 : Imp [] 3107 8 := imp_okE (e:=(3107,8)) (E:=[]) (Q:=refs3107) (Or.inl rfl) (by decide +kernel) refs3107ok
def refs3331 : List (Nat × Nat) := [(3335, 6), (3339, 6), (3347, 6), (3363, 6)]
theorem refs3331ok : ∀ e∈refs3331, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3331,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res3335
  · exact res3339
  · exact res3347
  · exact res3363
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3331 : Imp [] 3331 8 := imp_okE (e:=(3331,8)) (E:=[]) (Q:=refs3331) (Or.inl rfl) (by decide +kernel) refs3331ok
def refs1031 : List (Nat × Nat) := [(1223, 6), (1415, 6), (1607, 6), (1799, 6), (1095, 7), (1159, 7), (1287, 7), (3079, 7)]
theorem refs1031ok : ∀ e∈refs1031, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1031,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1223
  · exact res1415
  · exact res1607
  · exact res1799
  · exact res1095
  · exact res1159
  · exact res1287
  · exact res3079
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1031 : Imp [] 1031 8 := imp_okE (e:=(1031,8)) (E:=[]) (Q:=refs1031) (Or.inl rfl) (by decide +kernel) refs1031ok
def refs1035 : List (Nat × Nat) := [(1099, 6), (1419, 6), (1547, 6), (3339, 6), (1163, 7), (1291, 7), (3083, 7)]
theorem refs1035ok : ∀ e∈refs1035, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1035,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1099
  · exact res1419
  · exact res1547
  · exact res3339
  · exact res1163
  · exact res1291
  · exact res3083
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1035 : Imp [] 1035 8 := imp_okE (e:=(1035,8)) (E:=[]) (Q:=refs1035) (Or.inl rfl) (by decide +kernel) refs1035ok
def refs1037 : List (Nat × Nat) := [(1805, 6), (1293, 7), (1549, 7)]
theorem refs1037ok : ∀ e∈refs1037, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1037,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1805
  · exact res1293
  · exact res1549
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1037 : Imp [] 1037 8 := imp_okE (e:=(1037,8)) (E:=[]) (Q:=refs1037) (Or.inl rfl) (by decide +kernel) refs1037ok
def refs1046 : List (Nat × Nat) := [(1047, 6), (1622, 6), (1686, 6), (3158, 6), (3222, 6), (1174, 7), (1558, 7), (3094, 7)]
theorem refs1046ok : ∀ e∈refs1046, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1046,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1047
  · exact res1622
  · exact res1686
  · exact res3158
  · exact res3222
  · exact res1174
  · exact res1558
  · exact res3094
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1046 : Imp [] 1046 8 := imp_okE (e:=(1046,8)) (E:=[]) (Q:=refs1046) (Or.inl rfl) (by decide +kernel) refs1046ok
def refs1061 : List (Nat × Nat) := [(1063, 6), (3237, 6), (3621, 6), (1189, 7), (1573, 7), (3109, 7)]
theorem refs1061ok : ∀ e∈refs1061, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1061,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1063
  · exact res3237
  · exact res3621
  · exact res1189
  · exact res1573
  · exact res3109
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1061 : Imp [] 1061 8 := imp_okE (e:=(1061,8)) (E:=[]) (Q:=refs1061) (Or.inl rfl) (by decide +kernel) refs1061ok
def refs1062 : List (Nat × Nat) := [(1063, 6), (1254, 6), (1638, 6), (3238, 6), (3622, 6), (1190, 7), (1574, 7), (3110, 7)]
theorem refs1062ok : ∀ e∈refs1062, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1062,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1063
  · exact res1254
  · exact res1638
  · exact res3238
  · exact res3622
  · exact res1190
  · exact res1574
  · exact res3110
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1062 : Imp [] 1062 8 := imp_okE (e:=(1062,8)) (E:=[]) (Q:=refs1062) (Or.inl rfl) (by decide +kernel) refs1062ok
def refs1073 : List (Nat × Nat) := [(1265, 6), (1329, 6), (1649, 6), (3185, 6), (1137, 7), (1201, 7), (1585, 7), (3121, 7)]
theorem refs1073ok : ∀ e∈refs1073, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1073,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1265
  · exact res1329
  · exact res1649
  · exact res3185
  · exact res1137
  · exact res1201
  · exact res1585
  · exact res3121
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1073 : Imp [] 1073 8 := imp_okE (e:=(1073,8)) (E:=[]) (Q:=refs1073) (Or.inl rfl) (by decide +kernel) refs1073ok
def refs1094 : List (Nat × Nat) := [(1223, 6), (1254, 6), (1607, 6), (1622, 6), (1638, 6), (3143, 6), (1095, 7), (1606, 7)]
theorem refs1094ok : ∀ e∈refs1094, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1094,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1223
  · exact res1254
  · exact res1607
  · exact res1622
  · exact res1638
  · exact res3143
  · exact res1095
  · exact res1606
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1094 : Imp [] 1094 8 := imp_okE (e:=(1094,8)) (E:=[]) (Q:=refs1094) (Or.inl rfl) (by decide +kernel) refs1094ok
def refs1106 : List (Nat × Nat) := [(1235, 6), (1266, 6), (1619, 6), (1622, 6), (3155, 6), (3158, 6), (1107, 7), (3154, 7)]
theorem refs1106ok : ∀ e∈refs1106, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1106,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1235
  · exact res1266
  · exact res1619
  · exact res1622
  · exact res3155
  · exact res3158
  · exact res1107
  · exact res3154
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1106 : Imp [] 1106 8 := imp_okE (e:=(1106,8)) (E:=[]) (Q:=refs1106) (Or.inl rfl) (by decide +kernel) refs1106ok
def refs1122 : List (Nat × Nat) := [(1251, 6), (1254, 6), (1266, 6), (1635, 6), (1638, 6), (3171, 6), (1123, 7), (1250, 7)]
theorem refs1122ok : ∀ e∈refs1122, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1122,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1251
  · exact res1254
  · exact res1266
  · exact res1635
  · exact res1638
  · exact res3171
  · exact res1123
  · exact res1250
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1122 : Imp [] 1122 8 := imp_okE (e:=(1122,8)) (E:=[]) (Q:=refs1122) (Or.inl rfl) (by decide +kernel) refs1122ok
def refs1161 : List (Nat × Nat) := [(1177, 6), (1419, 6), (1449, 6), (1163, 7), (1193, 7), (1417, 7)]
theorem refs1161ok : ∀ e∈refs1161, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1161,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1177
  · exact res1419
  · exact res1449
  · exact res1163
  · exact res1193
  · exact res1417
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1161 : Imp [] 1161 8 := imp_okE (e:=(1161,8)) (E:=[]) (Q:=refs1161) (Or.inl rfl) (by decide +kernel) refs1161ok
def refs1218 : List (Nat × Nat) := [(1223, 6), (1235, 6), (1251, 6), (1254, 6), (1266, 6), (1219, 7), (1250, 7)]
theorem refs1218ok : ∀ e∈refs1218, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1218,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1223
  · exact res1235
  · exact res1251
  · exact res1254
  · exact res1266
  · exact res1219
  · exact res1250
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1218 : Imp [] 1218 8 := imp_okE (e:=(1218,8)) (E:=[]) (Q:=refs1218) (Or.inl rfl) (by decide +kernel) refs1218ok
def refs1285 : List (Nat × Nat) := [(1415, 6), (1429, 6), (1287, 7), (1293, 7), (1301, 7), (1413, 7), (1797, 7), (3333, 7)]
theorem refs1285ok : ∀ e∈refs1285, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1285,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1415
  · exact res1429
  · exact res1287
  · exact res1293
  · exact res1301
  · exact res1413
  · exact res1797
  · exact res3333
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1285 : Imp [] 1285 8 := imp_okE (e:=(1285,8)) (E:=[]) (Q:=refs1285) (Or.inl rfl) (by decide +kernel) refs1285ok
def refs1286 : List (Nat × Nat) := [(1415, 6), (1799, 6), (3335, 6), (1287, 7), (1414, 7), (1798, 7), (3334, 7)]
theorem refs1286ok : ∀ e∈refs1286, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1286,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1415
  · exact res1799
  · exact res3335
  · exact res1287
  · exact res1414
  · exact res1798
  · exact res3334
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1286 : Imp [] 1286 8 := imp_okE (e:=(1286,8)) (E:=[]) (Q:=refs1286) (Or.inl rfl) (by decide +kernel) refs1286ok
def refs1545 : List (Nat × Nat) := [(1547, 6), (1805, 6), (1549, 7), (1801, 7)]
theorem refs1545ok : ∀ e∈refs1545, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1545,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1547
  · exact res1805
  · exact res1549
  · exact res1801
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1545 : Imp [] 1545 8 := imp_okE (e:=(1545,8)) (E:=[]) (Q:=refs1545) (Or.inl rfl) (by decide +kernel) refs1545ok
def refs1553 : List (Nat × Nat) := [(1619, 6), (1621, 6), (1555, 7), (1557, 7), (1585, 7), (1617, 7), (1681, 7), (1809, 7)]
theorem refs1553ok : ∀ e∈refs1553, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1553,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1619
  · exact res1621
  · exact res1555
  · exact res1557
  · exact res1585
  · exact res1617
  · exact res1681
  · exact res1809
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1553 : Imp [] 1553 8 := imp_okE (e:=(1553,8)) (E:=[]) (Q:=refs1553) (Or.inl rfl) (by decide +kernel) refs1553ok
def refs1569 : List (Nat × Nat) := [(1635, 6), (1649, 6), (1697, 6), (3619, 6), (3621, 6), (1571, 7), (1573, 7), (1585, 7)]
theorem refs1569ok : ∀ e∈refs1569, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1569,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1635
  · exact res1649
  · exact res1697
  · exact res3619
  · exact res3621
  · exact res1571
  · exact res1573
  · exact res1585
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1569 : Imp [] 1569 8 := imp_okE (e:=(1569,8)) (E:=[]) (Q:=refs1569) (Or.inl rfl) (by decide +kernel) refs1569ok
def refs1602 : List (Nat × Nat) := [(1607, 6), (1619, 6), (1622, 6), (1635, 6), (1638, 6), (1603, 7), (1606, 7)]
theorem refs1602ok : ∀ e∈refs1602, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1602,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1607
  · exact res1619
  · exact res1622
  · exact res1635
  · exact res1638
  · exact res1603
  · exact res1606
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1602 : Imp [] 1602 8 := imp_okE (e:=(1602,8)) (E:=[]) (Q:=refs1602) (Or.inl rfl) (by decide +kernel) refs1602ok
def refs1665 : List (Nat × Nat) := [(1683, 6), (1685, 6), (1697, 6), (1667, 7), (1669, 7), (1681, 7)]
theorem refs1665ok : ∀ e∈refs1665, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1665,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1683
  · exact res1685
  · exact res1697
  · exact res1667
  · exact res1669
  · exact res1681
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1665 : Imp [] 1665 8 := imp_okE (e:=(1665,8)) (E:=[]) (Q:=refs1665) (Or.inl rfl) (by decide +kernel) refs1665ok
def refs1793 : List (Nat × Nat) := [(1799, 6), (1805, 6), (1813, 6), (1825, 6), (1795, 7), (1797, 7), (1801, 7), (1809, 7)]
theorem refs1793ok : ∀ e∈refs1793, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1793,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1799
  · exact res1805
  · exact res1813
  · exact res1825
  · exact res1795
  · exact res1797
  · exact res1801
  · exact res1809
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1793 : Imp [] 1793 8 := imp_okE (e:=(1793,8)) (E:=[]) (Q:=refs1793) (Or.inl rfl) (by decide +kernel) refs1793ok
def refs2055 : List (Nat × Nat) := [(2247, 6), (2439, 6), (2631, 6), (2823, 6), (2119, 7), (2183, 7), (2311, 7), (3079, 7)]
theorem refs2055ok : ∀ e∈refs2055, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2055,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2247
  · exact res2439
  · exact res2631
  · exact res2823
  · exact res2119
  · exact res2183
  · exact res2311
  · exact res3079
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2055 : Imp [] 2055 8 := imp_okE (e:=(2055,8)) (E:=[]) (Q:=refs2055) (Or.inl rfl) (by decide +kernel) refs2055ok
def refs2059 : List (Nat × Nat) := [(2123, 6), (2443, 6), (2571, 6), (3339, 6), (2187, 7), (2315, 7), (3083, 7)]
theorem refs2059ok : ∀ e∈refs2059, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2059,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2123
  · exact res2443
  · exact res2571
  · exact res3339
  · exact res2187
  · exact res2315
  · exact res3083
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2059 : Imp [] 2059 8 := imp_okE (e:=(2059,8)) (E:=[]) (Q:=refs2059) (Or.inl rfl) (by decide +kernel) refs2059ok
def refs2069 : List (Nat × Nat) := [(2071, 6), (2645, 6), (2709, 6), (3157, 6), (3221, 6), (2197, 7), (2581, 7), (3093, 7)]
theorem refs2069ok : ∀ e∈refs2069, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2069,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2071
  · exact res2645
  · exact res2709
  · exact res3157
  · exact res3221
  · exact res2197
  · exact res2581
  · exact res3093
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2069 : Imp [] 2069 8 := imp_okE (e:=(2069,8)) (E:=[]) (Q:=refs2069) (Or.inl rfl) (by decide +kernel) refs2069ok
def refs2070 : List (Nat × Nat) := [(2071, 6), (2646, 6), (2710, 6), (3158, 6), (3222, 6), (2198, 7), (2582, 7), (3094, 7)]
theorem refs2070ok : ∀ e∈refs2070, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2070,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2071
  · exact res2646
  · exact res2710
  · exact res3158
  · exact res3222
  · exact res2198
  · exact res2582
  · exact res3094
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2070 : Imp [] 2070 8 := imp_okE (e:=(2070,8)) (E:=[]) (Q:=refs2070) (Or.inl rfl) (by decide +kernel) refs2070ok
def refs2085 : List (Nat × Nat) := [(2087, 6), (2277, 6), (2661, 6), (3237, 6), (3621, 6), (2213, 7), (2597, 7), (3109, 7)]
theorem refs2085ok : ∀ e∈refs2085, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2085,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2087
  · exact res2277
  · exact res2661
  · exact res3237
  · exact res3621
  · exact res2213
  · exact res2597
  · exact res3109
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2085 : Imp [] 2085 8 := imp_okE (e:=(2085,8)) (E:=[]) (Q:=refs2085) (Or.inl rfl) (by decide +kernel) refs2085ok
def refs2086 : List (Nat × Nat) := [(2087, 6), (2278, 6), (2662, 6), (3238, 6), (3622, 6), (2214, 7), (2598, 7), (3110, 7)]
theorem refs2086ok : ∀ e∈refs2086, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2086,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2087
  · exact res2278
  · exact res2662
  · exact res3238
  · exact res3622
  · exact res2214
  · exact res2598
  · exact res3110
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2086 : Imp [] 2086 8 := imp_okE (e:=(2086,8)) (E:=[]) (Q:=refs2086) (Or.inl rfl) (by decide +kernel) refs2086ok
def refs2117 : List (Nat × Nat) := [(2247, 6), (2277, 6), (2631, 6), (2645, 6), (2661, 6), (3143, 6), (2119, 7), (2629, 7)]
theorem refs2117ok : ∀ e∈refs2117, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2117,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2247
  · exact res2277
  · exact res2631
  · exact res2645
  · exact res2661
  · exact res3143
  · exact res2119
  · exact res2629
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2117 : Imp [] 2117 8 := imp_okE (e:=(2117,8)) (E:=[]) (Q:=refs2117) (Or.inl rfl) (by decide +kernel) refs2117ok
def refs2118 : List (Nat × Nat) := [(2247, 6), (2278, 6), (2631, 6), (2646, 6), (2662, 6), (3143, 6), (2119, 7), (2630, 7)]
theorem refs2118ok : ∀ e∈refs2118, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2118,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2247
  · exact res2278
  · exact res2631
  · exact res2646
  · exact res2662
  · exact res3143
  · exact res2119
  · exact res2630
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2118 : Imp [] 2118 8 := imp_okE (e:=(2118,8)) (E:=[]) (Q:=refs2118) (Or.inl rfl) (by decide +kernel) refs2118ok
def refs2129 : List (Nat × Nat) := [(2259, 6), (2289, 6), (2643, 6), (2645, 6), (3155, 6), (3157, 6), (2131, 7), (3153, 7)]
theorem refs2129ok : ∀ e∈refs2129, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2129,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2259
  · exact res2289
  · exact res2643
  · exact res2645
  · exact res3155
  · exact res3157
  · exact res2131
  · exact res3153
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2129 : Imp [] 2129 8 := imp_okE (e:=(2129,8)) (E:=[]) (Q:=refs2129) (Or.inl rfl) (by decide +kernel) refs2129ok
def refs2130 : List (Nat × Nat) := [(2259, 6), (2290, 6), (2643, 6), (2646, 6), (3155, 6), (3158, 6), (2131, 7), (3154, 7)]
theorem refs2130ok : ∀ e∈refs2130, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2130,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2259
  · exact res2290
  · exact res2643
  · exact res2646
  · exact res3155
  · exact res3158
  · exact res2131
  · exact res3154
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2130 : Imp [] 2130 8 := imp_okE (e:=(2130,8)) (E:=[]) (Q:=refs2130) (Or.inl rfl) (by decide +kernel) refs2130ok
def refs2145 : List (Nat × Nat) := [(2275, 6), (2277, 6), (2289, 6), (2659, 6), (2661, 6), (3171, 6), (2147, 7), (2273, 7)]
theorem refs2145ok : ∀ e∈refs2145, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2145,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2275
  · exact res2277
  · exact res2289
  · exact res2659
  · exact res2661
  · exact res3171
  · exact res2147
  · exact res2273
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2145 : Imp [] 2145 8 := imp_okE (e:=(2145,8)) (E:=[]) (Q:=refs2145) (Or.inl rfl) (by decide +kernel) refs2145ok
def refs2146 : List (Nat × Nat) := [(2275, 6), (2278, 6), (2290, 6), (2659, 6), (2662, 6), (3171, 6), (2147, 7), (2274, 7)]
theorem refs2146ok : ∀ e∈refs2146, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2146,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2275
  · exact res2278
  · exact res2290
  · exact res2659
  · exact res2662
  · exact res3171
  · exact res2147
  · exact res2274
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2146 : Imp [] 2146 8 := imp_okE (e:=(2146,8)) (E:=[]) (Q:=refs2146) (Or.inl rfl) (by decide +kernel) refs2146ok
def refs2241 : List (Nat × Nat) := [(2247, 6), (2259, 6), (2275, 6), (2277, 6), (2289, 6), (2243, 7), (2273, 7)]
theorem refs2241ok : ∀ e∈refs2241, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2241,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2247
  · exact res2259
  · exact res2275
  · exact res2277
  · exact res2289
  · exact res2243
  · exact res2273
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2241 : Imp [] 2241 8 := imp_okE (e:=(2241,8)) (E:=[]) (Q:=refs2241) (Or.inl rfl) (by decide +kernel) refs2241ok
def refs2242 : List (Nat × Nat) := [(2247, 6), (2259, 6), (2275, 6), (2278, 6), (2290, 6), (2243, 7), (2274, 7)]
theorem refs2242ok : ∀ e∈refs2242, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2242,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2247
  · exact res2259
  · exact res2275
  · exact res2278
  · exact res2290
  · exact res2243
  · exact res2274
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2242 : Imp [] 2242 8 := imp_okE (e:=(2242,8)) (E:=[]) (Q:=refs2242) (Or.inl rfl) (by decide +kernel) refs2242ok
def refs2309 : List (Nat × Nat) := [(2439, 6), (2823, 6), (3335, 6), (2311, 7), (2437, 7), (2821, 7), (3333, 7)]
theorem refs2309ok : ∀ e∈refs2309, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2309,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2439
  · exact res2823
  · exact res3335
  · exact res2311
  · exact res2437
  · exact res2821
  · exact res3333
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2309 : Imp [] 2309 8 := imp_okE (e:=(2309,8)) (E:=[]) (Q:=refs2309) (Or.inl rfl) (by decide +kernel) refs2309ok
def refs2310 : List (Nat × Nat) := [(2439, 6), (2823, 6), (3335, 6), (2311, 7), (2438, 7), (2822, 7), (3334, 7)]
theorem refs2310ok : ∀ e∈refs2310, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2310,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2439
  · exact res2823
  · exact res3335
  · exact res2311
  · exact res2438
  · exact res2822
  · exact res3334
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2310 : Imp [] 2310 8 := imp_okE (e:=(2310,8)) (E:=[]) (Q:=refs2310) (Or.inl rfl) (by decide +kernel) refs2310ok
def refs2625 : List (Nat × Nat) := [(2631, 6), (2643, 6), (2645, 6), (2659, 6), (2661, 6), (2627, 7), (2629, 7)]
theorem refs2625ok : ∀ e∈refs2625, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2625,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2631
  · exact res2643
  · exact res2645
  · exact res2659
  · exact res2661
  · exact res2627
  · exact res2629
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2625 : Imp [] 2625 8 := imp_okE (e:=(2625,8)) (E:=[]) (Q:=refs2625) (Or.inl rfl) (by decide +kernel) refs2625ok
def refs2626 : List (Nat × Nat) := [(2631, 6), (2643, 6), (2646, 6), (2659, 6), (2662, 6), (2627, 7), (2630, 7)]
theorem refs2626ok : ∀ e∈refs2626, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2626,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2631
  · exact res2643
  · exact res2646
  · exact res2659
  · exact res2662
  · exact res2627
  · exact res2630
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2626 : Imp [] 2626 8 := imp_okE (e:=(2626,8)) (E:=[]) (Q:=refs2626) (Or.inl rfl) (by decide +kernel) refs2626ok
def refs3089 : List (Nat × Nat) := [(3155, 6), (3157, 6), (3091, 7), (3093, 7), (3121, 7), (3153, 7), (3217, 7), (3345, 7)]
theorem refs3089ok : ∀ e∈refs3089, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3089,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3155
  · exact res3157
  · exact res3091
  · exact res3093
  · exact res3121
  · exact res3153
  · exact res3217
  · exact res3345
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3089 : Imp [] 3089 8 := imp_okE (e:=(3089,8)) (E:=[]) (Q:=refs3089) (Or.inl rfl) (by decide +kernel) refs3089ok
def refs3137 : List (Nat × Nat) := [(3143, 6), (3155, 6), (3157, 6), (3171, 6), (3185, 6), (3139, 7), (3153, 7)]
theorem refs3137ok : ∀ e∈refs3137, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3137,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3143
  · exact res3155
  · exact res3157
  · exact res3171
  · exact res3185
  · exact res3139
  · exact res3153
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3137 : Imp [] 3137 8 := imp_okE (e:=(3137,8)) (E:=[]) (Q:=refs3137) (Or.inl rfl) (by decide +kernel) refs3137ok
def refs3138 : List (Nat × Nat) := [(3143, 6), (3155, 6), (3158, 6), (3171, 6), (3186, 6), (3139, 7), (3154, 7)]
theorem refs3138ok : ∀ e∈refs3138, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3138,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3143
  · exact res3155
  · exact res3158
  · exact res3171
  · exact res3186
  · exact res3139
  · exact res3154
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3138 : Imp [] 3138 8 := imp_okE (e:=(3138,8)) (E:=[]) (Q:=refs3138) (Or.inl rfl) (by decide +kernel) refs3138ok
def refs3201 : List (Nat × Nat) := [(3219, 6), (3221, 6), (3235, 6), (3237, 6), (3203, 7), (3217, 7), (3233, 7)]
theorem refs3201ok : ∀ e∈refs3201, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3201,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3219
  · exact res3221
  · exact res3235
  · exact res3237
  · exact res3203
  · exact res3217
  · exact res3233
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3201 : Imp [] 3201 8 := imp_okE (e:=(3201,8)) (E:=[]) (Q:=refs3201) (Or.inl rfl) (by decide +kernel) refs3201ok
def refs1091 : List (Nat × Nat) := [(1223, 6), (1235, 6), (1095, 7), (1107, 7), (1123, 7), (1219, 7), (1603, 7), (3139, 7)]
theorem refs1091ok : ∀ e∈refs1091, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1091,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1223
  · exact res1235
  · exact res1095
  · exact res1107
  · exact res1123
  · exact res1219
  · exact res1603
  · exact res3139
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1091 : Imp [] 1091 9 := imp_okE (e:=(1091,9)) (E:=[]) (Q:=refs1091) (Or.inl rfl) (by decide +kernel) refs1091ok
def refs1105 : List (Nat × Nat) := [(1235, 6), (1237, 6), (1107, 7), (1109, 7), (1137, 7), (1233, 7), (1617, 7), (3153, 7)]
theorem refs1105ok : ∀ e∈refs1105, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1105,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1235
  · exact res1237
  · exact res1107
  · exact res1109
  · exact res1137
  · exact res1233
  · exact res1617
  · exact res3153
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1105 : Imp [] 1105 9 := imp_okE (e:=(1105,9)) (E:=[]) (Q:=refs1105) (Or.inl rfl) (by decide +kernel) refs1105ok
def refs1155 : List (Nat × Nat) := [(1159, 7), (1163, 7), (1187, 7), (1219, 7), (1667, 7), (3203, 7), (1171, 8), (1411, 8)]
theorem refs1155ok : ∀ e∈refs1155, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1155,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1159
  · exact res1163
  · exact res1187
  · exact res1219
  · exact res1667
  · exact res3203
  · exact res1171
  · exact res1411
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1155 : Imp [] 1155 9 := imp_okE (e:=(1155,9)) (E:=[]) (Q:=refs1155) (Or.inl rfl) (by decide +kernel) refs1155ok
def refs1157 : List (Nat × Nat) := [(1223, 6), (1237, 6), (1415, 6), (1159, 7), (1189, 7), (1413, 7), (1669, 7), (1173, 8)]
theorem refs1157ok : ∀ e∈refs1157, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1157,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1223
  · exact res1237
  · exact res1415
  · exact res1159
  · exact res1189
  · exact res1413
  · exact res1669
  · exact res1173
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1157 : Imp [] 1157 9 := imp_okE (e:=(1157,9)) (E:=[]) (Q:=refs1157) (Or.inl rfl) (by decide +kernel) refs1157ok
def refs1158 : List (Nat × Nat) := [(1223, 6), (1254, 6), (1415, 6), (1159, 7), (1174, 7), (1190, 7), (1414, 7), (1670, 7)]
theorem refs1158ok : ∀ e∈refs1158, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1158,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1223
  · exact res1254
  · exact res1415
  · exact res1159
  · exact res1174
  · exact res1190
  · exact res1414
  · exact res1670
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1158 : Imp [] 1158 9 := imp_okE (e:=(1158,9)) (E:=[]) (Q:=refs1158) (Or.inl rfl) (by decide +kernel) refs1158ok
def refs1169 : List (Nat × Nat) := [(1235, 6), (1201, 7), (1233, 7), (1425, 7), (1681, 7), (3217, 7), (1171, 8), (1173, 8)]
theorem refs1169ok : ∀ e∈refs1169, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1169,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1235
  · exact res1201
  · exact res1233
  · exact res1425
  · exact res1681
  · exact res3217
  · exact res1171
  · exact res1173
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1169 : Imp [] 1169 9 := imp_okE (e:=(1169,9)) (E:=[]) (Q:=refs1169) (Or.inl rfl) (by decide +kernel) refs1169ok
def refs1170 : List (Nat × Nat) := [(1235, 6), (1266, 6), (1427, 6), (1683, 6), (1174, 7), (1202, 7), (3218, 7), (1171, 8)]
theorem refs1170ok : ∀ e∈refs1170, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1170,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1235
  · exact res1266
  · exact res1427
  · exact res1683
  · exact res1174
  · exact res1202
  · exact res3218
  · exact res1171
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1170 : Imp [] 1170 9 := imp_okE (e:=(1170,9)) (E:=[]) (Q:=refs1170) (Or.inl rfl) (by decide +kernel) refs1170ok
def refs1185 : List (Nat × Nat) := [(1251, 6), (1265, 6), (1187, 7), (1189, 7), (1193, 7), (1201, 7), (1441, 7), (3233, 7)]
theorem refs1185ok : ∀ e∈refs1185, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1185,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1251
  · exact res1265
  · exact res1187
  · exact res1189
  · exact res1193
  · exact res1201
  · exact res1441
  · exact res3233
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1185 : Imp [] 1185 9 := imp_okE (e:=(1185,9)) (E:=[]) (Q:=refs1185) (Or.inl rfl) (by decide +kernel) refs1185ok
def refs1283 : List (Nat × Nat) := [(1415, 6), (1287, 7), (1291, 7), (1299, 7), (1315, 7), (1795, 7), (1411, 8), (3331, 8)]
theorem refs1283ok : ∀ e∈refs1283, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1283,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1415
  · exact res1287
  · exact res1291
  · exact res1299
  · exact res1315
  · exact res1795
  · exact res1411
  · exact res3331
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1283 : Imp [] 1283 9 := imp_okE (e:=(1283,9)) (E:=[]) (Q:=refs1283) (Or.inl rfl) (by decide +kernel) refs1283ok
def refs1289 : List (Nat × Nat) := [(1419, 6), (1449, 6), (1805, 6), (3339, 6), (1291, 7), (1293, 7), (1417, 7), (1801, 7)]
theorem refs1289ok : ∀ e∈refs1289, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1289,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1419
  · exact res1449
  · exact res1805
  · exact res3339
  · exact res1291
  · exact res1293
  · exact res1417
  · exact res1801
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1289 : Imp [] 1289 9 := imp_okE (e:=(1289,9)) (E:=[]) (Q:=refs1289) (Or.inl rfl) (by decide +kernel) refs1289ok
def refs1297 : List (Nat × Nat) := [(1427, 6), (1429, 6), (1813, 6), (1299, 7), (1301, 7), (1425, 7), (1809, 7), (3345, 7)]
theorem refs1297ok : ∀ e∈refs1297, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1297,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1427
  · exact res1429
  · exact res1813
  · exact res1299
  · exact res1301
  · exact res1425
  · exact res1809
  · exact res3345
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1297 : Imp [] 1297 9 := imp_okE (e:=(1297,9)) (E:=[]) (Q:=refs1297) (Or.inl rfl) (by decide +kernel) refs1297ok
def refs1539 : List (Nat × Nat) := [(1607, 6), (1619, 6), (1555, 7), (1571, 7), (1603, 7), (1667, 7), (1795, 7), (3587, 7)]
theorem refs1539ok : ∀ e∈refs1539, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1539,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1607
  · exact res1619
  · exact res1555
  · exact res1571
  · exact res1603
  · exact res1667
  · exact res1795
  · exact res3587
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1539 : Imp [] 1539 9 := imp_okE (e:=(1539,9)) (E:=[]) (Q:=refs1539) (Or.inl rfl) (by decide +kernel) refs1539ok
def refs1541 : List (Nat × Nat) := [(1607, 6), (1621, 6), (1549, 7), (1557, 7), (1573, 7), (1669, 7), (1797, 7), (3589, 7)]
theorem refs1541ok : ∀ e∈refs1541, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1541,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1607
  · exact res1621
  · exact res1549
  · exact res1557
  · exact res1573
  · exact res1669
  · exact res1797
  · exact res3589
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1541 : Imp [] 1541 9 := imp_okE (e:=(1541,9)) (E:=[]) (Q:=refs1541) (Or.inl rfl) (by decide +kernel) refs1541ok
def refs1542 : List (Nat × Nat) := [(1607, 6), (1622, 6), (1558, 7), (1574, 7), (1606, 7), (1670, 7), (1798, 7), (3590, 7)]
theorem refs1542ok : ∀ e∈refs1542, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1542,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1607
  · exact res1622
  · exact res1558
  · exact res1574
  · exact res1606
  · exact res1670
  · exact res1798
  · exact res3590
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1542 : Imp [] 1542 9 := imp_okE (e:=(1542,9)) (E:=[]) (Q:=refs1542) (Or.inl rfl) (by decide +kernel) refs1542ok
def refs2115 : List (Nat × Nat) := [(2247, 6), (2259, 6), (2119, 7), (2131, 7), (2147, 7), (2243, 7), (2627, 7), (3139, 7)]
theorem refs2115ok : ∀ e∈refs2115, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2115,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2247
  · exact res2259
  · exact res2119
  · exact res2131
  · exact res2147
  · exact res2243
  · exact res2627
  · exact res3139
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2115 : Imp [] 2115 9 := imp_okE (e:=(2115,9)) (E:=[]) (Q:=refs2115) (Or.inl rfl) (by decide +kernel) refs2115ok
def refs2179 : List (Nat × Nat) := [(2183, 7), (2187, 7), (2211, 7), (2243, 7), (2691, 7), (3203, 7), (2195, 8), (2435, 8)]
theorem refs2179ok : ∀ e∈refs2179, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2179,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2183
  · exact res2187
  · exact res2211
  · exact res2243
  · exact res2691
  · exact res3203
  · exact res2195
  · exact res2435
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2179 : Imp [] 2179 9 := imp_okE (e:=(2179,9)) (E:=[]) (Q:=refs2179) (Or.inl rfl) (by decide +kernel) refs2179ok
def refs2181 : List (Nat × Nat) := [(2247, 6), (2277, 6), (2439, 6), (2183, 7), (2197, 7), (2213, 7), (2437, 7), (2693, 7)]
theorem refs2181ok : ∀ e∈refs2181, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2181,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2247
  · exact res2277
  · exact res2439
  · exact res2183
  · exact res2197
  · exact res2213
  · exact res2437
  · exact res2693
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2181 : Imp [] 2181 9 := imp_okE (e:=(2181,9)) (E:=[]) (Q:=refs2181) (Or.inl rfl) (by decide +kernel) refs2181ok
def refs2182 : List (Nat × Nat) := [(2247, 6), (2278, 6), (2439, 6), (2183, 7), (2198, 7), (2214, 7), (2438, 7), (2694, 7)]
theorem refs2182ok : ∀ e∈refs2182, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2182,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2247
  · exact res2278
  · exact res2439
  · exact res2183
  · exact res2198
  · exact res2214
  · exact res2438
  · exact res2694
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2182 : Imp [] 2182 9 := imp_okE (e:=(2182,9)) (E:=[]) (Q:=refs2182) (Or.inl rfl) (by decide +kernel) refs2182ok
def refs2193 : List (Nat × Nat) := [(2259, 6), (2289, 6), (2451, 6), (2707, 6), (2197, 7), (2225, 7), (3217, 7), (2195, 8)]
theorem refs2193ok : ∀ e∈refs2193, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2193,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2259
  · exact res2289
  · exact res2451
  · exact res2707
  · exact res2197
  · exact res2225
  · exact res3217
  · exact res2195
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2193 : Imp [] 2193 9 := imp_okE (e:=(2193,9)) (E:=[]) (Q:=refs2193) (Or.inl rfl) (by decide +kernel) refs2193ok
def refs2194 : List (Nat × Nat) := [(2259, 6), (2290, 6), (2451, 6), (2707, 6), (2198, 7), (2226, 7), (3218, 7), (2195, 8)]
theorem refs2194ok : ∀ e∈refs2194, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2194,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2259
  · exact res2290
  · exact res2451
  · exact res2707
  · exact res2198
  · exact res2226
  · exact res3218
  · exact res2195
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2194 : Imp [] 2194 9 := imp_okE (e:=(2194,9)) (E:=[]) (Q:=refs2194) (Or.inl rfl) (by decide +kernel) refs2194ok
def refs2307 : List (Nat × Nat) := [(2439, 6), (2311, 7), (2315, 7), (2323, 7), (2339, 7), (2819, 7), (2435, 8), (3331, 8)]
theorem refs2307ok : ∀ e∈refs2307, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2307,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2439
  · exact res2311
  · exact res2315
  · exact res2323
  · exact res2339
  · exact res2819
  · exact res2435
  · exact res3331
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2307 : Imp [] 2307 9 := imp_okE (e:=(2307,9)) (E:=[]) (Q:=refs2307) (Or.inl rfl) (by decide +kernel) refs2307ok
def refs2563 : List (Nat × Nat) := [(2631, 6), (2643, 6), (2579, 7), (2595, 7), (2627, 7), (2691, 7), (2819, 7), (3587, 7)]
theorem refs2563ok : ∀ e∈refs2563, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2563,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2631
  · exact res2643
  · exact res2579
  · exact res2595
  · exact res2627
  · exact res2691
  · exact res2819
  · exact res3587
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2563 : Imp [] 2563 9 := imp_okE (e:=(2563,9)) (E:=[]) (Q:=refs2563) (Or.inl rfl) (by decide +kernel) refs2563ok
def refs2565 : List (Nat × Nat) := [(2631, 6), (2645, 6), (2581, 7), (2597, 7), (2629, 7), (2693, 7), (2821, 7), (3589, 7)]
theorem refs2565ok : ∀ e∈refs2565, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2565,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2631
  · exact res2645
  · exact res2581
  · exact res2597
  · exact res2629
  · exact res2693
  · exact res2821
  · exact res3589
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2565 : Imp [] 2565 9 := imp_okE (e:=(2565,9)) (E:=[]) (Q:=refs2565) (Or.inl rfl) (by decide +kernel) refs2565ok
def refs2566 : List (Nat × Nat) := [(2631, 6), (2646, 6), (2582, 7), (2598, 7), (2630, 7), (2694, 7), (2822, 7), (3590, 7)]
theorem refs2566ok : ∀ e∈refs2566, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2566,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2631
  · exact res2646
  · exact res2582
  · exact res2598
  · exact res2630
  · exact res2694
  · exact res2822
  · exact res3590
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2566 : Imp [] 2566 9 := imp_okE (e:=(2566,9)) (E:=[]) (Q:=refs2566) (Or.inl rfl) (by decide +kernel) refs2566ok
def refs3075 : List (Nat × Nat) := [(3079, 7), (3083, 7), (3091, 7), (3139, 7), (3203, 7), (3587, 7), (3107, 8), (3331, 8)]
theorem refs3075ok : ∀ e∈refs3075, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3075,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3079
  · exact res3083
  · exact res3091
  · exact res3139
  · exact res3203
  · exact res3587
  · exact res3107
  · exact res3331
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3075 : Imp [] 3075 9 := imp_okE (e:=(3075,9)) (E:=[]) (Q:=refs3075) (Or.inl rfl) (by decide +kernel) refs3075ok
def refs3077 : List (Nat × Nat) := [(3143, 6), (3157, 6), (3221, 6), (3079, 7), (3093, 7), (3109, 7), (3333, 7), (3589, 7)]
theorem refs3077ok : ∀ e∈refs3077, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3077,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3143
  · exact res3157
  · exact res3221
  · exact res3079
  · exact res3093
  · exact res3109
  · exact res3333
  · exact res3589
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3077 : Imp [] 3077 9 := imp_okE (e:=(3077,9)) (E:=[]) (Q:=refs3077) (Or.inl rfl) (by decide +kernel) refs3077ok
def refs3078 : List (Nat × Nat) := [(3143, 6), (3158, 6), (3222, 6), (3079, 7), (3094, 7), (3110, 7), (3334, 7), (3590, 7)]
theorem refs3078ok : ∀ e∈refs3078, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3078,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3143
  · exact res3158
  · exact res3222
  · exact res3079
  · exact res3094
  · exact res3110
  · exact res3334
  · exact res3590
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3078 : Imp [] 3078 9 := imp_okE (e:=(3078,9)) (E:=[]) (Q:=refs3078) (Or.inl rfl) (by decide +kernel) refs3078ok
def refs3105 : List (Nat × Nat) := [(3171, 6), (3185, 6), (3235, 6), (3237, 6), (3109, 7), (3121, 7), (3233, 7), (3107, 8)]
theorem refs3105ok : ∀ e∈refs3105, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3105,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3171
  · exact res3185
  · exact res3235
  · exact res3237
  · exact res3109
  · exact res3121
  · exact res3233
  · exact res3107
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3105 : Imp [] 3105 9 := imp_okE (e:=(3105,9)) (E:=[]) (Q:=refs3105) (Or.inl rfl) (by decide +kernel) refs3105ok
def refs3106 : List (Nat × Nat) := [(3171, 6), (3186, 6), (3235, 6), (3238, 6), (3110, 7), (3122, 7), (3234, 7), (3107, 8)]
theorem refs3106ok : ∀ e∈refs3106, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3106,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3171
  · exact res3186
  · exact res3235
  · exact res3238
  · exact res3110
  · exact res3122
  · exact res3234
  · exact res3107
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3106 : Imp [] 3106 9 := imp_okE (e:=(3106,9)) (E:=[]) (Q:=refs3106) (Or.inl rfl) (by decide +kernel) refs3106ok
def refs1029 : List (Nat × Nat) := [(1095, 7), (1109, 7), (1159, 7), (1189, 7), (1031, 8), (1037, 8), (1061, 8), (1173, 8), (1285, 8), (1157, 9), (1541, 9), (3077, 9)]
theorem refs1029ok : ∀ e∈refs1029, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1029,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1095
  · exact res1109
  · exact res1159
  · exact res1189
  · exact res1031
  · exact res1037
  · exact res1061
  · exact res1173
  · exact res1285
  · exact res1157
  · exact res1541
  · exact res3077
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1029 : Imp [] 1029 10 := imp_okE (e:=(1029,10)) (E:=[]) (Q:=refs1029) (Or.inl rfl) (by decide +kernel) refs1029ok
def refs1030 : List (Nat × Nat) := [(1095, 7), (1159, 7), (1174, 7), (1190, 7), (1031, 8), (1046, 8), (1062, 8), (1094, 8), (1286, 8), (1158, 9), (1542, 9), (3078, 9)]
theorem refs1030ok : ∀ e∈refs1030, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1030,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1095
  · exact res1159
  · exact res1174
  · exact res1190
  · exact res1031
  · exact res1046
  · exact res1062
  · exact res1094
  · exact res1286
  · exact res1158
  · exact res1542
  · exact res3078
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1030 : Imp [] 1030 10 := imp_okE (e:=(1030,10)) (E:=[]) (Q:=refs1030) (Or.inl rfl) (by decide +kernel) refs1030ok
def refs1033 : List (Nat × Nat) := [(1163, 7), (1193, 7), (1291, 7), (1293, 7), (1417, 7), (1549, 7), (1801, 7), (1035, 8), (1037, 8), (1161, 8), (1545, 8), (1289, 9)]
theorem refs1033ok : ∀ e∈refs1033, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1033,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1163
  · exact res1193
  · exact res1291
  · exact res1293
  · exact res1417
  · exact res1549
  · exact res1801
  · exact res1035
  · exact res1037
  · exact res1161
  · exact res1545
  · exact res1289
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1033 : Imp [] 1033 10 := imp_okE (e:=(1033,10)) (E:=[]) (Q:=refs1033) (Or.inl rfl) (by decide +kernel) refs1033ok
def refs1041 : List (Nat × Nat) := [(1107, 7), (1109, 7), (1137, 7), (1201, 7), (1073, 8), (1171, 8), (1173, 8), (1553, 8), (3089, 8), (1105, 9), (1169, 9), (1297, 9)]
theorem refs1041ok : ∀ e∈refs1041, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1041,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1107
  · exact res1109
  · exact res1137
  · exact res1201
  · exact res1073
  · exact res1171
  · exact res1173
  · exact res1553
  · exact res3089
  · exact res1105
  · exact res1169
  · exact res1297
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1041 : Imp [] 1041 10 := imp_okE (e:=(1041,10)) (E:=[]) (Q:=refs1041) (Or.inl rfl) (by decide +kernel) refs1041ok
def refs1057 : List (Nat × Nat) := [(1123, 7), (1137, 7), (1187, 7), (1189, 7), (1193, 7), (1201, 7), (1061, 8), (1073, 8), (1569, 8), (3107, 8), (1185, 9), (3105, 9)]
theorem refs1057ok : ∀ e∈refs1057, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1057,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1123
  · exact res1137
  · exact res1187
  · exact res1189
  · exact res1193
  · exact res1201
  · exact res1061
  · exact res1073
  · exact res1569
  · exact res3107
  · exact res1185
  · exact res3105
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1057 : Imp [] 1057 10 := imp_okE (e:=(1057,10)) (E:=[]) (Q:=refs1057) (Or.inl rfl) (by decide +kernel) refs1057ok
def refs1089 : List (Nat × Nat) := [(1095, 7), (1107, 7), (1109, 7), (1123, 7), (1137, 7), (1219, 7), (1233, 7), (1603, 7), (1617, 7), (3137, 8), (1091, 9), (1105, 9)]
theorem refs1089ok : ∀ e∈refs1089, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1089,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1095
  · exact res1107
  · exact res1109
  · exact res1123
  · exact res1137
  · exact res1219
  · exact res1233
  · exact res1603
  · exact res1617
  · exact res3137
  · exact res1091
  · exact res1105
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1089 : Imp [] 1089 10 := imp_okE (e:=(1089,10)) (E:=[]) (Q:=refs1089) (Or.inl rfl) (by decide +kernel) refs1089ok
def refs1090 : List (Nat × Nat) := [(1095, 7), (1107, 7), (1123, 7), (1219, 7), (1250, 7), (1094, 8), (1106, 8), (1122, 8), (1218, 8), (1602, 8), (3138, 8), (1091, 9)]
theorem refs1090ok : ∀ e∈refs1090, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1090,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1095
  · exact res1107
  · exact res1123
  · exact res1219
  · exact res1250
  · exact res1094
  · exact res1106
  · exact res1122
  · exact res1218
  · exact res1602
  · exact res3138
  · exact res1091
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1090 : Imp [] 1090 10 := imp_okE (e:=(1090,10)) (E:=[]) (Q:=refs1090) (Or.inl rfl) (by decide +kernel) refs1090ok
def refs1153 : List (Nat × Nat) := [(1159, 7), (1163, 7), (1161, 8), (1171, 8), (1173, 8), (1411, 8), (1665, 8), (3201, 8), (1155, 9), (1157, 9), (1169, 9), (1185, 9)]
theorem refs1153ok : ∀ e∈refs1153, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1153,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1159
  · exact res1163
  · exact res1161
  · exact res1171
  · exact res1173
  · exact res1411
  · exact res1665
  · exact res3201
  · exact res1155
  · exact res1157
  · exact res1169
  · exact res1185
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1153 : Imp [] 1153 10 := imp_okE (e:=(1153,10)) (E:=[]) (Q:=refs1153) (Or.inl rfl) (by decide +kernel) refs1153ok
def refs1281 : List (Nat × Nat) := [(1287, 7), (1291, 7), (1293, 7), (1299, 7), (1301, 7), (1285, 8), (1411, 8), (1793, 8), (3331, 8), (1283, 9), (1289, 9), (1297, 9)]
theorem refs1281ok : ∀ e∈refs1281, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1281,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1287
  · exact res1291
  · exact res1293
  · exact res1299
  · exact res1301
  · exact res1285
  · exact res1411
  · exact res1793
  · exact res3331
  · exact res1283
  · exact res1289
  · exact res1297
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1281 : Imp [] 1281 10 := imp_okE (e:=(1281,10)) (E:=[]) (Q:=refs1281) (Or.inl rfl) (by decide +kernel) refs1281ok
def refs1282 : List (Nat × Nat) := [(1287, 7), (1291, 7), (1299, 7), (1315, 7), (1414, 7), (1442, 7), (1795, 7), (1798, 7), (1286, 8), (1411, 8), (3331, 8), (1283, 9)]
theorem refs1282ok : ∀ e∈refs1282, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1282,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1287
  · exact res1291
  · exact res1299
  · exact res1315
  · exact res1414
  · exact res1442
  · exact res1795
  · exact res1798
  · exact res1286
  · exact res1411
  · exact res3331
  · exact res1283
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1282 : Imp [] 1282 10 := imp_okE (e:=(1282,10)) (E:=[]) (Q:=refs1282) (Or.inl rfl) (by decide +kernel) refs1282ok
def refs1537 : List (Nat × Nat) := [(1549, 7), (1555, 7), (1557, 7), (1571, 7), (1573, 7), (1545, 8), (1553, 8), (1569, 8), (1665, 8), (1793, 8), (1539, 9), (1541, 9)]
theorem refs1537ok : ∀ e∈refs1537, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1537,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1549
  · exact res1555
  · exact res1557
  · exact res1571
  · exact res1573
  · exact res1545
  · exact res1553
  · exact res1569
  · exact res1665
  · exact res1793
  · exact res1539
  · exact res1541
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1537 : Imp [] 1537 10 := imp_okE (e:=(1537,10)) (E:=[]) (Q:=refs1537) (Or.inl rfl) (by decide +kernel) refs1537ok
def refs1538 : List (Nat × Nat) := [(1555, 7), (1558, 7), (1571, 7), (1574, 7), (1603, 7), (1606, 7), (1667, 7), (1670, 7), (1795, 7), (1602, 8), (1539, 9), (1542, 9)]
theorem refs1538ok : ∀ e∈refs1538, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1538,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1555
  · exact res1558
  · exact res1571
  · exact res1574
  · exact res1603
  · exact res1606
  · exact res1667
  · exact res1670
  · exact res1795
  · exact res1602
  · exact res1539
  · exact res1542
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1538 : Imp [] 1538 10 := imp_okE (e:=(1538,10)) (E:=[]) (Q:=refs1538) (Or.inl rfl) (by decide +kernel) refs1538ok
def refs2053 : List (Nat × Nat) := [(2119, 7), (2183, 7), (2197, 7), (2213, 7), (2055, 8), (2069, 8), (2085, 8), (2117, 8), (2309, 8), (2181, 9), (2565, 9), (3077, 9)]
theorem refs2053ok : ∀ e∈refs2053, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2053,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2119
  · exact res2183
  · exact res2197
  · exact res2213
  · exact res2055
  · exact res2069
  · exact res2085
  · exact res2117
  · exact res2309
  · exact res2181
  · exact res2565
  · exact res3077
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2053 : Imp [] 2053 10 := imp_okE (e:=(2053,10)) (E:=[]) (Q:=refs2053) (Or.inl rfl) (by decide +kernel) refs2053ok
def refs2054 : List (Nat × Nat) := [(2119, 7), (2183, 7), (2198, 7), (2214, 7), (2055, 8), (2070, 8), (2086, 8), (2118, 8), (2310, 8), (2182, 9), (2566, 9), (3078, 9)]
theorem refs2054ok : ∀ e∈refs2054, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2054,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2119
  · exact res2183
  · exact res2198
  · exact res2214
  · exact res2055
  · exact res2070
  · exact res2086
  · exact res2118
  · exact res2310
  · exact res2182
  · exact res2566
  · exact res3078
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2054 : Imp [] 2054 10 := imp_okE (e:=(2054,10)) (E:=[]) (Q:=refs2054) (Or.inl rfl) (by decide +kernel) refs2054ok
def refs2113 : List (Nat × Nat) := [(2119, 7), (2131, 7), (2147, 7), (2243, 7), (2273, 7), (2117, 8), (2129, 8), (2145, 8), (2241, 8), (2625, 8), (3137, 8), (2115, 9)]
theorem refs2113ok : ∀ e∈refs2113, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2113,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2119
  · exact res2131
  · exact res2147
  · exact res2243
  · exact res2273
  · exact res2117
  · exact res2129
  · exact res2145
  · exact res2241
  · exact res2625
  · exact res3137
  · exact res2115
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2113 : Imp [] 2113 10 := imp_okE (e:=(2113,10)) (E:=[]) (Q:=refs2113) (Or.inl rfl) (by decide +kernel) refs2113ok
def refs2114 : List (Nat × Nat) := [(2119, 7), (2131, 7), (2147, 7), (2243, 7), (2274, 7), (2118, 8), (2130, 8), (2146, 8), (2242, 8), (2626, 8), (3138, 8), (2115, 9)]
theorem refs2114ok : ∀ e∈refs2114, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2114,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2119
  · exact res2131
  · exact res2147
  · exact res2243
  · exact res2274
  · exact res2118
  · exact res2130
  · exact res2146
  · exact res2242
  · exact res2626
  · exact res3138
  · exact res2115
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2114 : Imp [] 2114 10 := imp_okE (e:=(2114,10)) (E:=[]) (Q:=refs2114) (Or.inl rfl) (by decide +kernel) refs2114ok
def refs2305 : List (Nat × Nat) := [(2311, 7), (2315, 7), (2323, 7), (2339, 7), (2437, 7), (2465, 7), (2819, 7), (2821, 7), (2309, 8), (2435, 8), (3331, 8), (2307, 9)]
theorem refs2305ok : ∀ e∈refs2305, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2305,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2311
  · exact res2315
  · exact res2323
  · exact res2339
  · exact res2437
  · exact res2465
  · exact res2819
  · exact res2821
  · exact res2309
  · exact res2435
  · exact res3331
  · exact res2307
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2305 : Imp [] 2305 10 := imp_okE (e:=(2305,10)) (E:=[]) (Q:=refs2305) (Or.inl rfl) (by decide +kernel) refs2305ok
def refs2306 : List (Nat × Nat) := [(2311, 7), (2315, 7), (2323, 7), (2339, 7), (2438, 7), (2466, 7), (2819, 7), (2822, 7), (2310, 8), (2435, 8), (3331, 8), (2307, 9)]
theorem refs2306ok : ∀ e∈refs2306, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2306,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2311
  · exact res2315
  · exact res2323
  · exact res2339
  · exact res2438
  · exact res2466
  · exact res2819
  · exact res2822
  · exact res2310
  · exact res2435
  · exact res3331
  · exact res2307
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2306 : Imp [] 2306 10 := imp_okE (e:=(2306,10)) (E:=[]) (Q:=refs2306) (Or.inl rfl) (by decide +kernel) refs2306ok
def refs2561 : List (Nat × Nat) := [(2579, 7), (2581, 7), (2595, 7), (2597, 7), (2627, 7), (2629, 7), (2691, 7), (2693, 7), (2819, 7), (2625, 8), (2563, 9), (2565, 9)]
theorem refs2561ok : ∀ e∈refs2561, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2561,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2579
  · exact res2581
  · exact res2595
  · exact res2597
  · exact res2627
  · exact res2629
  · exact res2691
  · exact res2693
  · exact res2819
  · exact res2625
  · exact res2563
  · exact res2565
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2561 : Imp [] 2561 10 := imp_okE (e:=(2561,10)) (E:=[]) (Q:=refs2561) (Or.inl rfl) (by decide +kernel) refs2561ok
def refs2562 : List (Nat × Nat) := [(2579, 7), (2582, 7), (2595, 7), (2598, 7), (2627, 7), (2630, 7), (2691, 7), (2694, 7), (2819, 7), (2626, 8), (2563, 9), (2566, 9)]
theorem refs2562ok : ∀ e∈refs2562, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2562,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2579
  · exact res2582
  · exact res2595
  · exact res2598
  · exact res2627
  · exact res2630
  · exact res2691
  · exact res2694
  · exact res2819
  · exact res2626
  · exact res2563
  · exact res2566
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2562 : Imp [] 2562 10 := imp_okE (e:=(2562,10)) (E:=[]) (Q:=refs2562) (Or.inl rfl) (by decide +kernel) refs2562ok
def refs3073 : List (Nat × Nat) := [(3079, 7), (3083, 7), (3091, 7), (3093, 7), (3089, 8), (3107, 8), (3137, 8), (3201, 8), (3331, 8), (3075, 9), (3077, 9), (3105, 9)]
theorem refs3073ok : ∀ e∈refs3073, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3073,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3079
  · exact res3083
  · exact res3091
  · exact res3093
  · exact res3089
  · exact res3107
  · exact res3137
  · exact res3201
  · exact res3331
  · exact res3075
  · exact res3077
  · exact res3105
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3073 : Imp [] 3073 10 := imp_okE (e:=(3073,10)) (E:=[]) (Q:=refs3073) (Or.inl rfl) (by decide +kernel) refs3073ok
def refs1027 : List (Nat × Nat) := [(1095, 7), (1031, 8), (1035, 8), (1171, 8), (1411, 8), (3107, 8), (3331, 8), (1091, 9), (1155, 9), (1283, 9), (1539, 9), (3075, 9)]
theorem refs1027ok : ∀ e∈refs1027, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1027,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1095
  · exact res1031
  · exact res1035
  · exact res1171
  · exact res1411
  · exact res3107
  · exact res3331
  · exact res1091
  · exact res1155
  · exact res1283
  · exact res1539
  · exact res3075
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1027 : Imp [] 1027 11 := imp_okE (e:=(1027,11)) (E:=[]) (Q:=refs1027) (Or.inl rfl) (by decide +kernel) refs1027ok
def refs2051 : List (Nat × Nat) := [(2059, 8), (2195, 8), (2435, 8), (3107, 8), (3331, 8), (2115, 9), (2179, 9), (2307, 9), (2563, 9), (3075, 9)]
theorem refs2051ok : ∀ e∈refs2051, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2051,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2059
  · exact res2195
  · exact res2435
  · exact res3107
  · exact res3331
  · exact res2115
  · exact res2179
  · exact res2307
  · exact res2563
  · exact res3075
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2051_p0 : okS refs2051 2051 10 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2051_p1 : okS refs2051 2051 10 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x840060000 60) 0x260009000008000) 60) 0x480812020010100),1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2051_p2 : okS refs2051 2051 10 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffff7bff9ffff) 60) 0xd9fff6fffff7fff) 60) 0xb7f7edfdffefeff),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2051 : Imp [] 2051 11 := by
  apply imp_run [(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x840060000 60) 0x260009000008000) 60) 0x480812020010100),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffff7bff9ffff) 60) 0xd9fff6fffff7fff) 60) 0xb7f7edfdffefeff),0)] refs2051ok (by decide +kernel)
  change ([(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x840060000 60) 0x260009000008000) 60) 0x480812020010100),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffff7bff9ffff) 60) 0xd9fff6fffff7fff) 60) 0xb7f7edfdffefeff),0)] : List (Nat × Nat × Nat)).all (okS refs2051 2051 10) = true
  simp only [List.all_cons,List.all_nil,res2051_p0,res2051_p1,res2051_p2] <;> rfl
def refs1025 : List (Nat × Nat) := [(1029, 10), (1033, 10), (1041, 10), (1057, 10), (1089, 10), (1153, 10), (1281, 10), (1537, 10), (3073, 10), (1027, 11)]
theorem refs1025ok : ∀ e∈refs1025, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1025,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1029
  · exact res1033
  · exact res1041
  · exact res1057
  · exact res1089
  · exact res1153
  · exact res1281
  · exact res1537
  · exact res3073
  · exact res1027
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1025 : Imp [] 1025 12 := imp_okE (e:=(1025,12)) (E:=[]) (Q:=refs1025) (Or.inl rfl) (by decide +kernel) refs1025ok
def refs1026 : List (Nat × Nat) := [(1170, 9), (3106, 9), (1030, 10), (1090, 10), (1282, 10), (1538, 10), (1027, 11)]
theorem refs1026ok : ∀ e∈refs1026, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1026,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1170
  · exact res3106
  · exact res1030
  · exact res1090
  · exact res1282
  · exact res1538
  · exact res1027
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1026 : Imp [] 1026 12 := imp_okE (e:=(1026,12)) (E:=[]) (Q:=refs1026) (Or.inl rfl) (by decide +kernel) refs1026ok
def refs2049 : List (Nat × Nat) := [(2193, 9), (3105, 9), (2053, 10), (2113, 10), (2305, 10), (2561, 10), (2051, 11)]
theorem refs2049ok : ∀ e∈refs2049, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2049,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2193
  · exact res3105
  · exact res2053
  · exact res2113
  · exact res2305
  · exact res2561
  · exact res2051
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2049 : Imp [] 2049 12 := imp_okE (e:=(2049,12)) (E:=[]) (Q:=refs2049) (Or.inl rfl) (by decide +kernel) refs2049ok
def refs2050 : List (Nat × Nat) := [(2194, 9), (3106, 9), (2054, 10), (2114, 10), (2306, 10), (2562, 10), (2051, 11)]
theorem refs2050ok : ∀ e∈refs2050, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2050,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2194
  · exact res3106
  · exact res2054
  · exact res2114
  · exact res2306
  · exact res2562
  · exact res2051
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2050 : Imp [] 2050 12 := imp_okE (e:=(2050,12)) (E:=[]) (Q:=refs2050) (Or.inl rfl) (by decide +kernel) refs2050ok
def refs1 : List (Nat × Nat) := [(1025, 12), (2049, 12)]
theorem refs1ok : ∀ e∈refs1, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1025
  · exact res2049
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1 : Imp [] 1 13 := imp_okE (e:=(1,13)) (E:=[]) (Q:=refs1) (Or.inl rfl) (by decide +kernel) refs1ok
def refs1024 : List (Nat × Nat) := [(1025, 12), (1026, 12)]
theorem refs1024ok : ∀ e∈refs1024, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1024,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1025
  · exact res1026
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1024 : Imp [] 1024 13 := imp_okE (e:=(1024,13)) (E:=[]) (Q:=refs1024) (Or.inl rfl) (by decide +kernel) refs1024ok
def refs0 : List (Nat × Nat) := [(2050, 12), (1, 13), (1024, 13)]
theorem refs0ok : ∀ e∈refs0, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2050
  · exact res1
  · exact res1024
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p0 : okS refs0 0 13 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p1 : okS refs0 0 13 (1,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0 : Imp [] 0 14 := by
  apply imp_run [(0,FF,1),(1,FF,1)] refs0ok (by decide +kernel)
  change ([(0,FF,1),(1,FF,1)] : List (Nat × Nat × Nat)).all (okS refs0 0 13) = true
  simp only [List.all_cons,List.all_nil,res0_p0,res0_p1] <;> rfl
end PEqualNP.Outside.L_meta_135988_aux
open PEqualNP.Outside.L_meta_135988_aux in
theorem PEqualNP.Outside.L_meta_135988 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8420641028 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  intro D fan _ hnot right
  by_contra hlt
  exact res0 D.size (by omega) (onRows D fan hnot right)
