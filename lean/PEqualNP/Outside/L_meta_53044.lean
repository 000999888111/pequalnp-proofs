import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53044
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
lemma gkey_inj {ra rb ra' rb' : ℕ} {d d' : Bool} (ha : ra ≤ 8) (hb : rb ≤ 8) (ha' : ra' ≤ 8) (hb' : rb' ≤ 8)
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
def NN : Nat := 843
def AA : Nat := 0x3ffffdffffffbffffff7dffffffbeffffffdf7fffffeffffffddffffffbeffffffdf7dffffeffeffeffeffeffeffeffedb7ffb6fff7ffbffdbffdffefff7ffb6fff7ffbffdb6fff6fff0000000000000000000000000000000000000000000000000000000000000000
def HX : Nat := 0x10010010010010010010012480049000800400240020010008004900080040024900090000000000000000000000000000000000000000000000000000000000000000000
def HY : Nat := 0x4000020000004000000820000004100000020800000100000022000000410000002082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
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
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t lb z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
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
def segsX : List (ℕ × ℕ) := [(255, 268), (268, 271), (271, 284), (284, 287), (287, 290), (290, 293), (293, 306), (306, 319), (319, 332), (332, 335), (335, 338), (338, 351), (351, 364), (364, 377), (377, 390), (390, 393), (393, 406), (406, 419), (419, 432), (432, 435), (435, 438), (438, 451), (451, 454), (454, 457), (457, 460), (460, 472), (472, 484), (484, 496), (496, 508), (508, 520), (520, 532), (532, 544)]
def segsY : List (ℕ × ℕ) := [(544, 565), (565, 571), (571, 577), (577, 604), (604, 610), (610, 637), (637, 641), (641, 668), (668, 695), (695, 701), (701, 728), (728, 734), (734, 761), (761, 767), (767, 794), (794, 821), (821, 842)]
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
lemma gate_sound_core {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : modeF n e (mid f m g e (Nat.pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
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
  have : Std.Symm (fun a c : L_meta_53044.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
    {go : (L_meta_53044.X → L_meta_53044.X → Bool) → List L_meta_53044.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma nodeO_bi {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_53044.X → L_meta_53044.X → Bool) → List L_meta_53044.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hlb : ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → lb ≤ gkey a.r c.r d')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeO lb f d l m g e n z v go = false) :
    ∃ a c, a ∈ v ∧ c ∈ v ∧ a.s = x ∧ c.s = y ∧ ∃ z' r, f (gkey a.r c.r d' + 1) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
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
        have : a.s = c.s := congrArg L_meta_53044.X.s e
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
lemma front_ord {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {m T lb k t : ℕ} {S : Finset ℕ} (hl : LiveL R lb m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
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
      refine hl.toZ0.sol.mono le_rfl fun x hx => ?_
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
      refine hl.toZ0.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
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
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert a (insert b V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
          · have e1a : a = y := hRinj a y hW.1 e1'
            have e2b : b = x := hRinj b x hW.2 e2'
            subst e1a e2b
            rw [op_comm d0 b a] at hl1
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz => ?_)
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
lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb' m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_53044.X → L_meta_53044.X → Bool) → List L_meta_53044.X → Bool,
      nodeO lb (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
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
      refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx => ?_)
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
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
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
theorem look1_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k t lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t lb z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t lb z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t lb z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hRle hRinj ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_53044.X.s e))
end sound
def rawP : List ℕ := [0x7fffffe0000000007fffffe03e0000000a00a00a0120120140160000281009005002c002401200a00581009005002c0b012101300000000000000000000000000000000000000000000000000000000000000000088940211128041225040211128201084941008422a114c674002108982052956c07c0444a000000000000000000ffe00000060000003ffc00000000007ff860000003ffc360006fffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xffffffc07fffffef800000000600600600600a00e00c00001800050038018000c00a00700300005003801841007300a0000000000000000000000000000000000000000000000000000000000000000011128042225008244a08042225040210928201084540210898414a5570006319b9f0008894000000000000000ffe00000000000007ff80000000000fff000000007ff800186fff6000cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0x3ffffff00000000ffffffdf00000000000000001401401402402c028028000050801600a0050004802c01400a0801600a0050d0024202c000000000000000000000000000000000000000000000000000000000000000002224408444881048911008444888042124440a3299a0421124018c665be084220c00411122000000000000ffe0000000000030fff00000000001ffe00000030fff0000001b00006ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0x1ffffff80000000007fffffe03ffffff7fffffee00000000000000000000000138138158178170170170058961b13809c04e044f027013809c1b1580ac05609a1780170000000000000000000000000000000000000000000000000000000000000000004040810808122371020010088110288638800c2311c1846239c20080600100403010020204000000000ffe0000000001b000360000000001bffc000000000360000000001b6fff0000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffffffc07fffffef800000000000000000000000000000000000000600a00e00c00c00c00c020838000600300180c2801400a0050120e00700380000c000c0000000000000000000000000000000000000000000000000000000000000000008407021080e041801c20a18f0e0030c43f1f10401e020803c004100780420803c020842038000000ffe000000000000c37ff800000000001800000000000036fff7ffbffc000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffc00000000ffffffdf00000000000000000000000000000000000000000000002402c0280280280280280681200024012009008b005802c0160002801400a00002800280000000000000000000000000000000000000000000000000000000000000000010078141f0f008201e000c10ff03e4007c0002003e004007c008800f80084007c00410803c0000ffe000000000000000d8000000000000001bffdffefff7ff800000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffdffffffbe0000000000000000000000000000000000000000000000000000003803003003003003003004d1c0123801c00e000c00600300180003001800c00003000300000000000000000000000000000000000000000000000000000000000000000020780181ff00303fe007d01f0000080f80008407c00080f8000101f0001080f800082103c00ffe000000000000000000db7ffb6fff7ffbffc0000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0x1ffffe00000000000000000000000000000000000000000000000000000000000000000000040040040040040040040000200004002001000100080040020000400200100000400040000000000000000000000000000000000000000000000000000000000000000003f8001fe00003fc000041fe000020ff0000107f80000ff000011fe000020ff00001041fc000ffeffeffeffeffeffeffe000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 256 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := 0x3ffffdffffffbffffff7dffffffbeffffffdf7fffffeffffffddffffffbeffffffdf7dffffeffeffeffeffeffeffeffedb7ffb6fff7ffbffdbffdffefff7ffb6fff7ffbffdb6fff6ffffffffffffffffffffffffffffffffffefffffffefffffefefffefffefefeeca0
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
lemma rIdx_le (m s : ℕ) : rIdx m s ≤ 8 := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = 8 := rfl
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
      (nodeO 0 (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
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
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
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
  refine one_sound X hR hRle hRinj (K := K) (lb := 0) (f := look1 l m g K K) (look1_sound X hR hRle hRinj (K := K) K) hs hcod (un p0 hp0).1 hk (LiveL.ofZ0 hl) hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_53044.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_53044.X.s e)) hpb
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
  refine topC_sound X (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [rIdx_WZ, ← hE0] at hs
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
def f (x : Fin 8 → Bool) : Bool := (x 0&&x 2)||(x 0&&x 4)||(x 0&&x 5)||(x 0&&x 6)||(x 0&&x 7)||(x 1&&x 3)||(x 1&&x 4)||(x 1&&x 5)||(x 1&&x 6)||(x 1&&x 7)||(x 2&&x 4)||(x 2&&x 5)||(x 2&&x 6)||(x 2&&x 7)||(x 3&&x 5)||(x 3&&x 7)||(x 4&&x 6)||(x 4&&x 7)||(x 5&&x 7)||(x 6&&x 7)
def EF : ℕ := (rawP.getD 0 0&&&rawP.getD 2 0)|||(rawP.getD 0 0&&&rawP.getD 4 0)|||(rawP.getD 0 0&&&rawP.getD 5 0)|||(rawP.getD 0 0&&&rawP.getD 6 0)|||(rawP.getD 0 0&&&rawP.getD 7 0)|||(rawP.getD 1 0&&&rawP.getD 3 0)|||(rawP.getD 1 0&&&rawP.getD 4 0)|||(rawP.getD 1 0&&&rawP.getD 5 0)|||(rawP.getD 1 0&&&rawP.getD 6 0)|||(rawP.getD 1 0&&&rawP.getD 7 0)|||(rawP.getD 2 0&&&rawP.getD 4 0)|||(rawP.getD 2 0&&&rawP.getD 5 0)|||(rawP.getD 2 0&&&rawP.getD 6 0)|||(rawP.getD 2 0&&&rawP.getD 7 0)|||(rawP.getD 3 0&&&rawP.getD 5 0)|||(rawP.getD 3 0&&&rawP.getD 7 0)|||(rawP.getD 4 0&&&rawP.getD 6 0)|||(rawP.getD 4 0&&&rawP.getD 7 0)|||(rawP.getD 5 0&&&rawP.getD 7 0)|||(rawP.getD 6 0&&&rawP.getD 7 0)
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
def CC : List PEqualNP.CircuitLowerBounds.Gate := [⟨.or, [5, 7]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [15, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [21, 19]⟩, ⟨.or, [22, 20]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dec_f : ∀ x : Fin 8 → Bool, decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) = f x := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t lb z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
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
    {go : (L_meta_53044.X → L_meta_53044.X → Bool) → List L_meta_53044.X → Bool}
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
    {go : (L_meta_53044.X → L_meta_53044.X → Bool) → List L_meta_53044.X → Bool}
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
        have : a.s = c.s := congrArg L_meta_53044.X.s e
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
lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb' m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_53044.X → L_meta_53044.X → Bool) → List L_meta_53044.X → Bool,
      nodeO lb (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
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
      refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx => ?_)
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
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
theorem look1_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k t lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t lb z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t lb z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t lb z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hRle hRinj ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_53044.X.s e))
end sound
noncomputable section
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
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
  refine one_sound X hR hRle hRinj (K := K) (lb := 0) (f := look1 l m g K K) (look1_sound X hR hRle hRinj (K := K) K) hs hcod (un p0 hp0).1 hk (LiveL.ofZ0 hl) hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_53044.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_53044.X.s e)) hpb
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
  refine topC_sound X (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [rIdx_WZ] at hs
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

lemma imp_reject0 {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 16) (hk : k < L)
    (hI : ∀ e ∈ Q, Imp [] e.1 e.2) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L - 1) t p.1 p.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW))⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := hSW hx
    rw [Nat.and_assoc, Nat.and_self]
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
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
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [rIdx_WZ] at hs
  refine lower q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx

theorem imp_of_g1 {Q Q1 : List (ℕ × ℕ)} {Z L : ℕ}
    (hp : pOk Z Q = true) (hp1 : pOk Z Q1 = true) (hL : L ≤ 16)
    (hI : ∀ e ∈ Q, Imp [] e.1 e.2) (hG : ∀ e ∈ Q1, HasGrade 1 e)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L,
      if t = 1 then
        ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, BinarySearch.chk [] Q1 Z (L - 1) 1 p.1 p.2 = false
      else
        ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] Q Z (L - 1) t p.1 p.2 = false) :
    Imp [] Z L := by
  intro q hq hsol
  have hp' := hp
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp'
  obtain ⟨⟨hp0, hp1'⟩, hp2⟩ := hp'
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ [] Z) := by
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
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1') hbd
  have hSW : (S : Set ℕ) ⊆ WZ [] Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    have h3 : mz e.1 &&& mz Z = mz e.1 := Nat.eq_of_beq_eq_true a
    obtain ⟨q', hq', hs'⟩ := hm.const h3 (by rw [tz_sub h3]; exact nb b) (by rw [tz_sub h3]; exact nb c)
    rw [tz_sub h3] at hs'
    exact hI e he q' (by omega) (hs'.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  · have hlow : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) :=
      fun j hj => Nat.find_min hex (by omega)
    by_cases ht1 : t = 1
    · subst ht1
      have hbt := hb 1 (by omega)
      rw [if_pos rfl] at hbt
      obtain ⟨M, hMf, hchk⟩ := hbt
      exact BinarySearch.rejectMinimum hp1 hL (by omega) hG hSW hl hlow M hMf hchk
    · have hbt := hb t (by omega)
      rw [if_neg ht1] at hbt
      obtain ⟨M, hMf, hchk⟩ := hbt
      exact imp_reject0 hp hL (by omega) hI hSW hl hlow M hMf hchk

noncomputable def okTG1 (Q Q1 : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool :=
  ts.all (fun t => bif Nat.beq t 1 then !BinarySearch.chk [] Q1 Z (L - 1) 1 FF 1 else !chk [] Q Z (L - 1) t FF 1)

noncomputable def okEG1 (Q Q1 : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  pOk e.1 Q && pOk e.1 Q1 && Nat.ble e.2 16 &&
    (Q.any (fun x => Nat.ble e.2 x.2) || okTG1 Q Q1 e.1 e.2 (List.range e.2))

lemma imp_okEG1 {Q Q1 : List (ℕ × ℕ)} {e : ℕ × ℕ} (h : okEG1 Q Q1 e = true)
    (hI : ∀ e' ∈ Q, Imp [] e'.1 e'.2) (hG : ∀ e' ∈ Q1, HasGrade 1 e') : Imp [] e.1 e.2 := by
  simp only [okEG1, okTG1, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range] at h
  refine imp_of_g1 h.1.1.1 h.1.1.2 (Nat.le_of_ble_eq_true h.1.2) hI hG (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht => ?_)
  have ht' := h t ht
  split_ifs with ht1
  · subst ht1
    simp only [Nat.beq_refl, Bool.cond_true, Bool.not_eq_true'] at ht'
    exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ht'⟩
  · have hnb : Nat.beq t 1 = false := by
      cases hq : Nat.beq t 1 with
      | true => exact absurd (Nat.eq_of_beq_eq_true hq) ht1
      | false => rfl
    rw [hnb, Bool.cond_false, Bool.not_eq_true'] at ht'
    exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ht'⟩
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

lemma cF {z l} {R : List (ℕ × ℕ)} (h : Imp [] z l) (tail : ∀ e ∈ R, Imp [] e.1 e.2) :
    ∀ e ∈ (z,l)::R, Imp [] e.1 e.2 := by
  intro e he; rcases List.mem_cons.mp he with rfl | ht; exact h; exact tail _ ht
lemma cG {z l} {R : List (ℕ × ℕ)} (h : HasGrade 1 (z,l)) (tail : ∀ e ∈ R, HasGrade 1 e) :
    ∀ e ∈ (z,l)::R, HasGrade 1 e := by
  intro e he; rcases List.mem_cons.mp he with rfl | ht; exact h; exact tail _ ht
def P5 : List (ℕ × ℕ) := []
def G5 : List (ℕ × ℕ) := []
lemma P5ok : ∀ e ∈ P5, Imp [] e.1 e.2 := by simp [P5]
lemma G5ok : ∀ e ∈ G5, HasGrade 1 e := by simp [G5]
def qP_15 : List (ℕ × ℕ) := []
lemma qP_15ok : ∀ e ∈ qP_15, Imp [] e.1 e.2 := P5ok
def qPG_15 : List (ℕ × ℕ) := []
lemma qPG_15ok : ∀ e ∈ qPG_15, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_15 : Imp [] 15 5 := imp_okEG1 (e := (15,5)) (Q := qP_15) (Q1 := qPG_15) (by decide +kernel) qP_15ok qPG_15ok
def qG_15 : List (ℕ × ℕ) := []
lemma qG_15ok : ∀ e ∈ qG_15, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_15 : HasGrade 1 (15,5) := checkedGrade (before := qG_15) (e := (15,5)) p_15 (fun e he => by simpa [gradedRow] using qG_15ok e he) (by decide +kernel)
def qP_23 : List (ℕ × ℕ) := []
lemma qP_23ok : ∀ e ∈ qP_23, Imp [] e.1 e.2 := P5ok
def qPG_23 : List (ℕ × ℕ) := []
lemma qPG_23ok : ∀ e ∈ qPG_23, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_23 : Imp [] 23 5 := imp_okEG1 (e := (23,5)) (Q := qP_23) (Q1 := qPG_23) (by decide +kernel) qP_23ok qPG_23ok
def qG_23 : List (ℕ × ℕ) := []
lemma qG_23ok : ∀ e ∈ qG_23, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_23 : HasGrade 1 (23,5) := checkedGrade (before := qG_23) (e := (23,5)) p_23 (fun e he => by simpa [gradedRow] using qG_23ok e he) (by decide +kernel)
def qP_27 : List (ℕ × ℕ) := []
lemma qP_27ok : ∀ e ∈ qP_27, Imp [] e.1 e.2 := P5ok
def qPG_27 : List (ℕ × ℕ) := []
lemma qPG_27ok : ∀ e ∈ qPG_27, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_27 : Imp [] 27 5 := imp_okEG1 (e := (27,5)) (Q := qP_27) (Q1 := qPG_27) (by decide +kernel) qP_27ok qPG_27ok
def qG_27 : List (ℕ × ℕ) := []
lemma qG_27ok : ∀ e ∈ qG_27, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_27 : HasGrade 1 (27,5) := checkedGrade (before := qG_27) (e := (27,5)) p_27 (fun e he => by simpa [gradedRow] using qG_27ok e he) (by decide +kernel)
def qP_29 : List (ℕ × ℕ) := []
lemma qP_29ok : ∀ e ∈ qP_29, Imp [] e.1 e.2 := P5ok
def qPG_29 : List (ℕ × ℕ) := []
lemma qPG_29ok : ∀ e ∈ qPG_29, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_29 : Imp [] 29 5 := imp_okEG1 (e := (29,5)) (Q := qP_29) (Q1 := qPG_29) (by decide +kernel) qP_29ok qPG_29ok
def qG_29 : List (ℕ × ℕ) := []
lemma qG_29ok : ∀ e ∈ qG_29, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_29 : HasGrade 1 (29,5) := checkedGrade (before := qG_29) (e := (29,5)) p_29 (fun e he => by simpa [gradedRow] using qG_29ok e he) (by decide +kernel)
def qP_30 : List (ℕ × ℕ) := []
lemma qP_30ok : ∀ e ∈ qP_30, Imp [] e.1 e.2 := P5ok
def qPG_30 : List (ℕ × ℕ) := []
lemma qPG_30ok : ∀ e ∈ qPG_30, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_30 : Imp [] 30 5 := imp_okEG1 (e := (30,5)) (Q := qP_30) (Q1 := qPG_30) (by decide +kernel) qP_30ok qPG_30ok
def qG_30 : List (ℕ × ℕ) := []
lemma qG_30ok : ∀ e ∈ qG_30, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_30 : HasGrade 1 (30,5) := checkedGrade (before := qG_30) (e := (30,5)) p_30 (fun e he => by simpa [gradedRow] using qG_30ok e he) (by decide +kernel)
def qP_39 : List (ℕ × ℕ) := []
lemma qP_39ok : ∀ e ∈ qP_39, Imp [] e.1 e.2 := P5ok
def qPG_39 : List (ℕ × ℕ) := []
lemma qPG_39ok : ∀ e ∈ qPG_39, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_39 : Imp [] 39 5 := imp_okEG1 (e := (39,5)) (Q := qP_39) (Q1 := qPG_39) (by decide +kernel) qP_39ok qPG_39ok
def qG_39 : List (ℕ × ℕ) := []
lemma qG_39ok : ∀ e ∈ qG_39, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_39 : HasGrade 1 (39,5) := checkedGrade (before := qG_39) (e := (39,5)) p_39 (fun e he => by simpa [gradedRow] using qG_39ok e he) (by decide +kernel)
def qP_43 : List (ℕ × ℕ) := []
lemma qP_43ok : ∀ e ∈ qP_43, Imp [] e.1 e.2 := P5ok
def qPG_43 : List (ℕ × ℕ) := []
lemma qPG_43ok : ∀ e ∈ qPG_43, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_43 : Imp [] 43 7 := imp_okEG1 (e := (43,7)) (Q := qP_43) (Q1 := qPG_43) (by decide +kernel) qP_43ok qPG_43ok
def qG_43 : List (ℕ × ℕ) := []
lemma qG_43ok : ∀ e ∈ qG_43, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_43 : HasGrade 1 (43,7) := checkedGrade (before := qG_43) (e := (43,7)) p_43 (fun e he => by simpa [gradedRow] using qG_43ok e he) (by decide +kernel)
def qP_45 : List (ℕ × ℕ) := []
lemma qP_45ok : ∀ e ∈ qP_45, Imp [] e.1 e.2 := P5ok
def qPG_45 : List (ℕ × ℕ) := []
lemma qPG_45ok : ∀ e ∈ qPG_45, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_45 : Imp [] 45 7 := imp_okEG1 (e := (45,7)) (Q := qP_45) (Q1 := qPG_45) (by decide +kernel) qP_45ok qPG_45ok
def qG_45 : List (ℕ × ℕ) := []
lemma qG_45ok : ∀ e ∈ qG_45, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_45 : HasGrade 1 (45,7) := checkedGrade (before := qG_45) (e := (45,7)) p_45 (fun e he => by simpa [gradedRow] using qG_45ok e he) (by decide +kernel)
def qP_46 : List (ℕ × ℕ) := []
lemma qP_46ok : ∀ e ∈ qP_46, Imp [] e.1 e.2 := P5ok
def qPG_46 : List (ℕ × ℕ) := []
lemma qPG_46ok : ∀ e ∈ qPG_46, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_46 : Imp [] 46 7 := imp_okEG1 (e := (46,7)) (Q := qP_46) (Q1 := qPG_46) (by decide +kernel) qP_46ok qPG_46ok
def qG_46 : List (ℕ × ℕ) := []
lemma qG_46ok : ∀ e ∈ qG_46, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_46 : HasGrade 1 (46,7) := checkedGrade (before := qG_46) (e := (46,7)) p_46 (fun e he => by simpa [gradedRow] using qG_46ok e he) (by decide +kernel)
def qP_51 : List (ℕ × ℕ) := []
lemma qP_51ok : ∀ e ∈ qP_51, Imp [] e.1 e.2 := P5ok
def qPG_51 : List (ℕ × ℕ) := []
lemma qPG_51ok : ∀ e ∈ qPG_51, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_51 : Imp [] 51 5 := imp_okEG1 (e := (51,5)) (Q := qP_51) (Q1 := qPG_51) (by decide +kernel) qP_51ok qPG_51ok
def qG_51 : List (ℕ × ℕ) := []
lemma qG_51ok : ∀ e ∈ qG_51, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_51 : HasGrade 1 (51,5) := checkedGrade (before := qG_51) (e := (51,5)) p_51 (fun e he => by simpa [gradedRow] using qG_51ok e he) (by decide +kernel)
def qP_53 : List (ℕ × ℕ) := []
lemma qP_53ok : ∀ e ∈ qP_53, Imp [] e.1 e.2 := P5ok
def qPG_53 : List (ℕ × ℕ) := []
lemma qPG_53ok : ∀ e ∈ qPG_53, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_53 : Imp [] 53 5 := imp_okEG1 (e := (53,5)) (Q := qP_53) (Q1 := qPG_53) (by decide +kernel) qP_53ok qPG_53ok
def qG_53 : List (ℕ × ℕ) := []
lemma qG_53ok : ∀ e ∈ qG_53, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_53 : HasGrade 1 (53,5) := checkedGrade (before := qG_53) (e := (53,5)) p_53 (fun e he => by simpa [gradedRow] using qG_53ok e he) (by decide +kernel)
def qP_54 : List (ℕ × ℕ) := []
lemma qP_54ok : ∀ e ∈ qP_54, Imp [] e.1 e.2 := P5ok
def qPG_54 : List (ℕ × ℕ) := []
lemma qPG_54ok : ∀ e ∈ qPG_54, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_54 : Imp [] 54 5 := imp_okEG1 (e := (54,5)) (Q := qP_54) (Q1 := qPG_54) (by decide +kernel) qP_54ok qPG_54ok
def qG_54 : List (ℕ × ℕ) := []
lemma qG_54ok : ∀ e ∈ qG_54, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_54 : HasGrade 1 (54,5) := checkedGrade (before := qG_54) (e := (54,5)) p_54 (fun e he => by simpa [gradedRow] using qG_54ok e he) (by decide +kernel)
def qP_57 : List (ℕ × ℕ) := []
lemma qP_57ok : ∀ e ∈ qP_57, Imp [] e.1 e.2 := P5ok
def qPG_57 : List (ℕ × ℕ) := []
lemma qPG_57ok : ∀ e ∈ qPG_57, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_57 : Imp [] 57 5 := imp_okEG1 (e := (57,5)) (Q := qP_57) (Q1 := qPG_57) (by decide +kernel) qP_57ok qPG_57ok
def qG_57 : List (ℕ × ℕ) := []
lemma qG_57ok : ∀ e ∈ qG_57, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_57 : HasGrade 1 (57,5) := checkedGrade (before := qG_57) (e := (57,5)) p_57 (fun e he => by simpa [gradedRow] using qG_57ok e he) (by decide +kernel)
def qP_58 : List (ℕ × ℕ) := []
lemma qP_58ok : ∀ e ∈ qP_58, Imp [] e.1 e.2 := P5ok
def qPG_58 : List (ℕ × ℕ) := []
lemma qPG_58ok : ∀ e ∈ qPG_58, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_58 : Imp [] 58 7 := imp_okEG1 (e := (58,7)) (Q := qP_58) (Q1 := qPG_58) (by decide +kernel) qP_58ok qPG_58ok
def qG_58 : List (ℕ × ℕ) := []
lemma qG_58ok : ∀ e ∈ qG_58, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_58 : HasGrade 1 (58,7) := checkedGrade (before := qG_58) (e := (58,7)) p_58 (fun e he => by simpa [gradedRow] using qG_58ok e he) (by decide +kernel)
def qP_60 : List (ℕ × ℕ) := []
lemma qP_60ok : ∀ e ∈ qP_60, Imp [] e.1 e.2 := P5ok
def qPG_60 : List (ℕ × ℕ) := []
lemma qPG_60ok : ∀ e ∈ qPG_60, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_60 : Imp [] 60 5 := imp_okEG1 (e := (60,5)) (Q := qP_60) (Q1 := qPG_60) (by decide +kernel) qP_60ok qPG_60ok
def qG_60 : List (ℕ × ℕ) := []
lemma qG_60ok : ∀ e ∈ qG_60, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_60 : HasGrade 1 (60,5) := checkedGrade (before := qG_60) (e := (60,5)) p_60 (fun e he => by simpa [gradedRow] using qG_60ok e he) (by decide +kernel)
def qP_71 : List (ℕ × ℕ) := []
lemma qP_71ok : ∀ e ∈ qP_71, Imp [] e.1 e.2 := P5ok
def qPG_71 : List (ℕ × ℕ) := []
lemma qPG_71ok : ∀ e ∈ qPG_71, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_71 : Imp [] 71 5 := imp_okEG1 (e := (71,5)) (Q := qP_71) (Q1 := qPG_71) (by decide +kernel) qP_71ok qPG_71ok
def qG_71 : List (ℕ × ℕ) := []
lemma qG_71ok : ∀ e ∈ qG_71, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_71 : HasGrade 1 (71,5) := checkedGrade (before := qG_71) (e := (71,5)) p_71 (fun e he => by simpa [gradedRow] using qG_71ok e he) (by decide +kernel)
def qP_75 : List (ℕ × ℕ) := []
lemma qP_75ok : ∀ e ∈ qP_75, Imp [] e.1 e.2 := P5ok
def qPG_75 : List (ℕ × ℕ) := []
lemma qPG_75ok : ∀ e ∈ qPG_75, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_75 : Imp [] 75 5 := imp_okEG1 (e := (75,5)) (Q := qP_75) (Q1 := qPG_75) (by decide +kernel) qP_75ok qPG_75ok
def qG_75 : List (ℕ × ℕ) := []
lemma qG_75ok : ∀ e ∈ qG_75, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_75 : HasGrade 1 (75,5) := checkedGrade (before := qG_75) (e := (75,5)) p_75 (fun e he => by simpa [gradedRow] using qG_75ok e he) (by decide +kernel)
def qP_77 : List (ℕ × ℕ) := []
lemma qP_77ok : ∀ e ∈ qP_77, Imp [] e.1 e.2 := P5ok
def qPG_77 : List (ℕ × ℕ) := []
lemma qPG_77ok : ∀ e ∈ qPG_77, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_77 : Imp [] 77 5 := imp_okEG1 (e := (77,5)) (Q := qP_77) (Q1 := qPG_77) (by decide +kernel) qP_77ok qPG_77ok
def qG_77 : List (ℕ × ℕ) := []
lemma qG_77ok : ∀ e ∈ qG_77, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_77 : HasGrade 1 (77,5) := checkedGrade (before := qG_77) (e := (77,5)) p_77 (fun e he => by simpa [gradedRow] using qG_77ok e he) (by decide +kernel)
def qP_78 : List (ℕ × ℕ) := []
lemma qP_78ok : ∀ e ∈ qP_78, Imp [] e.1 e.2 := P5ok
def qPG_78 : List (ℕ × ℕ) := []
lemma qPG_78ok : ∀ e ∈ qPG_78, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_78 : Imp [] 78 5 := imp_okEG1 (e := (78,5)) (Q := qP_78) (Q1 := qPG_78) (by decide +kernel) qP_78ok qPG_78ok
def qG_78 : List (ℕ × ℕ) := []
lemma qG_78ok : ∀ e ∈ qG_78, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_78 : HasGrade 1 (78,5) := checkedGrade (before := qG_78) (e := (78,5)) p_78 (fun e he => by simpa [gradedRow] using qG_78ok e he) (by decide +kernel)
def qP_83 : List (ℕ × ℕ) := []
lemma qP_83ok : ∀ e ∈ qP_83, Imp [] e.1 e.2 := P5ok
def qPG_83 : List (ℕ × ℕ) := []
lemma qPG_83ok : ∀ e ∈ qPG_83, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_83 : Imp [] 83 5 := imp_okEG1 (e := (83,5)) (Q := qP_83) (Q1 := qPG_83) (by decide +kernel) qP_83ok qPG_83ok
def qG_83 : List (ℕ × ℕ) := []
lemma qG_83ok : ∀ e ∈ qG_83, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_83 : HasGrade 1 (83,5) := checkedGrade (before := qG_83) (e := (83,5)) p_83 (fun e he => by simpa [gradedRow] using qG_83ok e he) (by decide +kernel)
def qP_85 : List (ℕ × ℕ) := []
lemma qP_85ok : ∀ e ∈ qP_85, Imp [] e.1 e.2 := P5ok
def qPG_85 : List (ℕ × ℕ) := []
lemma qPG_85ok : ∀ e ∈ qPG_85, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_85 : Imp [] 85 7 := imp_okEG1 (e := (85,7)) (Q := qP_85) (Q1 := qPG_85) (by decide +kernel) qP_85ok qPG_85ok
def qG_85 : List (ℕ × ℕ) := []
lemma qG_85ok : ∀ e ∈ qG_85, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_85 : HasGrade 1 (85,7) := checkedGrade (before := qG_85) (e := (85,7)) p_85 (fun e he => by simpa [gradedRow] using qG_85ok e he) (by decide +kernel)
def qP_86 : List (ℕ × ℕ) := []
lemma qP_86ok : ∀ e ∈ qP_86, Imp [] e.1 e.2 := P5ok
def qPG_86 : List (ℕ × ℕ) := []
lemma qPG_86ok : ∀ e ∈ qPG_86, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_86 : Imp [] 86 5 := imp_okEG1 (e := (86,5)) (Q := qP_86) (Q1 := qPG_86) (by decide +kernel) qP_86ok qPG_86ok
def qG_86 : List (ℕ × ℕ) := []
lemma qG_86ok : ∀ e ∈ qG_86, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_86 : HasGrade 1 (86,5) := checkedGrade (before := qG_86) (e := (86,5)) p_86 (fun e he => by simpa [gradedRow] using qG_86ok e he) (by decide +kernel)
def qP_89 : List (ℕ × ℕ) := []
lemma qP_89ok : ∀ e ∈ qP_89, Imp [] e.1 e.2 := P5ok
def qPG_89 : List (ℕ × ℕ) := []
lemma qPG_89ok : ∀ e ∈ qPG_89, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_89 : Imp [] 89 5 := imp_okEG1 (e := (89,5)) (Q := qP_89) (Q1 := qPG_89) (by decide +kernel) qP_89ok qPG_89ok
def qG_89 : List (ℕ × ℕ) := []
lemma qG_89ok : ∀ e ∈ qG_89, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_89 : HasGrade 1 (89,5) := checkedGrade (before := qG_89) (e := (89,5)) p_89 (fun e he => by simpa [gradedRow] using qG_89ok e he) (by decide +kernel)
def qP_90 : List (ℕ × ℕ) := []
lemma qP_90ok : ∀ e ∈ qP_90, Imp [] e.1 e.2 := P5ok
def qPG_90 : List (ℕ × ℕ) := []
lemma qPG_90ok : ∀ e ∈ qPG_90, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_90 : Imp [] 90 7 := imp_okEG1 (e := (90,7)) (Q := qP_90) (Q1 := qPG_90) (by decide +kernel) qP_90ok qPG_90ok
def qG_90 : List (ℕ × ℕ) := []
lemma qG_90ok : ∀ e ∈ qG_90, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_90 : HasGrade 1 (90,7) := checkedGrade (before := qG_90) (e := (90,7)) p_90 (fun e he => by simpa [gradedRow] using qG_90ok e he) (by decide +kernel)
def qP_92 : List (ℕ × ℕ) := []
lemma qP_92ok : ∀ e ∈ qP_92, Imp [] e.1 e.2 := P5ok
def qPG_92 : List (ℕ × ℕ) := []
lemma qPG_92ok : ∀ e ∈ qPG_92, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_92 : Imp [] 92 5 := imp_okEG1 (e := (92,5)) (Q := qP_92) (Q1 := qPG_92) (by decide +kernel) qP_92ok qPG_92ok
def qG_92 : List (ℕ × ℕ) := []
lemma qG_92ok : ∀ e ∈ qG_92, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_92 : HasGrade 1 (92,5) := checkedGrade (before := qG_92) (e := (92,5)) p_92 (fun e he => by simpa [gradedRow] using qG_92ok e he) (by decide +kernel)
def qP_99 : List (ℕ × ℕ) := []
lemma qP_99ok : ∀ e ∈ qP_99, Imp [] e.1 e.2 := P5ok
def qPG_99 : List (ℕ × ℕ) := []
lemma qPG_99ok : ∀ e ∈ qPG_99, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_99 : Imp [] 99 5 := imp_okEG1 (e := (99,5)) (Q := qP_99) (Q1 := qPG_99) (by decide +kernel) qP_99ok qPG_99ok
def qG_99 : List (ℕ × ℕ) := []
lemma qG_99ok : ∀ e ∈ qG_99, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_99 : HasGrade 1 (99,5) := checkedGrade (before := qG_99) (e := (99,5)) p_99 (fun e he => by simpa [gradedRow] using qG_99ok e he) (by decide +kernel)
def qP_101 : List (ℕ × ℕ) := []
lemma qP_101ok : ∀ e ∈ qP_101, Imp [] e.1 e.2 := P5ok
def qPG_101 : List (ℕ × ℕ) := []
lemma qPG_101ok : ∀ e ∈ qPG_101, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_101 : Imp [] 101 5 := imp_okEG1 (e := (101,5)) (Q := qP_101) (Q1 := qPG_101) (by decide +kernel) qP_101ok qPG_101ok
def qG_101 : List (ℕ × ℕ) := []
lemma qG_101ok : ∀ e ∈ qG_101, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_101 : HasGrade 1 (101,5) := checkedGrade (before := qG_101) (e := (101,5)) p_101 (fun e he => by simpa [gradedRow] using qG_101ok e he) (by decide +kernel)
def qP_102 : List (ℕ × ℕ) := []
lemma qP_102ok : ∀ e ∈ qP_102, Imp [] e.1 e.2 := P5ok
def qPG_102 : List (ℕ × ℕ) := []
lemma qPG_102ok : ∀ e ∈ qPG_102, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_102 : Imp [] 102 5 := imp_okEG1 (e := (102,5)) (Q := qP_102) (Q1 := qPG_102) (by decide +kernel) qP_102ok qPG_102ok
def qG_102 : List (ℕ × ℕ) := []
lemma qG_102ok : ∀ e ∈ qG_102, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_102 : HasGrade 1 (102,5) := checkedGrade (before := qG_102) (e := (102,5)) p_102 (fun e he => by simpa [gradedRow] using qG_102ok e he) (by decide +kernel)
def qP_105 : List (ℕ × ℕ) := []
lemma qP_105ok : ∀ e ∈ qP_105, Imp [] e.1 e.2 := P5ok
def qPG_105 : List (ℕ × ℕ) := []
lemma qPG_105ok : ∀ e ∈ qPG_105, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_105 : Imp [] 105 5 := imp_okEG1 (e := (105,5)) (Q := qP_105) (Q1 := qPG_105) (by decide +kernel) qP_105ok qPG_105ok
def qG_105 : List (ℕ × ℕ) := []
lemma qG_105ok : ∀ e ∈ qG_105, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_105 : HasGrade 1 (105,5) := checkedGrade (before := qG_105) (e := (105,5)) p_105 (fun e he => by simpa [gradedRow] using qG_105ok e he) (by decide +kernel)
def qP_106 : List (ℕ × ℕ) := []
lemma qP_106ok : ∀ e ∈ qP_106, Imp [] e.1 e.2 := P5ok
def qPG_106 : List (ℕ × ℕ) := []
lemma qPG_106ok : ∀ e ∈ qPG_106, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_106 : Imp [] 106 7 := imp_okEG1 (e := (106,7)) (Q := qP_106) (Q1 := qPG_106) (by decide +kernel) qP_106ok qPG_106ok
def qG_106 : List (ℕ × ℕ) := []
lemma qG_106ok : ∀ e ∈ qG_106, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_106 : HasGrade 1 (106,7) := checkedGrade (before := qG_106) (e := (106,7)) p_106 (fun e he => by simpa [gradedRow] using qG_106ok e he) (by decide +kernel)
def qP_108 : List (ℕ × ℕ) := []
lemma qP_108ok : ∀ e ∈ qP_108, Imp [] e.1 e.2 := P5ok
def qPG_108 : List (ℕ × ℕ) := []
lemma qPG_108ok : ∀ e ∈ qPG_108, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_108 : Imp [] 108 5 := imp_okEG1 (e := (108,5)) (Q := qP_108) (Q1 := qPG_108) (by decide +kernel) qP_108ok qPG_108ok
def qG_108 : List (ℕ × ℕ) := []
lemma qG_108ok : ∀ e ∈ qG_108, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_108 : HasGrade 1 (108,5) := checkedGrade (before := qG_108) (e := (108,5)) p_108 (fun e he => by simpa [gradedRow] using qG_108ok e he) (by decide +kernel)
def qP_113 : List (ℕ × ℕ) := []
lemma qP_113ok : ∀ e ∈ qP_113, Imp [] e.1 e.2 := P5ok
def qPG_113 : List (ℕ × ℕ) := []
lemma qPG_113ok : ∀ e ∈ qPG_113, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_113 : Imp [] 113 5 := imp_okEG1 (e := (113,5)) (Q := qP_113) (Q1 := qPG_113) (by decide +kernel) qP_113ok qPG_113ok
def qG_113 : List (ℕ × ℕ) := []
lemma qG_113ok : ∀ e ∈ qG_113, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_113 : HasGrade 1 (113,5) := checkedGrade (before := qG_113) (e := (113,5)) p_113 (fun e he => by simpa [gradedRow] using qG_113ok e he) (by decide +kernel)
def qP_114 : List (ℕ × ℕ) := []
lemma qP_114ok : ∀ e ∈ qP_114, Imp [] e.1 e.2 := P5ok
def qPG_114 : List (ℕ × ℕ) := []
lemma qPG_114ok : ∀ e ∈ qPG_114, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_114 : Imp [] 114 5 := imp_okEG1 (e := (114,5)) (Q := qP_114) (Q1 := qPG_114) (by decide +kernel) qP_114ok qPG_114ok
def qG_114 : List (ℕ × ℕ) := []
lemma qG_114ok : ∀ e ∈ qG_114, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_114 : HasGrade 1 (114,5) := checkedGrade (before := qG_114) (e := (114,5)) p_114 (fun e he => by simpa [gradedRow] using qG_114ok e he) (by decide +kernel)
def qP_116 : List (ℕ × ℕ) := []
lemma qP_116ok : ∀ e ∈ qP_116, Imp [] e.1 e.2 := P5ok
def qPG_116 : List (ℕ × ℕ) := []
lemma qPG_116ok : ∀ e ∈ qPG_116, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_116 : Imp [] 116 5 := imp_okEG1 (e := (116,5)) (Q := qP_116) (Q1 := qPG_116) (by decide +kernel) qP_116ok qPG_116ok
def qG_116 : List (ℕ × ℕ) := []
lemma qG_116ok : ∀ e ∈ qG_116, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_116 : HasGrade 1 (116,5) := checkedGrade (before := qG_116) (e := (116,5)) p_116 (fun e he => by simpa [gradedRow] using qG_116ok e he) (by decide +kernel)
def qP_120 : List (ℕ × ℕ) := []
lemma qP_120ok : ∀ e ∈ qP_120, Imp [] e.1 e.2 := P5ok
def qPG_120 : List (ℕ × ℕ) := []
lemma qPG_120ok : ∀ e ∈ qPG_120, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_120 : Imp [] 120 5 := imp_okEG1 (e := (120,5)) (Q := qP_120) (Q1 := qPG_120) (by decide +kernel) qP_120ok qPG_120ok
def qG_120 : List (ℕ × ℕ) := []
lemma qG_120ok : ∀ e ∈ qG_120, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_120 : HasGrade 1 (120,5) := checkedGrade (before := qG_120) (e := (120,5)) p_120 (fun e he => by simpa [gradedRow] using qG_120ok e he) (by decide +kernel)
def qP_139 : List (ℕ × ℕ) := []
lemma qP_139ok : ∀ e ∈ qP_139, Imp [] e.1 e.2 := P5ok
def qPG_139 : List (ℕ × ℕ) := []
lemma qPG_139ok : ∀ e ∈ qPG_139, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_139 : Imp [] 139 5 := imp_okEG1 (e := (139,5)) (Q := qP_139) (Q1 := qPG_139) (by decide +kernel) qP_139ok qPG_139ok
def qG_139 : List (ℕ × ℕ) := []
lemma qG_139ok : ∀ e ∈ qG_139, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_139 : HasGrade 1 (139,5) := checkedGrade (before := qG_139) (e := (139,5)) p_139 (fun e he => by simpa [gradedRow] using qG_139ok e he) (by decide +kernel)
def qP_141 : List (ℕ × ℕ) := []
lemma qP_141ok : ∀ e ∈ qP_141, Imp [] e.1 e.2 := P5ok
def qPG_141 : List (ℕ × ℕ) := []
lemma qPG_141ok : ∀ e ∈ qPG_141, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_141 : Imp [] 141 5 := imp_okEG1 (e := (141,5)) (Q := qP_141) (Q1 := qPG_141) (by decide +kernel) qP_141ok qPG_141ok
def qG_141 : List (ℕ × ℕ) := []
lemma qG_141ok : ∀ e ∈ qG_141, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_141 : HasGrade 1 (141,5) := checkedGrade (before := qG_141) (e := (141,5)) p_141 (fun e he => by simpa [gradedRow] using qG_141ok e he) (by decide +kernel)
def qP_142 : List (ℕ × ℕ) := []
lemma qP_142ok : ∀ e ∈ qP_142, Imp [] e.1 e.2 := P5ok
def qPG_142 : List (ℕ × ℕ) := []
lemma qPG_142ok : ∀ e ∈ qPG_142, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_142 : Imp [] 142 5 := imp_okEG1 (e := (142,5)) (Q := qP_142) (Q1 := qPG_142) (by decide +kernel) qP_142ok qPG_142ok
def qG_142 : List (ℕ × ℕ) := []
lemma qG_142ok : ∀ e ∈ qG_142, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_142 : HasGrade 1 (142,5) := checkedGrade (before := qG_142) (e := (142,5)) p_142 (fun e he => by simpa [gradedRow] using qG_142ok e he) (by decide +kernel)
def qP_147 : List (ℕ × ℕ) := []
lemma qP_147ok : ∀ e ∈ qP_147, Imp [] e.1 e.2 := P5ok
def qPG_147 : List (ℕ × ℕ) := []
lemma qPG_147ok : ∀ e ∈ qPG_147, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_147 : Imp [] 147 4 := imp_okEG1 (e := (147,4)) (Q := qP_147) (Q1 := qPG_147) (by decide +kernel) qP_147ok qPG_147ok
def qG_147 : List (ℕ × ℕ) := []
lemma qG_147ok : ∀ e ∈ qG_147, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_147 : HasGrade 1 (147,4) := checkedGrade (before := qG_147) (e := (147,4)) p_147 (fun e he => by simpa [gradedRow] using qG_147ok e he) (by decide +kernel)
def qP_149 : List (ℕ × ℕ) := []
lemma qP_149ok : ∀ e ∈ qP_149, Imp [] e.1 e.2 := P5ok
def qPG_149 : List (ℕ × ℕ) := []
lemma qPG_149ok : ∀ e ∈ qPG_149, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_149 : Imp [] 149 5 := imp_okEG1 (e := (149,5)) (Q := qP_149) (Q1 := qPG_149) (by decide +kernel) qP_149ok qPG_149ok
def qG_149 : List (ℕ × ℕ) := []
lemma qG_149ok : ∀ e ∈ qG_149, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_149 : HasGrade 1 (149,5) := checkedGrade (before := qG_149) (e := (149,5)) p_149 (fun e he => by simpa [gradedRow] using qG_149ok e he) (by decide +kernel)
def qP_150 : List (ℕ × ℕ) := []
lemma qP_150ok : ∀ e ∈ qP_150, Imp [] e.1 e.2 := P5ok
def qPG_150 : List (ℕ × ℕ) := []
lemma qPG_150ok : ∀ e ∈ qPG_150, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_150 : Imp [] 150 4 := imp_okEG1 (e := (150,4)) (Q := qP_150) (Q1 := qPG_150) (by decide +kernel) qP_150ok qPG_150ok
def qG_150 : List (ℕ × ℕ) := []
lemma qG_150ok : ∀ e ∈ qG_150, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_150 : HasGrade 1 (150,4) := checkedGrade (before := qG_150) (e := (150,4)) p_150 (fun e he => by simpa [gradedRow] using qG_150ok e he) (by decide +kernel)
def qP_154 : List (ℕ × ℕ) := []
lemma qP_154ok : ∀ e ∈ qP_154, Imp [] e.1 e.2 := P5ok
def qPG_154 : List (ℕ × ℕ) := []
lemma qPG_154ok : ∀ e ∈ qPG_154, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_154 : Imp [] 154 5 := imp_okEG1 (e := (154,5)) (Q := qP_154) (Q1 := qPG_154) (by decide +kernel) qP_154ok qPG_154ok
def qG_154 : List (ℕ × ℕ) := []
lemma qG_154ok : ∀ e ∈ qG_154, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_154 : HasGrade 1 (154,5) := checkedGrade (before := qG_154) (e := (154,5)) p_154 (fun e he => by simpa [gradedRow] using qG_154ok e he) (by decide +kernel)
def qP_163 : List (ℕ × ℕ) := []
lemma qP_163ok : ∀ e ∈ qP_163, Imp [] e.1 e.2 := P5ok
def qPG_163 : List (ℕ × ℕ) := []
lemma qPG_163ok : ∀ e ∈ qPG_163, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_163 : Imp [] 163 4 := imp_okEG1 (e := (163,4)) (Q := qP_163) (Q1 := qPG_163) (by decide +kernel) qP_163ok qPG_163ok
def qG_163 : List (ℕ × ℕ) := []
lemma qG_163ok : ∀ e ∈ qG_163, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_163 : HasGrade 1 (163,4) := checkedGrade (before := qG_163) (e := (163,4)) p_163 (fun e he => by simpa [gradedRow] using qG_163ok e he) (by decide +kernel)
def qP_165 : List (ℕ × ℕ) := []
lemma qP_165ok : ∀ e ∈ qP_165, Imp [] e.1 e.2 := P5ok
def qPG_165 : List (ℕ × ℕ) := []
lemma qPG_165ok : ∀ e ∈ qPG_165, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_165 : Imp [] 165 5 := imp_okEG1 (e := (165,5)) (Q := qP_165) (Q1 := qPG_165) (by decide +kernel) qP_165ok qPG_165ok
def qG_165 : List (ℕ × ℕ) := []
lemma qG_165ok : ∀ e ∈ qG_165, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_165 : HasGrade 1 (165,5) := checkedGrade (before := qG_165) (e := (165,5)) p_165 (fun e he => by simpa [gradedRow] using qG_165ok e he) (by decide +kernel)
def qP_166 : List (ℕ × ℕ) := []
lemma qP_166ok : ∀ e ∈ qP_166, Imp [] e.1 e.2 := P5ok
def qPG_166 : List (ℕ × ℕ) := []
lemma qPG_166ok : ∀ e ∈ qPG_166, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_166 : Imp [] 166 4 := imp_okEG1 (e := (166,4)) (Q := qP_166) (Q1 := qPG_166) (by decide +kernel) qP_166ok qPG_166ok
def qG_166 : List (ℕ × ℕ) := []
lemma qG_166ok : ∀ e ∈ qG_166, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_166 : HasGrade 1 (166,4) := checkedGrade (before := qG_166) (e := (166,4)) p_166 (fun e he => by simpa [gradedRow] using qG_166ok e he) (by decide +kernel)
def qP_169 : List (ℕ × ℕ) := []
lemma qP_169ok : ∀ e ∈ qP_169, Imp [] e.1 e.2 := P5ok
def qPG_169 : List (ℕ × ℕ) := []
lemma qPG_169ok : ∀ e ∈ qPG_169, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_169 : Imp [] 169 5 := imp_okEG1 (e := (169,5)) (Q := qP_169) (Q1 := qPG_169) (by decide +kernel) qP_169ok qPG_169ok
def qG_169 : List (ℕ × ℕ) := []
lemma qG_169ok : ∀ e ∈ qG_169, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_169 : HasGrade 1 (169,5) := checkedGrade (before := qG_169) (e := (169,5)) p_169 (fun e he => by simpa [gradedRow] using qG_169ok e he) (by decide +kernel)
def qP_170 : List (ℕ × ℕ) := []
lemma qP_170ok : ∀ e ∈ qP_170, Imp [] e.1 e.2 := P5ok
def qPG_170 : List (ℕ × ℕ) := []
lemma qPG_170ok : ∀ e ∈ qPG_170, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_170 : Imp [] 170 7 := imp_okEG1 (e := (170,7)) (Q := qP_170) (Q1 := qPG_170) (by decide +kernel) qP_170ok qPG_170ok
def qG_170 : List (ℕ × ℕ) := []
lemma qG_170ok : ∀ e ∈ qG_170, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_170 : HasGrade 1 (170,7) := checkedGrade (before := qG_170) (e := (170,7)) p_170 (fun e he => by simpa [gradedRow] using qG_170ok e he) (by decide +kernel)
def qP_172 : List (ℕ × ℕ) := []
lemma qP_172ok : ∀ e ∈ qP_172, Imp [] e.1 e.2 := P5ok
def qPG_172 : List (ℕ × ℕ) := []
lemma qPG_172ok : ∀ e ∈ qPG_172, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_172 : Imp [] 172 5 := imp_okEG1 (e := (172,5)) (Q := qP_172) (Q1 := qPG_172) (by decide +kernel) qP_172ok qPG_172ok
def qG_172 : List (ℕ × ℕ) := []
lemma qG_172ok : ∀ e ∈ qG_172, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_172 : HasGrade 1 (172,5) := checkedGrade (before := qG_172) (e := (172,5)) p_172 (fun e he => by simpa [gradedRow] using qG_172ok e he) (by decide +kernel)
def qP_177 : List (ℕ × ℕ) := []
lemma qP_177ok : ∀ e ∈ qP_177, Imp [] e.1 e.2 := P5ok
def qPG_177 : List (ℕ × ℕ) := []
lemma qPG_177ok : ∀ e ∈ qPG_177, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_177 : Imp [] 177 4 := imp_okEG1 (e := (177,4)) (Q := qP_177) (Q1 := qPG_177) (by decide +kernel) qP_177ok qPG_177ok
def qG_177 : List (ℕ × ℕ) := []
lemma qG_177ok : ∀ e ∈ qG_177, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_177 : HasGrade 1 (177,4) := checkedGrade (before := qG_177) (e := (177,4)) p_177 (fun e he => by simpa [gradedRow] using qG_177ok e he) (by decide +kernel)
def qP_178 : List (ℕ × ℕ) := []
lemma qP_178ok : ∀ e ∈ qP_178, Imp [] e.1 e.2 := P5ok
def qPG_178 : List (ℕ × ℕ) := []
lemma qPG_178ok : ∀ e ∈ qPG_178, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_178 : Imp [] 178 4 := imp_okEG1 (e := (178,4)) (Q := qP_178) (Q1 := qPG_178) (by decide +kernel) qP_178ok qPG_178ok
def qG_178 : List (ℕ × ℕ) := []
lemma qG_178ok : ∀ e ∈ qG_178, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_178 : HasGrade 1 (178,4) := checkedGrade (before := qG_178) (e := (178,4)) p_178 (fun e he => by simpa [gradedRow] using qG_178ok e he) (by decide +kernel)
def qP_180 : List (ℕ × ℕ) := []
lemma qP_180ok : ∀ e ∈ qP_180, Imp [] e.1 e.2 := P5ok
def qPG_180 : List (ℕ × ℕ) := []
lemma qPG_180ok : ∀ e ∈ qPG_180, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_180 : Imp [] 180 4 := imp_okEG1 (e := (180,4)) (Q := qP_180) (Q1 := qPG_180) (by decide +kernel) qP_180ok qPG_180ok
def qG_180 : List (ℕ × ℕ) := []
lemma qG_180ok : ∀ e ∈ qG_180, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_180 : HasGrade 1 (180,4) := checkedGrade (before := qG_180) (e := (180,4)) p_180 (fun e he => by simpa [gradedRow] using qG_180ok e he) (by decide +kernel)
def qP_184 : List (ℕ × ℕ) := []
lemma qP_184ok : ∀ e ∈ qP_184, Imp [] e.1 e.2 := P5ok
def qPG_184 : List (ℕ × ℕ) := []
lemma qPG_184ok : ∀ e ∈ qPG_184, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_184 : Imp [] 184 5 := imp_okEG1 (e := (184,5)) (Q := qP_184) (Q1 := qPG_184) (by decide +kernel) qP_184ok qPG_184ok
def qG_184 : List (ℕ × ℕ) := []
lemma qG_184ok : ∀ e ∈ qG_184, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_184 : HasGrade 1 (184,5) := checkedGrade (before := qG_184) (e := (184,5)) p_184 (fun e he => by simpa [gradedRow] using qG_184ok e he) (by decide +kernel)
def qP_195 : List (ℕ × ℕ) := []
lemma qP_195ok : ∀ e ∈ qP_195, Imp [] e.1 e.2 := P5ok
def qPG_195 : List (ℕ × ℕ) := []
lemma qPG_195ok : ∀ e ∈ qPG_195, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_195 : Imp [] 195 4 := imp_okEG1 (e := (195,4)) (Q := qP_195) (Q1 := qPG_195) (by decide +kernel) qP_195ok qPG_195ok
def qG_195 : List (ℕ × ℕ) := []
lemma qG_195ok : ∀ e ∈ qG_195, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_195 : HasGrade 1 (195,4) := checkedGrade (before := qG_195) (e := (195,4)) p_195 (fun e he => by simpa [gradedRow] using qG_195ok e he) (by decide +kernel)
def qP_197 : List (ℕ × ℕ) := []
lemma qP_197ok : ∀ e ∈ qP_197, Imp [] e.1 e.2 := P5ok
def qPG_197 : List (ℕ × ℕ) := []
lemma qPG_197ok : ∀ e ∈ qPG_197, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_197 : Imp [] 197 5 := imp_okEG1 (e := (197,5)) (Q := qP_197) (Q1 := qPG_197) (by decide +kernel) qP_197ok qPG_197ok
def qG_197 : List (ℕ × ℕ) := []
lemma qG_197ok : ∀ e ∈ qG_197, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_197 : HasGrade 1 (197,5) := checkedGrade (before := qG_197) (e := (197,5)) p_197 (fun e he => by simpa [gradedRow] using qG_197ok e he) (by decide +kernel)
def qP_198 : List (ℕ × ℕ) := []
lemma qP_198ok : ∀ e ∈ qP_198, Imp [] e.1 e.2 := P5ok
def qPG_198 : List (ℕ × ℕ) := []
lemma qPG_198ok : ∀ e ∈ qPG_198, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_198 : Imp [] 198 4 := imp_okEG1 (e := (198,4)) (Q := qP_198) (Q1 := qPG_198) (by decide +kernel) qP_198ok qPG_198ok
def qG_198 : List (ℕ × ℕ) := []
lemma qG_198ok : ∀ e ∈ qG_198, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_198 : HasGrade 1 (198,4) := checkedGrade (before := qG_198) (e := (198,4)) p_198 (fun e he => by simpa [gradedRow] using qG_198ok e he) (by decide +kernel)
def qP_202 : List (ℕ × ℕ) := []
lemma qP_202ok : ∀ e ∈ qP_202, Imp [] e.1 e.2 := P5ok
def qPG_202 : List (ℕ × ℕ) := []
lemma qPG_202ok : ∀ e ∈ qPG_202, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_202 : Imp [] 202 5 := imp_okEG1 (e := (202,5)) (Q := qP_202) (Q1 := qPG_202) (by decide +kernel) qP_202ok qPG_202ok
def qG_202 : List (ℕ × ℕ) := []
lemma qG_202ok : ∀ e ∈ qG_202, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_202 : HasGrade 1 (202,5) := checkedGrade (before := qG_202) (e := (202,5)) p_202 (fun e he => by simpa [gradedRow] using qG_202ok e he) (by decide +kernel)
def qP_209 : List (ℕ × ℕ) := []
lemma qP_209ok : ∀ e ∈ qP_209, Imp [] e.1 e.2 := P5ok
def qPG_209 : List (ℕ × ℕ) := []
lemma qPG_209ok : ∀ e ∈ qPG_209, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_209 : Imp [] 209 5 := imp_okEG1 (e := (209,5)) (Q := qP_209) (Q1 := qPG_209) (by decide +kernel) qP_209ok qPG_209ok
def qG_209 : List (ℕ × ℕ) := []
lemma qG_209ok : ∀ e ∈ qG_209, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_209 : HasGrade 1 (209,5) := checkedGrade (before := qG_209) (e := (209,5)) p_209 (fun e he => by simpa [gradedRow] using qG_209ok e he) (by decide +kernel)
def qP_210 : List (ℕ × ℕ) := []
lemma qP_210ok : ∀ e ∈ qP_210, Imp [] e.1 e.2 := P5ok
def qPG_210 : List (ℕ × ℕ) := []
lemma qPG_210ok : ∀ e ∈ qPG_210, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_210 : Imp [] 210 5 := imp_okEG1 (e := (210,5)) (Q := qP_210) (Q1 := qPG_210) (by decide +kernel) qP_210ok qPG_210ok
def qG_210 : List (ℕ × ℕ) := []
lemma qG_210ok : ∀ e ∈ qG_210, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_210 : HasGrade 1 (210,5) := checkedGrade (before := qG_210) (e := (210,5)) p_210 (fun e he => by simpa [gradedRow] using qG_210ok e he) (by decide +kernel)
def qP_212 : List (ℕ × ℕ) := []
lemma qP_212ok : ∀ e ∈ qP_212, Imp [] e.1 e.2 := P5ok
def qPG_212 : List (ℕ × ℕ) := []
lemma qPG_212ok : ∀ e ∈ qPG_212, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_212 : Imp [] 212 5 := imp_okEG1 (e := (212,5)) (Q := qP_212) (Q1 := qPG_212) (by decide +kernel) qP_212ok qPG_212ok
def qG_212 : List (ℕ × ℕ) := []
lemma qG_212ok : ∀ e ∈ qG_212, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_212 : HasGrade 1 (212,5) := checkedGrade (before := qG_212) (e := (212,5)) p_212 (fun e he => by simpa [gradedRow] using qG_212ok e he) (by decide +kernel)
def qP_216 : List (ℕ × ℕ) := []
lemma qP_216ok : ∀ e ∈ qP_216, Imp [] e.1 e.2 := P5ok
def qPG_216 : List (ℕ × ℕ) := []
lemma qPG_216ok : ∀ e ∈ qPG_216, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_216 : Imp [] 216 5 := imp_okEG1 (e := (216,5)) (Q := qP_216) (Q1 := qPG_216) (by decide +kernel) qP_216ok qPG_216ok
def qG_216 : List (ℕ × ℕ) := []
lemma qG_216ok : ∀ e ∈ qG_216, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_216 : HasGrade 1 (216,5) := checkedGrade (before := qG_216) (e := (216,5)) p_216 (fun e he => by simpa [gradedRow] using qG_216ok e he) (by decide +kernel)
def qP_225 : List (ℕ × ℕ) := []
lemma qP_225ok : ∀ e ∈ qP_225, Imp [] e.1 e.2 := P5ok
def qPG_225 : List (ℕ × ℕ) := []
lemma qPG_225ok : ∀ e ∈ qPG_225, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_225 : Imp [] 225 4 := imp_okEG1 (e := (225,4)) (Q := qP_225) (Q1 := qPG_225) (by decide +kernel) qP_225ok qPG_225ok
def qG_225 : List (ℕ × ℕ) := []
lemma qG_225ok : ∀ e ∈ qG_225, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_225 : HasGrade 1 (225,4) := checkedGrade (before := qG_225) (e := (225,4)) p_225 (fun e he => by simpa [gradedRow] using qG_225ok e he) (by decide +kernel)
def qP_226 : List (ℕ × ℕ) := []
lemma qP_226ok : ∀ e ∈ qP_226, Imp [] e.1 e.2 := P5ok
def qPG_226 : List (ℕ × ℕ) := []
lemma qPG_226ok : ∀ e ∈ qPG_226, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_226 : Imp [] 226 4 := imp_okEG1 (e := (226,4)) (Q := qP_226) (Q1 := qPG_226) (by decide +kernel) qP_226ok qPG_226ok
def qG_226 : List (ℕ × ℕ) := []
lemma qG_226ok : ∀ e ∈ qG_226, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_226 : HasGrade 1 (226,4) := checkedGrade (before := qG_226) (e := (226,4)) p_226 (fun e he => by simpa [gradedRow] using qG_226ok e he) (by decide +kernel)
def qP_228 : List (ℕ × ℕ) := []
lemma qP_228ok : ∀ e ∈ qP_228, Imp [] e.1 e.2 := P5ok
def qPG_228 : List (ℕ × ℕ) := []
lemma qPG_228ok : ∀ e ∈ qPG_228, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_228 : Imp [] 228 4 := imp_okEG1 (e := (228,4)) (Q := qP_228) (Q1 := qPG_228) (by decide +kernel) qP_228ok qPG_228ok
def qG_228 : List (ℕ × ℕ) := []
lemma qG_228ok : ∀ e ∈ qG_228, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_228 : HasGrade 1 (228,4) := checkedGrade (before := qG_228) (e := (228,4)) p_228 (fun e he => by simpa [gradedRow] using qG_228ok e he) (by decide +kernel)
def qP_232 : List (ℕ × ℕ) := []
lemma qP_232ok : ∀ e ∈ qP_232, Imp [] e.1 e.2 := P5ok
def qPG_232 : List (ℕ × ℕ) := []
lemma qPG_232ok : ∀ e ∈ qPG_232, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_232 : Imp [] 232 5 := imp_okEG1 (e := (232,5)) (Q := qP_232) (Q1 := qPG_232) (by decide +kernel) qP_232ok qPG_232ok
def qG_232 : List (ℕ × ℕ) := []
lemma qG_232ok : ∀ e ∈ qG_232, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_232 : HasGrade 1 (232,5) := checkedGrade (before := qG_232) (e := (232,5)) p_232 (fun e he => by simpa [gradedRow] using qG_232ok e he) (by decide +kernel)
def qP_7 : List (ℕ × ℕ) := [(15,5),(23,5),(39,5),(71,5)]
lemma qP_7ok : ∀ e ∈ qP_7, Imp [] e.1 e.2 := cF p_15 <| cF p_23 <| cF p_39 <| cF p_71 <| P5ok
def qPG_7 : List (ℕ × ℕ) := [(15,5),(23,5),(39,5),(71,5)]
lemma qPG_7ok : ∀ e ∈ qPG_7, HasGrade 1 e := cG g_15 <| cG g_23 <| cG g_39 <| cG g_71 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_7 : Imp [] 7 8 := imp_okEG1 (e := (7,8)) (Q := qP_7) (Q1 := qPG_7) (by decide +kernel) qP_7ok qPG_7ok
def qG_7 : List (ℕ × ℕ) := [(15,5),(23,5),(39,5),(71,5)]
lemma qG_7ok : ∀ e ∈ qG_7, HasGrade 1 e := cG g_15 <| cG g_23 <| cG g_39 <| cG g_71 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_7 : HasGrade 1 (7,8) := checkedGrade (before := qG_7) (e := (7,8)) p_7 (fun e he => by simpa [gradedRow] using qG_7ok e he) (by decide +kernel)
def qP_11 : List (ℕ × ℕ) := [(43,7)]
lemma qP_11ok : ∀ e ∈ qP_11, Imp [] e.1 e.2 := cF p_43 <| P5ok
def qPG_11 : List (ℕ × ℕ) := [(43,7)]
lemma qPG_11ok : ∀ e ∈ qPG_11, HasGrade 1 e := cG g_43 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_11 : Imp [] 11 8 := imp_okEG1 (e := (11,8)) (Q := qP_11) (Q1 := qPG_11) (by decide +kernel) qP_11ok qPG_11ok
def qG_11 : List (ℕ × ℕ) := [(43,7)]
lemma qG_11ok : ∀ e ∈ qG_11, HasGrade 1 e := cG g_43 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_11 : HasGrade 1 (11,8) := checkedGrade (before := qG_11) (e := (11,8)) p_11 (fun e he => by simpa [gradedRow] using qG_11ok e he) (by decide +kernel)
def qP_13 : List (ℕ × ℕ) := [(45,7)]
lemma qP_13ok : ∀ e ∈ qP_13, Imp [] e.1 e.2 := cF p_45 <| P5ok
def qPG_13 : List (ℕ × ℕ) := [(45,7)]
lemma qPG_13ok : ∀ e ∈ qPG_13, HasGrade 1 e := cG g_45 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_13 : Imp [] 13 8 := imp_okEG1 (e := (13,8)) (Q := qP_13) (Q1 := qPG_13) (by decide +kernel) qP_13ok qPG_13ok
def qG_13 : List (ℕ × ℕ) := [(45,7)]
lemma qG_13ok : ∀ e ∈ qG_13, HasGrade 1 e := cG g_45 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_13 : HasGrade 1 (13,8) := checkedGrade (before := qG_13) (e := (13,8)) p_13 (fun e he => by simpa [gradedRow] using qG_13ok e he) (by decide +kernel)
def qP_14 : List (ℕ × ℕ) := [(46,7)]
lemma qP_14ok : ∀ e ∈ qP_14, Imp [] e.1 e.2 := cF p_46 <| P5ok
def qPG_14 : List (ℕ × ℕ) := [(46,7)]
lemma qPG_14ok : ∀ e ∈ qPG_14, HasGrade 1 e := cG g_46 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_14 : Imp [] 14 8 := imp_okEG1 (e := (14,8)) (Q := qP_14) (Q1 := qPG_14) (by decide +kernel) qP_14ok qPG_14ok
def qG_14 : List (ℕ × ℕ) := [(46,7)]
lemma qG_14ok : ∀ e ∈ qG_14, HasGrade 1 e := cG g_46 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_14 : HasGrade 1 (14,8) := checkedGrade (before := qG_14) (e := (14,8)) p_14 (fun e he => by simpa [gradedRow] using qG_14ok e he) (by decide +kernel)
def qP_19 : List (ℕ × ℕ) := [(23,5),(27,5),(51,5),(83,5)]
lemma qP_19ok : ∀ e ∈ qP_19, Imp [] e.1 e.2 := cF p_23 <| cF p_27 <| cF p_51 <| cF p_83 <| P5ok
def qPG_19 : List (ℕ × ℕ) := [(23,5)]
lemma qPG_19ok : ∀ e ∈ qPG_19, HasGrade 1 e := cG g_23 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_19 : Imp [] 19 7 := imp_okEG1 (e := (19,7)) (Q := qP_19) (Q1 := qPG_19) (by decide +kernel) qP_19ok qPG_19ok
def qG_19 : List (ℕ × ℕ) := [(23,5),(27,5),(51,5),(83,5)]
lemma qG_19ok : ∀ e ∈ qG_19, HasGrade 1 e := cG g_23 <| cG g_27 <| cG g_51 <| cG g_83 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_19 : HasGrade 1 (19,7) := checkedGrade (before := qG_19) (e := (19,7)) p_19 (fun e he => by simpa [gradedRow] using qG_19ok e he) (by decide +kernel)
def qP_21 : List (ℕ × ℕ) := [(85,7)]
lemma qP_21ok : ∀ e ∈ qP_21, Imp [] e.1 e.2 := cF p_85 <| P5ok
def qPG_21 : List (ℕ × ℕ) := [(85,7)]
lemma qPG_21ok : ∀ e ∈ qPG_21, HasGrade 1 e := cG g_85 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_21 : Imp [] 21 8 := imp_okEG1 (e := (21,8)) (Q := qP_21) (Q1 := qPG_21) (by decide +kernel) qP_21ok qPG_21ok
def qG_21 : List (ℕ × ℕ) := [(85,7)]
lemma qG_21ok : ∀ e ∈ qG_21, HasGrade 1 e := cG g_85 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_21 : HasGrade 1 (21,8) := checkedGrade (before := qG_21) (e := (21,8)) p_21 (fun e he => by simpa [gradedRow] using qG_21ok e he) (by decide +kernel)
def qP_22 : List (ℕ × ℕ) := [(23,5),(30,5),(54,5),(86,5)]
lemma qP_22ok : ∀ e ∈ qP_22, Imp [] e.1 e.2 := cF p_23 <| cF p_30 <| cF p_54 <| cF p_86 <| P5ok
def qPG_22 : List (ℕ × ℕ) := [(23,5)]
lemma qPG_22ok : ∀ e ∈ qPG_22, HasGrade 1 e := cG g_23 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_22 : Imp [] 22 7 := imp_okEG1 (e := (22,7)) (Q := qP_22) (Q1 := qPG_22) (by decide +kernel) qP_22ok qPG_22ok
def qG_22 : List (ℕ × ℕ) := [(23,5),(30,5),(54,5),(86,5)]
lemma qG_22ok : ∀ e ∈ qG_22, HasGrade 1 e := cG g_23 <| cG g_30 <| cG g_54 <| cG g_86 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_22 : HasGrade 1 (22,7) := checkedGrade (before := qG_22) (e := (22,7)) p_22 (fun e he => by simpa [gradedRow] using qG_22ok e he) (by decide +kernel)
def qP_25 : List (ℕ × ℕ) := [(27,5)]
lemma qP_25ok : ∀ e ∈ qP_25, Imp [] e.1 e.2 := cF p_27 <| P5ok
def qPG_25 : List (ℕ × ℕ) := [(27,5)]
lemma qPG_25ok : ∀ e ∈ qPG_25, HasGrade 1 e := cG g_27 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_25 : Imp [] 25 6 := imp_okEG1 (e := (25,6)) (Q := qP_25) (Q1 := qPG_25) (by decide +kernel) qP_25ok qPG_25ok
def qG_25 : List (ℕ × ℕ) := [(27,5)]
lemma qG_25ok : ∀ e ∈ qG_25, HasGrade 1 e := cG g_27 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_25 : HasGrade 1 (25,6) := checkedGrade (before := qG_25) (e := (25,6)) p_25 (fun e he => by simpa [gradedRow] using qG_25ok e he) (by decide +kernel)
def qP_26 : List (ℕ × ℕ) := [(58,7)]
lemma qP_26ok : ∀ e ∈ qP_26, Imp [] e.1 e.2 := cF p_58 <| P5ok
def qPG_26 : List (ℕ × ℕ) := [(58,7)]
lemma qPG_26ok : ∀ e ∈ qPG_26, HasGrade 1 e := cG g_58 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_26 : Imp [] 26 8 := imp_okEG1 (e := (26,8)) (Q := qP_26) (Q1 := qPG_26) (by decide +kernel) qP_26ok qPG_26ok
def qG_26 : List (ℕ × ℕ) := [(58,7)]
lemma qG_26ok : ∀ e ∈ qG_26, HasGrade 1 e := cG g_58 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_26 : HasGrade 1 (26,8) := checkedGrade (before := qG_26) (e := (26,8)) p_26 (fun e he => by simpa [gradedRow] using qG_26ok e he) (by decide +kernel)
def qP_28 : List (ℕ × ℕ) := [(29,5)]
lemma qP_28ok : ∀ e ∈ qP_28, Imp [] e.1 e.2 := cF p_29 <| P5ok
def qPG_28 : List (ℕ × ℕ) := [(29,5)]
lemma qPG_28ok : ∀ e ∈ qPG_28, HasGrade 1 e := cG g_29 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_28 : Imp [] 28 6 := imp_okEG1 (e := (28,6)) (Q := qP_28) (Q1 := qPG_28) (by decide +kernel) qP_28ok qPG_28ok
def qG_28 : List (ℕ × ℕ) := [(29,5)]
lemma qG_28ok : ∀ e ∈ qG_28, HasGrade 1 e := cG g_29 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_28 : HasGrade 1 (28,6) := checkedGrade (before := qG_28) (e := (28,6)) p_28 (fun e he => by simpa [gradedRow] using qG_28ok e he) (by decide +kernel)
def qP_35 : List (ℕ × ℕ) := [(43,7)]
lemma qP_35ok : ∀ e ∈ qP_35, Imp [] e.1 e.2 := cF p_43 <| P5ok
def qPG_35 : List (ℕ × ℕ) := [(43,7)]
lemma qPG_35ok : ∀ e ∈ qPG_35, HasGrade 1 e := cG g_43 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_35 : Imp [] 35 8 := imp_okEG1 (e := (35,8)) (Q := qP_35) (Q1 := qPG_35) (by decide +kernel) qP_35ok qPG_35ok
def qG_35 : List (ℕ × ℕ) := [(43,7)]
lemma qG_35ok : ∀ e ∈ qG_35, HasGrade 1 e := cG g_43 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_35 : HasGrade 1 (35,8) := checkedGrade (before := qG_35) (e := (35,8)) p_35 (fun e he => by simpa [gradedRow] using qG_35ok e he) (by decide +kernel)
def qP_37 : List (ℕ × ℕ) := [(45,7)]
lemma qP_37ok : ∀ e ∈ qP_37, Imp [] e.1 e.2 := cF p_45 <| P5ok
def qPG_37 : List (ℕ × ℕ) := [(45,7)]
lemma qPG_37ok : ∀ e ∈ qPG_37, HasGrade 1 e := cG g_45 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_37 : Imp [] 37 8 := imp_okEG1 (e := (37,8)) (Q := qP_37) (Q1 := qPG_37) (by decide +kernel) qP_37ok qPG_37ok
def qG_37 : List (ℕ × ℕ) := [(45,7)]
lemma qG_37ok : ∀ e ∈ qG_37, HasGrade 1 e := cG g_45 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_37 : HasGrade 1 (37,8) := checkedGrade (before := qG_37) (e := (37,8)) p_37 (fun e he => by simpa [gradedRow] using qG_37ok e he) (by decide +kernel)
def qP_38 : List (ℕ × ℕ) := [(46,7)]
lemma qP_38ok : ∀ e ∈ qP_38, Imp [] e.1 e.2 := cF p_46 <| P5ok
def qPG_38 : List (ℕ × ℕ) := [(46,7)]
lemma qPG_38ok : ∀ e ∈ qPG_38, HasGrade 1 e := cG g_46 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_38 : Imp [] 38 8 := imp_okEG1 (e := (38,8)) (Q := qP_38) (Q1 := qPG_38) (by decide +kernel) qP_38ok qPG_38ok
def qG_38 : List (ℕ × ℕ) := [(46,7)]
lemma qG_38ok : ∀ e ∈ qG_38, HasGrade 1 e := cG g_46 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_38 : HasGrade 1 (38,8) := checkedGrade (before := qG_38) (e := (38,8)) p_38 (fun e he => by simpa [gradedRow] using qG_38ok e he) (by decide +kernel)
def qP_41 : List (ℕ × ℕ) := [(43,7)]
lemma qP_41ok : ∀ e ∈ qP_41, Imp [] e.1 e.2 := cF p_43 <| P5ok
def qPG_41 : List (ℕ × ℕ) := [(43,7)]
lemma qPG_41ok : ∀ e ∈ qPG_41, HasGrade 1 e := cG g_43 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_41 : Imp [] 41 8 := imp_okEG1 (e := (41,8)) (Q := qP_41) (Q1 := qPG_41) (by decide +kernel) qP_41ok qPG_41ok
def qG_41 : List (ℕ × ℕ) := [(43,7)]
lemma qG_41ok : ∀ e ∈ qG_41, HasGrade 1 e := cG g_43 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_41 : HasGrade 1 (41,8) := checkedGrade (before := qG_41) (e := (41,8)) p_41 (fun e he => by simpa [gradedRow] using qG_41ok e he) (by decide +kernel)
def qP_42 : List (ℕ × ℕ) := [(43,7),(46,7),(58,7),(106,7),(170,7)]
lemma qP_42ok : ∀ e ∈ qP_42, Imp [] e.1 e.2 := cF p_43 <| cF p_46 <| cF p_58 <| cF p_106 <| cF p_170 <| P5ok
def qPG_42 : List (ℕ × ℕ) := [(43,7)]
lemma qPG_42ok : ∀ e ∈ qPG_42, HasGrade 1 e := cG g_43 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_42 : Imp [] 42 9 := imp_okEG1 (e := (42,9)) (Q := qP_42) (Q1 := qPG_42) (by decide +kernel) qP_42ok qPG_42ok
def qG_42 : List (ℕ × ℕ) := [(43,7),(46,7),(58,7),(106,7),(170,7)]
lemma qG_42ok : ∀ e ∈ qG_42, HasGrade 1 e := cG g_43 <| cG g_46 <| cG g_58 <| cG g_106 <| cG g_170 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_42 : HasGrade 1 (42,9) := checkedGrade (before := qG_42) (e := (42,9)) p_42 (fun e he => by simpa [gradedRow] using qG_42ok e he) (by decide +kernel)
def qP_44 : List (ℕ × ℕ) := [(45,7)]
lemma qP_44ok : ∀ e ∈ qP_44, Imp [] e.1 e.2 := cF p_45 <| P5ok
def qPG_44 : List (ℕ × ℕ) := [(45,7)]
lemma qPG_44ok : ∀ e ∈ qPG_44, HasGrade 1 e := cG g_45 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_44 : Imp [] 44 8 := imp_okEG1 (e := (44,8)) (Q := qP_44) (Q1 := qPG_44) (by decide +kernel) qP_44ok qPG_44ok
def qG_44 : List (ℕ × ℕ) := [(45,7)]
lemma qG_44ok : ∀ e ∈ qG_44, HasGrade 1 e := cG g_45 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_44 : HasGrade 1 (44,8) := checkedGrade (before := qG_44) (e := (44,8)) p_44 (fun e he => by simpa [gradedRow] using qG_44ok e he) (by decide +kernel)
def qP_49 : List (ℕ × ℕ) := [(51,5),(53,5),(57,5),(113,5)]
lemma qP_49ok : ∀ e ∈ qP_49, Imp [] e.1 e.2 := cF p_51 <| cF p_53 <| cF p_57 <| cF p_113 <| P5ok
def qPG_49 : List (ℕ × ℕ) := [(51,5)]
lemma qPG_49ok : ∀ e ∈ qPG_49, HasGrade 1 e := cG g_51 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_49 : Imp [] 49 7 := imp_okEG1 (e := (49,7)) (Q := qP_49) (Q1 := qPG_49) (by decide +kernel) qP_49ok qPG_49ok
def qG_49 : List (ℕ × ℕ) := [(51,5),(53,5),(57,5),(113,5)]
lemma qG_49ok : ∀ e ∈ qG_49, HasGrade 1 e := cG g_51 <| cG g_53 <| cG g_57 <| cG g_113 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_49 : HasGrade 1 (49,7) := checkedGrade (before := qG_49) (e := (49,7)) p_49 (fun e he => by simpa [gradedRow] using qG_49ok e he) (by decide +kernel)
def qP_50 : List (ℕ × ℕ) := [(58,7)]
lemma qP_50ok : ∀ e ∈ qP_50, Imp [] e.1 e.2 := cF p_58 <| P5ok
def qPG_50 : List (ℕ × ℕ) := [(58,7)]
lemma qPG_50ok : ∀ e ∈ qPG_50, HasGrade 1 e := cG g_58 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_50 : Imp [] 50 8 := imp_okEG1 (e := (50,8)) (Q := qP_50) (Q1 := qPG_50) (by decide +kernel) qP_50ok qPG_50ok
def qG_50 : List (ℕ × ℕ) := [(58,7)]
lemma qG_50ok : ∀ e ∈ qG_50, HasGrade 1 e := cG g_58 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_50 : HasGrade 1 (50,8) := checkedGrade (before := qG_50) (e := (50,8)) p_50 (fun e he => by simpa [gradedRow] using qG_50ok e he) (by decide +kernel)
def qP_52 : List (ℕ × ℕ) := [(53,5),(54,5),(60,5),(116,5)]
lemma qP_52ok : ∀ e ∈ qP_52, Imp [] e.1 e.2 := cF p_53 <| cF p_54 <| cF p_60 <| cF p_116 <| P5ok
def qPG_52 : List (ℕ × ℕ) := [(53,5)]
lemma qPG_52ok : ∀ e ∈ qPG_52, HasGrade 1 e := cG g_53 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_52 : Imp [] 52 7 := imp_okEG1 (e := (52,7)) (Q := qP_52) (Q1 := qPG_52) (by decide +kernel) qP_52ok qPG_52ok
def qG_52 : List (ℕ × ℕ) := [(53,5),(54,5),(60,5),(116,5)]
lemma qG_52ok : ∀ e ∈ qG_52, HasGrade 1 e := cG g_53 <| cG g_54 <| cG g_60 <| cG g_116 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_52 : HasGrade 1 (52,7) := checkedGrade (before := qG_52) (e := (52,7)) p_52 (fun e he => by simpa [gradedRow] using qG_52ok e he) (by decide +kernel)
def qP_56 : List (ℕ × ℕ) := [(58,7)]
lemma qP_56ok : ∀ e ∈ qP_56, Imp [] e.1 e.2 := cF p_58 <| P5ok
def qPG_56 : List (ℕ × ℕ) := [(58,7)]
lemma qPG_56ok : ∀ e ∈ qPG_56, HasGrade 1 e := cG g_58 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_56 : Imp [] 56 8 := imp_okEG1 (e := (56,8)) (Q := qP_56) (Q1 := qPG_56) (by decide +kernel) qP_56ok qPG_56ok
def qG_56 : List (ℕ × ℕ) := [(58,7)]
lemma qG_56ok : ∀ e ∈ qG_56, HasGrade 1 e := cG g_58 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_56 : HasGrade 1 (56,8) := checkedGrade (before := qG_56) (e := (56,8)) p_56 (fun e he => by simpa [gradedRow] using qG_56ok e he) (by decide +kernel)
def qP_67 : List (ℕ × ℕ) := [(71,5),(75,5),(83,5),(99,5)]
lemma qP_67ok : ∀ e ∈ qP_67, Imp [] e.1 e.2 := cF p_71 <| cF p_75 <| cF p_83 <| cF p_99 <| P5ok
def qPG_67 : List (ℕ × ℕ) := [(71,5)]
lemma qPG_67ok : ∀ e ∈ qPG_67, HasGrade 1 e := cG g_71 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_67 : Imp [] 67 7 := imp_okEG1 (e := (67,7)) (Q := qP_67) (Q1 := qPG_67) (by decide +kernel) qP_67ok qPG_67ok
def qG_67 : List (ℕ × ℕ) := [(71,5),(75,5),(83,5),(99,5)]
lemma qG_67ok : ∀ e ∈ qG_67, HasGrade 1 e := cG g_71 <| cG g_75 <| cG g_83 <| cG g_99 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_67 : HasGrade 1 (67,7) := checkedGrade (before := qG_67) (e := (67,7)) p_67 (fun e he => by simpa [gradedRow] using qG_67ok e he) (by decide +kernel)
def qP_69 : List (ℕ × ℕ) := [(85,7)]
lemma qP_69ok : ∀ e ∈ qP_69, Imp [] e.1 e.2 := cF p_85 <| P5ok
def qPG_69 : List (ℕ × ℕ) := [(85,7)]
lemma qPG_69ok : ∀ e ∈ qPG_69, HasGrade 1 e := cG g_85 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_69 : Imp [] 69 8 := imp_okEG1 (e := (69,8)) (Q := qP_69) (Q1 := qPG_69) (by decide +kernel) qP_69ok qPG_69ok
def qG_69 : List (ℕ × ℕ) := [(85,7)]
lemma qG_69ok : ∀ e ∈ qG_69, HasGrade 1 e := cG g_85 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_69 : HasGrade 1 (69,8) := checkedGrade (before := qG_69) (e := (69,8)) p_69 (fun e he => by simpa [gradedRow] using qG_69ok e he) (by decide +kernel)
def qP_70 : List (ℕ × ℕ) := [(71,5),(78,5),(86,5),(102,5)]
lemma qP_70ok : ∀ e ∈ qP_70, Imp [] e.1 e.2 := cF p_71 <| cF p_78 <| cF p_86 <| cF p_102 <| P5ok
def qPG_70 : List (ℕ × ℕ) := [(71,5)]
lemma qPG_70ok : ∀ e ∈ qPG_70, HasGrade 1 e := cG g_71 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_70 : Imp [] 70 7 := imp_okEG1 (e := (70,7)) (Q := qP_70) (Q1 := qPG_70) (by decide +kernel) qP_70ok qPG_70ok
def qG_70 : List (ℕ × ℕ) := [(71,5),(78,5),(86,5),(102,5)]
lemma qG_70ok : ∀ e ∈ qG_70, HasGrade 1 e := cG g_71 <| cG g_78 <| cG g_86 <| cG g_102 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_70 : HasGrade 1 (70,7) := checkedGrade (before := qG_70) (e := (70,7)) p_70 (fun e he => by simpa [gradedRow] using qG_70ok e he) (by decide +kernel)
def qP_73 : List (ℕ × ℕ) := [(75,5)]
lemma qP_73ok : ∀ e ∈ qP_73, Imp [] e.1 e.2 := cF p_75 <| P5ok
def qPG_73 : List (ℕ × ℕ) := [(75,5)]
lemma qPG_73ok : ∀ e ∈ qPG_73, HasGrade 1 e := cG g_75 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_73 : Imp [] 73 6 := imp_okEG1 (e := (73,6)) (Q := qP_73) (Q1 := qPG_73) (by decide +kernel) qP_73ok qPG_73ok
def qG_73 : List (ℕ × ℕ) := [(75,5)]
lemma qG_73ok : ∀ e ∈ qG_73, HasGrade 1 e := cG g_75 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_73 : HasGrade 1 (73,6) := checkedGrade (before := qG_73) (e := (73,6)) p_73 (fun e he => by simpa [gradedRow] using qG_73ok e he) (by decide +kernel)
def qP_74 : List (ℕ × ℕ) := [(90,7)]
lemma qP_74ok : ∀ e ∈ qP_74, Imp [] e.1 e.2 := cF p_90 <| P5ok
def qPG_74 : List (ℕ × ℕ) := [(90,7)]
lemma qPG_74ok : ∀ e ∈ qPG_74, HasGrade 1 e := cG g_90 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_74 : Imp [] 74 8 := imp_okEG1 (e := (74,8)) (Q := qP_74) (Q1 := qPG_74) (by decide +kernel) qP_74ok qPG_74ok
def qG_74 : List (ℕ × ℕ) := [(90,7)]
lemma qG_74ok : ∀ e ∈ qG_74, HasGrade 1 e := cG g_90 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_74 : HasGrade 1 (74,8) := checkedGrade (before := qG_74) (e := (74,8)) p_74 (fun e he => by simpa [gradedRow] using qG_74ok e he) (by decide +kernel)
def qP_76 : List (ℕ × ℕ) := [(77,5)]
lemma qP_76ok : ∀ e ∈ qP_76, Imp [] e.1 e.2 := cF p_77 <| P5ok
def qPG_76 : List (ℕ × ℕ) := [(77,5)]
lemma qPG_76ok : ∀ e ∈ qPG_76, HasGrade 1 e := cG g_77 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_76 : Imp [] 76 6 := imp_okEG1 (e := (76,6)) (Q := qP_76) (Q1 := qPG_76) (by decide +kernel) qP_76ok qPG_76ok
def qG_76 : List (ℕ × ℕ) := [(77,5)]
lemma qG_76ok : ∀ e ∈ qG_76, HasGrade 1 e := cG g_77 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_76 : HasGrade 1 (76,6) := checkedGrade (before := qG_76) (e := (76,6)) p_76 (fun e he => by simpa [gradedRow] using qG_76ok e he) (by decide +kernel)
def qP_81 : List (ℕ × ℕ) := [(85,7)]
lemma qP_81ok : ∀ e ∈ qP_81, Imp [] e.1 e.2 := cF p_85 <| P5ok
def qPG_81 : List (ℕ × ℕ) := [(85,7)]
lemma qPG_81ok : ∀ e ∈ qPG_81, HasGrade 1 e := cG g_85 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_81 : Imp [] 81 8 := imp_okEG1 (e := (81,8)) (Q := qP_81) (Q1 := qPG_81) (by decide +kernel) qP_81ok qPG_81ok
def qG_81 : List (ℕ × ℕ) := [(85,7)]
lemma qG_81ok : ∀ e ∈ qG_81, HasGrade 1 e := cG g_85 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_81 : HasGrade 1 (81,8) := checkedGrade (before := qG_81) (e := (81,8)) p_81 (fun e he => by simpa [gradedRow] using qG_81ok e he) (by decide +kernel)
def qP_82 : List (ℕ × ℕ) := [(90,7)]
lemma qP_82ok : ∀ e ∈ qP_82, Imp [] e.1 e.2 := cF p_90 <| P5ok
def qPG_82 : List (ℕ × ℕ) := [(90,7)]
lemma qPG_82ok : ∀ e ∈ qPG_82, HasGrade 1 e := cG g_90 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_82 : Imp [] 82 8 := imp_okEG1 (e := (82,8)) (Q := qP_82) (Q1 := qPG_82) (by decide +kernel) qP_82ok qPG_82ok
def qG_82 : List (ℕ × ℕ) := [(90,7)]
lemma qG_82ok : ∀ e ∈ qG_82, HasGrade 1 e := cG g_90 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_82 : HasGrade 1 (82,8) := checkedGrade (before := qG_82) (e := (82,8)) p_82 (fun e he => by simpa [gradedRow] using qG_82ok e he) (by decide +kernel)
def qP_84 : List (ℕ × ℕ) := [(85,7)]
lemma qP_84ok : ∀ e ∈ qP_84, Imp [] e.1 e.2 := cF p_85 <| P5ok
def qPG_84 : List (ℕ × ℕ) := [(85,7)]
lemma qPG_84ok : ∀ e ∈ qPG_84, HasGrade 1 e := cG g_85 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_84 : Imp [] 84 8 := imp_okEG1 (e := (84,8)) (Q := qP_84) (Q1 := qPG_84) (by decide +kernel) qP_84ok qPG_84ok
def qG_84 : List (ℕ × ℕ) := [(85,7)]
lemma qG_84ok : ∀ e ∈ qG_84, HasGrade 1 e := cG g_85 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_84 : HasGrade 1 (84,8) := checkedGrade (before := qG_84) (e := (84,8)) p_84 (fun e he => by simpa [gradedRow] using qG_84ok e he) (by decide +kernel)
def qP_88 : List (ℕ × ℕ) := [(90,7)]
lemma qP_88ok : ∀ e ∈ qP_88, Imp [] e.1 e.2 := cF p_90 <| P5ok
def qPG_88 : List (ℕ × ℕ) := [(90,7)]
lemma qPG_88ok : ∀ e ∈ qPG_88, HasGrade 1 e := cG g_90 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_88 : Imp [] 88 8 := imp_okEG1 (e := (88,8)) (Q := qP_88) (Q1 := qPG_88) (by decide +kernel) qP_88ok qPG_88ok
def qG_88 : List (ℕ × ℕ) := [(90,7)]
lemma qG_88ok : ∀ e ∈ qG_88, HasGrade 1 e := cG g_90 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_88 : HasGrade 1 (88,8) := checkedGrade (before := qG_88) (e := (88,8)) p_88 (fun e he => by simpa [gradedRow] using qG_88ok e he) (by decide +kernel)
def qP_97 : List (ℕ × ℕ) := [(99,5),(101,5),(105,5),(113,5)]
lemma qP_97ok : ∀ e ∈ qP_97, Imp [] e.1 e.2 := cF p_99 <| cF p_101 <| cF p_105 <| cF p_113 <| P5ok
def qPG_97 : List (ℕ × ℕ) := [(99,5)]
lemma qPG_97ok : ∀ e ∈ qPG_97, HasGrade 1 e := cG g_99 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_97 : Imp [] 97 7 := imp_okEG1 (e := (97,7)) (Q := qP_97) (Q1 := qPG_97) (by decide +kernel) qP_97ok qPG_97ok
def qG_97 : List (ℕ × ℕ) := [(99,5),(101,5),(105,5),(113,5)]
lemma qG_97ok : ∀ e ∈ qG_97, HasGrade 1 e := cG g_99 <| cG g_101 <| cG g_105 <| cG g_113 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_97 : HasGrade 1 (97,7) := checkedGrade (before := qG_97) (e := (97,7)) p_97 (fun e he => by simpa [gradedRow] using qG_97ok e he) (by decide +kernel)
def qP_98 : List (ℕ × ℕ) := [(106,7)]
lemma qP_98ok : ∀ e ∈ qP_98, Imp [] e.1 e.2 := cF p_106 <| P5ok
def qPG_98 : List (ℕ × ℕ) := [(106,7)]
lemma qPG_98ok : ∀ e ∈ qPG_98, HasGrade 1 e := cG g_106 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_98 : Imp [] 98 8 := imp_okEG1 (e := (98,8)) (Q := qP_98) (Q1 := qPG_98) (by decide +kernel) qP_98ok qPG_98ok
def qG_98 : List (ℕ × ℕ) := [(106,7)]
lemma qG_98ok : ∀ e ∈ qG_98, HasGrade 1 e := cG g_106 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_98 : HasGrade 1 (98,8) := checkedGrade (before := qG_98) (e := (98,8)) p_98 (fun e he => by simpa [gradedRow] using qG_98ok e he) (by decide +kernel)
def qP_100 : List (ℕ × ℕ) := [(101,5),(102,5),(108,5),(116,5)]
lemma qP_100ok : ∀ e ∈ qP_100, Imp [] e.1 e.2 := cF p_101 <| cF p_102 <| cF p_108 <| cF p_116 <| P5ok
def qPG_100 : List (ℕ × ℕ) := [(101,5)]
lemma qPG_100ok : ∀ e ∈ qPG_100, HasGrade 1 e := cG g_101 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_100 : Imp [] 100 7 := imp_okEG1 (e := (100,7)) (Q := qP_100) (Q1 := qPG_100) (by decide +kernel) qP_100ok qPG_100ok
def qG_100 : List (ℕ × ℕ) := [(101,5),(102,5),(108,5),(116,5)]
lemma qG_100ok : ∀ e ∈ qG_100, HasGrade 1 e := cG g_101 <| cG g_102 <| cG g_108 <| cG g_116 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_100 : HasGrade 1 (100,7) := checkedGrade (before := qG_100) (e := (100,7)) p_100 (fun e he => by simpa [gradedRow] using qG_100ok e he) (by decide +kernel)
def qP_104 : List (ℕ × ℕ) := [(106,7)]
lemma qP_104ok : ∀ e ∈ qP_104, Imp [] e.1 e.2 := cF p_106 <| P5ok
def qPG_104 : List (ℕ × ℕ) := [(106,7)]
lemma qPG_104ok : ∀ e ∈ qPG_104, HasGrade 1 e := cG g_106 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_104 : Imp [] 104 8 := imp_okEG1 (e := (104,8)) (Q := qP_104) (Q1 := qPG_104) (by decide +kernel) qP_104ok qPG_104ok
def qG_104 : List (ℕ × ℕ) := [(106,7)]
lemma qG_104ok : ∀ e ∈ qG_104, HasGrade 1 e := cG g_106 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_104 : HasGrade 1 (104,8) := checkedGrade (before := qG_104) (e := (104,8)) p_104 (fun e he => by simpa [gradedRow] using qG_104ok e he) (by decide +kernel)
def qP_112 : List (ℕ × ℕ) := [(113,5),(114,5),(116,5),(120,5)]
lemma qP_112ok : ∀ e ∈ qP_112, Imp [] e.1 e.2 := cF p_113 <| cF p_114 <| cF p_116 <| cF p_120 <| P5ok
def qPG_112 : List (ℕ × ℕ) := [(113,5),(114,5),(116,5),(120,5)]
lemma qPG_112ok : ∀ e ∈ qPG_112, HasGrade 1 e := cG g_113 <| cG g_114 <| cG g_116 <| cG g_120 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_112 : Imp [] 112 8 := imp_okEG1 (e := (112,8)) (Q := qP_112) (Q1 := qPG_112) (by decide +kernel) qP_112ok qPG_112ok
def qG_112 : List (ℕ × ℕ) := [(113,5),(114,5),(116,5),(120,5)]
lemma qG_112ok : ∀ e ∈ qG_112, HasGrade 1 e := cG g_113 <| cG g_114 <| cG g_116 <| cG g_120 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_112 : HasGrade 1 (112,8) := checkedGrade (before := qG_112) (e := (112,8)) p_112 (fun e he => by simpa [gradedRow] using qG_112ok e he) (by decide +kernel)
def qP_131 : List (ℕ × ℕ) := [(139,5),(147,4),(163,4),(195,4)]
lemma qP_131ok : ∀ e ∈ qP_131, Imp [] e.1 e.2 := cF p_139 <| cF p_147 <| cF p_163 <| cF p_195 <| P5ok
def qPG_131 : List (ℕ × ℕ) := [(139,5)]
lemma qPG_131ok : ∀ e ∈ qPG_131, HasGrade 1 e := cG g_139 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_131 : Imp [] 131 7 := imp_okEG1 (e := (131,7)) (Q := qP_131) (Q1 := qPG_131) (by decide +kernel) qP_131ok qPG_131ok
def qG_131 : List (ℕ × ℕ) := [(139,5),(147,4),(163,4),(195,4)]
lemma qG_131ok : ∀ e ∈ qG_131, HasGrade 1 e := cG g_139 <| cG g_147 <| cG g_163 <| cG g_195 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_131 : HasGrade 1 (131,7) := checkedGrade (before := qG_131) (e := (131,7)) p_131 (fun e he => by simpa [gradedRow] using qG_131ok e he) (by decide +kernel)
def qP_133 : List (ℕ × ℕ) := [(141,5),(149,5),(165,5),(197,5)]
lemma qP_133ok : ∀ e ∈ qP_133, Imp [] e.1 e.2 := cF p_141 <| cF p_149 <| cF p_165 <| cF p_197 <| P5ok
def qPG_133 : List (ℕ × ℕ) := [(141,5),(149,5),(165,5),(197,5)]
lemma qPG_133ok : ∀ e ∈ qPG_133, HasGrade 1 e := cG g_141 <| cG g_149 <| cG g_165 <| cG g_197 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_133 : Imp [] 133 8 := imp_okEG1 (e := (133,8)) (Q := qP_133) (Q1 := qPG_133) (by decide +kernel) qP_133ok qPG_133ok
def qG_133 : List (ℕ × ℕ) := [(141,5),(149,5),(165,5),(197,5)]
lemma qG_133ok : ∀ e ∈ qG_133, HasGrade 1 e := cG g_141 <| cG g_149 <| cG g_165 <| cG g_197 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_133 : HasGrade 1 (133,8) := checkedGrade (before := qG_133) (e := (133,8)) p_133 (fun e he => by simpa [gradedRow] using qG_133ok e he) (by decide +kernel)
def qP_134 : List (ℕ × ℕ) := [(142,5),(150,4),(166,4),(198,4)]
lemma qP_134ok : ∀ e ∈ qP_134, Imp [] e.1 e.2 := cF p_142 <| cF p_150 <| cF p_166 <| cF p_198 <| P5ok
def qPG_134 : List (ℕ × ℕ) := [(142,5)]
lemma qPG_134ok : ∀ e ∈ qPG_134, HasGrade 1 e := cG g_142 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_134 : Imp [] 134 7 := imp_okEG1 (e := (134,7)) (Q := qP_134) (Q1 := qPG_134) (by decide +kernel) qP_134ok qPG_134ok
def qG_134 : List (ℕ × ℕ) := [(142,5),(150,4),(166,4),(198,4)]
lemma qG_134ok : ∀ e ∈ qG_134, HasGrade 1 e := cG g_142 <| cG g_150 <| cG g_166 <| cG g_198 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_134 : HasGrade 1 (134,7) := checkedGrade (before := qG_134) (e := (134,7)) p_134 (fun e he => by simpa [gradedRow] using qG_134ok e he) (by decide +kernel)
def qP_137 : List (ℕ × ℕ) := [(139,5)]
lemma qP_137ok : ∀ e ∈ qP_137, Imp [] e.1 e.2 := cF p_139 <| P5ok
def qPG_137 : List (ℕ × ℕ) := [(139,5)]
lemma qPG_137ok : ∀ e ∈ qPG_137, HasGrade 1 e := cG g_139 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_137 : Imp [] 137 6 := imp_okEG1 (e := (137,6)) (Q := qP_137) (Q1 := qPG_137) (by decide +kernel) qP_137ok qPG_137ok
def qG_137 : List (ℕ × ℕ) := [(139,5)]
lemma qG_137ok : ∀ e ∈ qG_137, HasGrade 1 e := cG g_139 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_137 : HasGrade 1 (137,6) := checkedGrade (before := qG_137) (e := (137,6)) p_137 (fun e he => by simpa [gradedRow] using qG_137ok e he) (by decide +kernel)
def qP_138 : List (ℕ × ℕ) := [(170,7)]
lemma qP_138ok : ∀ e ∈ qP_138, Imp [] e.1 e.2 := cF p_170 <| P5ok
def qPG_138 : List (ℕ × ℕ) := [(170,7)]
lemma qPG_138ok : ∀ e ∈ qPG_138, HasGrade 1 e := cG g_170 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_138 : Imp [] 138 8 := imp_okEG1 (e := (138,8)) (Q := qP_138) (Q1 := qPG_138) (by decide +kernel) qP_138ok qPG_138ok
def qG_138 : List (ℕ × ℕ) := [(170,7)]
lemma qG_138ok : ∀ e ∈ qG_138, HasGrade 1 e := cG g_170 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_138 : HasGrade 1 (138,8) := checkedGrade (before := qG_138) (e := (138,8)) p_138 (fun e he => by simpa [gradedRow] using qG_138ok e he) (by decide +kernel)
def qP_140 : List (ℕ × ℕ) := [(141,5)]
lemma qP_140ok : ∀ e ∈ qP_140, Imp [] e.1 e.2 := cF p_141 <| P5ok
def qPG_140 : List (ℕ × ℕ) := [(141,5)]
lemma qPG_140ok : ∀ e ∈ qPG_140, HasGrade 1 e := cG g_141 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_140 : Imp [] 140 6 := imp_okEG1 (e := (140,6)) (Q := qP_140) (Q1 := qPG_140) (by decide +kernel) qP_140ok qPG_140ok
def qG_140 : List (ℕ × ℕ) := [(141,5)]
lemma qG_140ok : ∀ e ∈ qG_140, HasGrade 1 e := cG g_141 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_140 : HasGrade 1 (140,6) := checkedGrade (before := qG_140) (e := (140,6)) p_140 (fun e he => by simpa [gradedRow] using qG_140ok e he) (by decide +kernel)
def qP_145 : List (ℕ × ℕ) := [(149,5)]
lemma qP_145ok : ∀ e ∈ qP_145, Imp [] e.1 e.2 := cF p_149 <| P5ok
def qPG_145 : List (ℕ × ℕ) := [(149,5)]
lemma qPG_145ok : ∀ e ∈ qPG_145, HasGrade 1 e := cG g_149 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_145 : Imp [] 145 6 := imp_okEG1 (e := (145,6)) (Q := qP_145) (Q1 := qPG_145) (by decide +kernel) qP_145ok qPG_145ok
def qG_145 : List (ℕ × ℕ) := [(149,5)]
lemma qG_145ok : ∀ e ∈ qG_145, HasGrade 1 e := cG g_149 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_145 : HasGrade 1 (145,6) := checkedGrade (before := qG_145) (e := (145,6)) p_145 (fun e he => by simpa [gradedRow] using qG_145ok e he) (by decide +kernel)
def qP_146 : List (ℕ × ℕ) := [(154,5),(210,5),(147,4),(150,4)]
lemma qP_146ok : ∀ e ∈ qP_146, Imp [] e.1 e.2 := cF p_154 <| cF p_210 <| cF p_147 <| cF p_150 <| P5ok
def qPG_146 : List (ℕ × ℕ) := [(154,5)]
lemma qPG_146ok : ∀ e ∈ qPG_146, HasGrade 1 e := cG g_154 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_146 : Imp [] 146 7 := imp_okEG1 (e := (146,7)) (Q := qP_146) (Q1 := qPG_146) (by decide +kernel) qP_146ok qPG_146ok
def qG_146 : List (ℕ × ℕ) := [(154,5),(210,5),(147,4),(150,4)]
lemma qG_146ok : ∀ e ∈ qG_146, HasGrade 1 e := cG g_154 <| cG g_210 <| cG g_147 <| cG g_150 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_146 : HasGrade 1 (146,7) := checkedGrade (before := qG_146) (e := (146,7)) p_146 (fun e he => by simpa [gradedRow] using qG_146ok e he) (by decide +kernel)
def qP_148 : List (ℕ × ℕ) := [(149,5)]
lemma qP_148ok : ∀ e ∈ qP_148, Imp [] e.1 e.2 := cF p_149 <| P5ok
def qPG_148 : List (ℕ × ℕ) := [(149,5)]
lemma qPG_148ok : ∀ e ∈ qPG_148, HasGrade 1 e := cG g_149 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_148 : Imp [] 148 6 := imp_okEG1 (e := (148,6)) (Q := qP_148) (Q1 := qPG_148) (by decide +kernel) qP_148ok qPG_148ok
def qG_148 : List (ℕ × ℕ) := [(149,5)]
lemma qG_148ok : ∀ e ∈ qG_148, HasGrade 1 e := cG g_149 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_148 : HasGrade 1 (148,6) := checkedGrade (before := qG_148) (e := (148,6)) p_148 (fun e he => by simpa [gradedRow] using qG_148ok e he) (by decide +kernel)
def qP_152 : List (ℕ × ℕ) := [(154,5)]
lemma qP_152ok : ∀ e ∈ qP_152, Imp [] e.1 e.2 := cF p_154 <| P5ok
def qPG_152 : List (ℕ × ℕ) := [(154,5)]
lemma qPG_152ok : ∀ e ∈ qPG_152, HasGrade 1 e := cG g_154 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_152 : Imp [] 152 6 := imp_okEG1 (e := (152,6)) (Q := qP_152) (Q1 := qPG_152) (by decide +kernel) qP_152ok qPG_152ok
def qG_152 : List (ℕ × ℕ) := [(154,5)]
lemma qG_152ok : ∀ e ∈ qG_152, HasGrade 1 e := cG g_154 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_152 : HasGrade 1 (152,6) := checkedGrade (before := qG_152) (e := (152,6)) p_152 (fun e he => by simpa [gradedRow] using qG_152ok e he) (by decide +kernel)
def qP_161 : List (ℕ × ℕ) := [(165,5),(169,5),(163,4),(177,4),(225,4)]
lemma qP_161ok : ∀ e ∈ qP_161, Imp [] e.1 e.2 := cF p_165 <| cF p_169 <| cF p_163 <| cF p_177 <| cF p_225 <| P5ok
def qPG_161 : List (ℕ × ℕ) := [(165,5)]
lemma qPG_161ok : ∀ e ∈ qPG_161, HasGrade 1 e := cG g_165 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_161 : Imp [] 161 7 := imp_okEG1 (e := (161,7)) (Q := qP_161) (Q1 := qPG_161) (by decide +kernel) qP_161ok qPG_161ok
def qG_161 : List (ℕ × ℕ) := [(165,5),(169,5),(163,4),(177,4),(225,4)]
lemma qG_161ok : ∀ e ∈ qG_161, HasGrade 1 e := cG g_165 <| cG g_169 <| cG g_163 <| cG g_177 <| cG g_225 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_161 : HasGrade 1 (161,7) := checkedGrade (before := qG_161) (e := (161,7)) p_161 (fun e he => by simpa [gradedRow] using qG_161ok e he) (by decide +kernel)
def qP_162 : List (ℕ × ℕ) := [(170,7)]
lemma qP_162ok : ∀ e ∈ qP_162, Imp [] e.1 e.2 := cF p_170 <| P5ok
def qPG_162 : List (ℕ × ℕ) := []
lemma qPG_162ok : ∀ e ∈ qPG_162, HasGrade 1 e := G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_162 : Imp [] 162 7 := imp_okEG1 (e := (162,7)) (Q := qP_162) (Q1 := qPG_162) (by decide +kernel) qP_162ok qPG_162ok
def qG_162 : List (ℕ × ℕ) := [(170,7),(163,4),(166,4),(178,4),(226,4)]
lemma qG_162ok : ∀ e ∈ qG_162, HasGrade 1 e := cG g_170 <| cG g_163 <| cG g_166 <| cG g_178 <| cG g_226 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_162 : HasGrade 1 (162,7) := checkedGrade (before := qG_162) (e := (162,7)) p_162 (fun e he => by simpa [gradedRow] using qG_162ok e he) (by decide +kernel)
def qP_164 : List (ℕ × ℕ) := [(165,5),(172,5),(166,4),(180,4),(228,4)]
lemma qP_164ok : ∀ e ∈ qP_164, Imp [] e.1 e.2 := cF p_165 <| cF p_172 <| cF p_166 <| cF p_180 <| cF p_228 <| P5ok
def qPG_164 : List (ℕ × ℕ) := [(165,5)]
lemma qPG_164ok : ∀ e ∈ qPG_164, HasGrade 1 e := cG g_165 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_164 : Imp [] 164 7 := imp_okEG1 (e := (164,7)) (Q := qP_164) (Q1 := qPG_164) (by decide +kernel) qP_164ok qPG_164ok
def qG_164 : List (ℕ × ℕ) := [(165,5),(172,5),(166,4),(180,4),(228,4)]
lemma qG_164ok : ∀ e ∈ qG_164, HasGrade 1 e := cG g_165 <| cG g_172 <| cG g_166 <| cG g_180 <| cG g_228 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_164 : HasGrade 1 (164,7) := checkedGrade (before := qG_164) (e := (164,7)) p_164 (fun e he => by simpa [gradedRow] using qG_164ok e he) (by decide +kernel)
def qP_168 : List (ℕ × ℕ) := [(170,7)]
lemma qP_168ok : ∀ e ∈ qP_168, Imp [] e.1 e.2 := cF p_170 <| P5ok
def qPG_168 : List (ℕ × ℕ) := [(170,7)]
lemma qPG_168ok : ∀ e ∈ qPG_168, HasGrade 1 e := cG g_170 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_168 : Imp [] 168 8 := imp_okEG1 (e := (168,8)) (Q := qP_168) (Q1 := qPG_168) (by decide +kernel) qP_168ok qPG_168ok
def qG_168 : List (ℕ × ℕ) := [(170,7)]
lemma qG_168ok : ∀ e ∈ qG_168, HasGrade 1 e := cG g_170 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_168 : HasGrade 1 (168,8) := checkedGrade (before := qG_168) (e := (168,8)) p_168 (fun e he => by simpa [gradedRow] using qG_168ok e he) (by decide +kernel)
def qP_176 : List (ℕ × ℕ) := [(184,5),(177,4),(178,4),(180,4)]
lemma qP_176ok : ∀ e ∈ qP_176, Imp [] e.1 e.2 := cF p_184 <| cF p_177 <| cF p_178 <| cF p_180 <| P5ok
def qPG_176 : List (ℕ × ℕ) := [(184,5)]
lemma qPG_176ok : ∀ e ∈ qPG_176, HasGrade 1 e := cG g_184 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_176 : Imp [] 176 7 := imp_okEG1 (e := (176,7)) (Q := qP_176) (Q1 := qPG_176) (by decide +kernel) qP_176ok qPG_176ok
def qG_176 : List (ℕ × ℕ) := [(184,5),(177,4),(178,4),(180,4)]
lemma qG_176ok : ∀ e ∈ qG_176, HasGrade 1 e := cG g_184 <| cG g_177 <| cG g_178 <| cG g_180 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_176 : HasGrade 1 (176,7) := checkedGrade (before := qG_176) (e := (176,7)) p_176 (fun e he => by simpa [gradedRow] using qG_176ok e he) (by decide +kernel)
def qP_193 : List (ℕ × ℕ) := [(197,5)]
lemma qP_193ok : ∀ e ∈ qP_193, Imp [] e.1 e.2 := cF p_197 <| P5ok
def qPG_193 : List (ℕ × ℕ) := [(197,5)]
lemma qPG_193ok : ∀ e ∈ qPG_193, HasGrade 1 e := cG g_197 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_193 : Imp [] 193 6 := imp_okEG1 (e := (193,6)) (Q := qP_193) (Q1 := qPG_193) (by decide +kernel) qP_193ok qPG_193ok
def qG_193 : List (ℕ × ℕ) := [(197,5)]
lemma qG_193ok : ∀ e ∈ qG_193, HasGrade 1 e := cG g_197 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_193 : HasGrade 1 (193,6) := checkedGrade (before := qG_193) (e := (193,6)) p_193 (fun e he => by simpa [gradedRow] using qG_193ok e he) (by decide +kernel)
def qP_194 : List (ℕ × ℕ) := [(202,5),(210,5),(195,4),(198,4)]
lemma qP_194ok : ∀ e ∈ qP_194, Imp [] e.1 e.2 := cF p_202 <| cF p_210 <| cF p_195 <| cF p_198 <| P5ok
def qPG_194 : List (ℕ × ℕ) := [(202,5)]
lemma qPG_194ok : ∀ e ∈ qPG_194, HasGrade 1 e := cG g_202 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_194 : Imp [] 194 7 := imp_okEG1 (e := (194,7)) (Q := qP_194) (Q1 := qPG_194) (by decide +kernel) qP_194ok qPG_194ok
def qG_194 : List (ℕ × ℕ) := [(202,5),(210,5),(195,4),(198,4)]
lemma qG_194ok : ∀ e ∈ qG_194, HasGrade 1 e := cG g_202 <| cG g_210 <| cG g_195 <| cG g_198 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_194 : HasGrade 1 (194,7) := checkedGrade (before := qG_194) (e := (194,7)) p_194 (fun e he => by simpa [gradedRow] using qG_194ok e he) (by decide +kernel)
def qP_196 : List (ℕ × ℕ) := [(197,5)]
lemma qP_196ok : ∀ e ∈ qP_196, Imp [] e.1 e.2 := cF p_197 <| P5ok
def qPG_196 : List (ℕ × ℕ) := [(197,5)]
lemma qPG_196ok : ∀ e ∈ qPG_196, HasGrade 1 e := cG g_197 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_196 : Imp [] 196 6 := imp_okEG1 (e := (196,6)) (Q := qP_196) (Q1 := qPG_196) (by decide +kernel) qP_196ok qPG_196ok
def qG_196 : List (ℕ × ℕ) := [(197,5)]
lemma qG_196ok : ∀ e ∈ qG_196, HasGrade 1 e := cG g_197 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_196 : HasGrade 1 (196,6) := checkedGrade (before := qG_196) (e := (196,6)) p_196 (fun e he => by simpa [gradedRow] using qG_196ok e he) (by decide +kernel)
def qP_200 : List (ℕ × ℕ) := [(202,5)]
lemma qP_200ok : ∀ e ∈ qP_200, Imp [] e.1 e.2 := cF p_202 <| P5ok
def qPG_200 : List (ℕ × ℕ) := [(202,5)]
lemma qPG_200ok : ∀ e ∈ qPG_200, HasGrade 1 e := cG g_202 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_200 : Imp [] 200 6 := imp_okEG1 (e := (200,6)) (Q := qP_200) (Q1 := qPG_200) (by decide +kernel) qP_200ok qPG_200ok
def qG_200 : List (ℕ × ℕ) := [(202,5)]
lemma qG_200ok : ∀ e ∈ qG_200, HasGrade 1 e := cG g_202 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_200 : HasGrade 1 (200,6) := checkedGrade (before := qG_200) (e := (200,6)) p_200 (fun e he => by simpa [gradedRow] using qG_200ok e he) (by decide +kernel)
def qP_208 : List (ℕ × ℕ) := [(209,5),(210,5),(212,5),(216,5)]
lemma qP_208ok : ∀ e ∈ qP_208, Imp [] e.1 e.2 := cF p_209 <| cF p_210 <| cF p_212 <| cF p_216 <| P5ok
def qPG_208 : List (ℕ × ℕ) := [(209,5),(210,5),(212,5),(216,5)]
lemma qPG_208ok : ∀ e ∈ qPG_208, HasGrade 1 e := cG g_209 <| cG g_210 <| cG g_212 <| cG g_216 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_208 : Imp [] 208 8 := imp_okEG1 (e := (208,8)) (Q := qP_208) (Q1 := qPG_208) (by decide +kernel) qP_208ok qPG_208ok
def qG_208 : List (ℕ × ℕ) := [(209,5),(210,5),(212,5),(216,5)]
lemma qG_208ok : ∀ e ∈ qG_208, HasGrade 1 e := cG g_209 <| cG g_210 <| cG g_212 <| cG g_216 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_208 : HasGrade 1 (208,8) := checkedGrade (before := qG_208) (e := (208,8)) p_208 (fun e he => by simpa [gradedRow] using qG_208ok e he) (by decide +kernel)
def qP_224 : List (ℕ × ℕ) := [(232,5),(225,4),(226,4),(228,4)]
lemma qP_224ok : ∀ e ∈ qP_224, Imp [] e.1 e.2 := cF p_232 <| cF p_225 <| cF p_226 <| cF p_228 <| P5ok
def qPG_224 : List (ℕ × ℕ) := [(232,5)]
lemma qPG_224ok : ∀ e ∈ qPG_224, HasGrade 1 e := cG g_232 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_224 : Imp [] 224 7 := imp_okEG1 (e := (224,7)) (Q := qP_224) (Q1 := qPG_224) (by decide +kernel) qP_224ok qPG_224ok
def qG_224 : List (ℕ × ℕ) := [(232,5),(225,4),(226,4),(228,4)]
lemma qG_224ok : ∀ e ∈ qG_224, HasGrade 1 e := cG g_232 <| cG g_225 <| cG g_226 <| cG g_228 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_224 : HasGrade 1 (224,7) := checkedGrade (before := qG_224) (e := (224,7)) p_224 (fun e he => by simpa [gradedRow] using qG_224ok e he) (by decide +kernel)
def qP_3 : List (ℕ × ℕ) := [(7,8),(11,8),(35,8),(19,7),(67,7),(131,7),(83,5)]
lemma qP_3ok : ∀ e ∈ qP_3, Imp [] e.1 e.2 := cF p_7 <| cF p_11 <| cF p_35 <| cF p_19 <| cF p_67 <| cF p_131 <| cF p_83 <| P5ok
def qPG_3 : List (ℕ × ℕ) := [(7,8)]
lemma qPG_3ok : ∀ e ∈ qPG_3, HasGrade 1 e := cG g_7 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_3 : Imp [] 3 10 := imp_okEG1 (e := (3,10)) (Q := qP_3) (Q1 := qPG_3) (by decide +kernel) qP_3ok qPG_3ok
def qG_3 : List (ℕ × ℕ) := [(7,8),(11,8),(35,8),(19,7),(67,7),(131,7),(83,5),(147,4),(195,4)]
lemma qG_3ok : ∀ e ∈ qG_3, HasGrade 1 e := cG g_7 <| cG g_11 <| cG g_35 <| cG g_19 <| cG g_67 <| cG g_131 <| cG g_83 <| cG g_147 <| cG g_195 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_3 : HasGrade 1 (3,10) := checkedGrade (before := qG_3) (e := (3,10)) p_3 (fun e he => by simpa [gradedRow] using qG_3ok e he) (by decide +kernel)
def qP_5 : List (ℕ × ℕ) := [(7,8),(13,8),(21,8),(37,8),(69,8),(133,8),(45,7),(85,7),(15,5),(23,5),(29,5),(39,5),(53,5),(71,5),(77,5),(101,5),(141,5),(149,5),(165,5),(197,5)]
lemma qP_5ok : ∀ e ∈ qP_5, Imp [] e.1 e.2 := cF p_7 <| cF p_13 <| cF p_21 <| cF p_37 <| cF p_69 <| cF p_133 <| cF p_45 <| cF p_85 <| cF p_15 <| cF p_23 <| cF p_29 <| cF p_39 <| cF p_53 <| cF p_71 <| cF p_77 <| cF p_101 <| cF p_141 <| cF p_149 <| cF p_165 <| cF p_197 <| P5ok
def qPG_5 : List (ℕ × ℕ) := [(7,8),(13,8),(21,8),(37,8),(69,8),(133,8)]
lemma qPG_5ok : ∀ e ∈ qPG_5, HasGrade 1 e := cG g_7 <| cG g_13 <| cG g_21 <| cG g_37 <| cG g_69 <| cG g_133 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_5 : Imp [] 5 11 := imp_okEG1 (e := (5,11)) (Q := qP_5) (Q1 := qPG_5) (by decide +kernel) qP_5ok qPG_5ok
def qG_5 : List (ℕ × ℕ) := [(7,8),(13,8),(21,8),(37,8),(69,8),(133,8),(45,7),(85,7),(15,5),(23,5),(29,5),(39,5),(53,5),(71,5),(77,5),(101,5),(141,5),(149,5),(165,5),(197,5)]
lemma qG_5ok : ∀ e ∈ qG_5, HasGrade 1 e := cG g_7 <| cG g_13 <| cG g_21 <| cG g_37 <| cG g_69 <| cG g_133 <| cG g_45 <| cG g_85 <| cG g_15 <| cG g_23 <| cG g_29 <| cG g_39 <| cG g_53 <| cG g_71 <| cG g_77 <| cG g_101 <| cG g_141 <| cG g_149 <| cG g_165 <| cG g_197 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_5 : HasGrade 1 (5,11) := checkedGrade (before := qG_5) (e := (5,11)) p_5 (fun e he => by simpa [gradedRow] using qG_5ok e he) (by decide +kernel)
def qP_6 : List (ℕ × ℕ) := [(7,8),(14,8),(38,8),(22,7),(70,7),(134,7),(86,5)]
lemma qP_6ok : ∀ e ∈ qP_6, Imp [] e.1 e.2 := cF p_7 <| cF p_14 <| cF p_38 <| cF p_22 <| cF p_70 <| cF p_134 <| cF p_86 <| P5ok
def qPG_6 : List (ℕ × ℕ) := [(7,8)]
lemma qPG_6ok : ∀ e ∈ qPG_6, HasGrade 1 e := cG g_7 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_6 : Imp [] 6 10 := imp_okEG1 (e := (6,10)) (Q := qP_6) (Q1 := qPG_6) (by decide +kernel) qP_6ok qPG_6ok
def qG_6 : List (ℕ × ℕ) := [(7,8),(14,8),(38,8),(22,7),(70,7),(134,7),(86,5),(150,4),(198,4)]
lemma qG_6ok : ∀ e ∈ qG_6, HasGrade 1 e := cG g_7 <| cG g_14 <| cG g_38 <| cG g_22 <| cG g_70 <| cG g_134 <| cG g_86 <| cG g_150 <| cG g_198 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_6 : HasGrade 1 (6,10) := checkedGrade (before := qG_6) (e := (6,10)) p_6 (fun e he => by simpa [gradedRow] using qG_6ok e he) (by decide +kernel)
def qP_9 : List (ℕ × ℕ) := [(11,8)]
lemma qP_9ok : ∀ e ∈ qP_9, Imp [] e.1 e.2 := cF p_11 <| P5ok
def qPG_9 : List (ℕ × ℕ) := [(11,8)]
lemma qPG_9ok : ∀ e ∈ qPG_9, HasGrade 1 e := cG g_11 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_9 : Imp [] 9 9 := imp_okEG1 (e := (9,9)) (Q := qP_9) (Q1 := qPG_9) (by decide +kernel) qP_9ok qPG_9ok
def qG_9 : List (ℕ × ℕ) := [(11,8)]
lemma qG_9ok : ∀ e ∈ qG_9, HasGrade 1 e := cG g_11 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_9 : HasGrade 1 (9,9) := checkedGrade (before := qG_9) (e := (9,9)) p_9 (fun e he => by simpa [gradedRow] using qG_9ok e he) (by decide +kernel)
def qP_10 : List (ℕ × ℕ) := [(42,9),(11,8),(14,8),(26,8),(74,8),(138,8),(58,7),(90,7),(106,7),(15,5),(27,5),(30,5),(75,5),(78,5),(139,5),(142,5),(154,5),(202,5)]
lemma qP_10ok : ∀ e ∈ qP_10, Imp [] e.1 e.2 := cF p_42 <| cF p_11 <| cF p_14 <| cF p_26 <| cF p_74 <| cF p_138 <| cF p_58 <| cF p_90 <| cF p_106 <| cF p_15 <| cF p_27 <| cF p_30 <| cF p_75 <| cF p_78 <| cF p_139 <| cF p_142 <| cF p_154 <| cF p_202 <| P5ok
def qPG_10 : List (ℕ × ℕ) := [(42,9)]
lemma qPG_10ok : ∀ e ∈ qPG_10, HasGrade 1 e := cG g_42 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_10 : Imp [] 10 11 := imp_okEG1 (e := (10,11)) (Q := qP_10) (Q1 := qPG_10) (by decide +kernel) qP_10ok qPG_10ok
def qG_10 : List (ℕ × ℕ) := [(42,9),(11,8),(14,8),(26,8),(74,8),(138,8),(58,7),(90,7),(106,7),(15,5),(27,5),(30,5),(75,5),(78,5),(139,5),(142,5),(154,5),(202,5)]
lemma qG_10ok : ∀ e ∈ qG_10, HasGrade 1 e := cG g_42 <| cG g_11 <| cG g_14 <| cG g_26 <| cG g_74 <| cG g_138 <| cG g_58 <| cG g_90 <| cG g_106 <| cG g_15 <| cG g_27 <| cG g_30 <| cG g_75 <| cG g_78 <| cG g_139 <| cG g_142 <| cG g_154 <| cG g_202 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_10 : HasGrade 1 (10,11) := checkedGrade (before := qG_10) (e := (10,11)) p_10 (fun e he => by simpa [gradedRow] using qG_10ok e he) (by decide +kernel)
def qP_12 : List (ℕ × ℕ) := [(13,8)]
lemma qP_12ok : ∀ e ∈ qP_12, Imp [] e.1 e.2 := cF p_13 <| P5ok
def qPG_12 : List (ℕ × ℕ) := [(13,8)]
lemma qPG_12ok : ∀ e ∈ qPG_12, HasGrade 1 e := cG g_13 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_12 : Imp [] 12 9 := imp_okEG1 (e := (12,9)) (Q := qP_12) (Q1 := qPG_12) (by decide +kernel) qP_12ok qPG_12ok
def qG_12 : List (ℕ × ℕ) := [(13,8)]
lemma qG_12ok : ∀ e ∈ qG_12, HasGrade 1 e := cG g_13 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_12 : HasGrade 1 (12,9) := checkedGrade (before := qG_12) (e := (12,9)) p_12 (fun e he => by simpa [gradedRow] using qG_12ok e he) (by decide +kernel)
def qP_17 : List (ℕ × ℕ) := [(21,8),(81,8),(19,7),(49,7),(25,6),(145,6),(23,5),(27,5),(29,5),(51,5),(57,5),(113,5),(147,4),(177,4)]
lemma qP_17ok : ∀ e ∈ qP_17, Imp [] e.1 e.2 := cF p_21 <| cF p_81 <| cF p_19 <| cF p_49 <| cF p_25 <| cF p_145 <| cF p_23 <| cF p_27 <| cF p_29 <| cF p_51 <| cF p_57 <| cF p_113 <| cF p_147 <| cF p_177 <| P5ok
def qPG_17 : List (ℕ × ℕ) := [(21,8)]
lemma qPG_17ok : ∀ e ∈ qPG_17, HasGrade 1 e := cG g_21 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_17 : Imp [] 17 10 := imp_okEG1 (e := (17,10)) (Q := qP_17) (Q1 := qPG_17) (by decide +kernel) qP_17ok qPG_17ok
def qG_17 : List (ℕ × ℕ) := [(21,8),(81,8),(19,7),(49,7),(25,6),(145,6),(23,5),(27,5),(29,5),(51,5),(57,5),(89,5),(113,5),(147,4),(177,4)]
lemma qG_17ok : ∀ e ∈ qG_17, HasGrade 1 e := cG g_21 <| cG g_81 <| cG g_19 <| cG g_49 <| cG g_25 <| cG g_145 <| cG g_23 <| cG g_27 <| cG g_29 <| cG g_51 <| cG g_57 <| cG g_89 <| cG g_113 <| cG g_147 <| cG g_177 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_17 : HasGrade 1 (17,10) := checkedGrade (before := qG_17) (e := (17,10)) p_17 (fun e he => by simpa [gradedRow] using qG_17ok e he) (by decide +kernel)
def qP_18 : List (ℕ × ℕ) := [(26,8),(50,8),(82,8),(19,7),(22,7),(146,7),(23,5),(27,5),(30,5),(147,4),(150,4)]
lemma qP_18ok : ∀ e ∈ qP_18, Imp [] e.1 e.2 := cF p_26 <| cF p_50 <| cF p_82 <| cF p_19 <| cF p_22 <| cF p_146 <| cF p_23 <| cF p_27 <| cF p_30 <| cF p_147 <| cF p_150 <| P5ok
def qPG_18 : List (ℕ × ℕ) := [(26,8)]
lemma qPG_18ok : ∀ e ∈ qPG_18, HasGrade 1 e := cG g_26 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_18 : Imp [] 18 10 := imp_okEG1 (e := (18,10)) (Q := qP_18) (Q1 := qPG_18) (by decide +kernel) qP_18ok qPG_18ok
def qG_18 : List (ℕ × ℕ) := [(26,8),(50,8),(82,8),(19,7),(22,7),(146,7),(23,5),(27,5),(30,5),(147,4),(150,4)]
lemma qG_18ok : ∀ e ∈ qG_18, HasGrade 1 e := cG g_26 <| cG g_50 <| cG g_82 <| cG g_19 <| cG g_22 <| cG g_146 <| cG g_23 <| cG g_27 <| cG g_30 <| cG g_147 <| cG g_150 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_18 : HasGrade 1 (18,10) := checkedGrade (before := qG_18) (e := (18,10)) p_18 (fun e he => by simpa [gradedRow] using qG_18ok e he) (by decide +kernel)
def qP_20 : List (ℕ × ℕ) := [(21,8),(84,8),(22,7),(52,7),(28,6),(148,6),(23,5),(29,5),(30,5),(54,5),(60,5),(116,5),(150,4),(180,4)]
lemma qP_20ok : ∀ e ∈ qP_20, Imp [] e.1 e.2 := cF p_21 <| cF p_84 <| cF p_22 <| cF p_52 <| cF p_28 <| cF p_148 <| cF p_23 <| cF p_29 <| cF p_30 <| cF p_54 <| cF p_60 <| cF p_116 <| cF p_150 <| cF p_180 <| P5ok
def qPG_20 : List (ℕ × ℕ) := [(21,8)]
lemma qPG_20ok : ∀ e ∈ qPG_20, HasGrade 1 e := cG g_21 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_20 : Imp [] 20 10 := imp_okEG1 (e := (20,10)) (Q := qP_20) (Q1 := qPG_20) (by decide +kernel) qP_20ok qPG_20ok
def qG_20 : List (ℕ × ℕ) := [(21,8),(84,8),(22,7),(52,7),(28,6),(148,6),(23,5),(29,5),(30,5),(54,5),(60,5),(92,5),(116,5),(150,4),(180,4)]
lemma qG_20ok : ∀ e ∈ qG_20, HasGrade 1 e := cG g_21 <| cG g_84 <| cG g_22 <| cG g_52 <| cG g_28 <| cG g_148 <| cG g_23 <| cG g_29 <| cG g_30 <| cG g_54 <| cG g_60 <| cG g_92 <| cG g_116 <| cG g_150 <| cG g_180 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_20 : HasGrade 1 (20,10) := checkedGrade (before := qG_20) (e := (20,10)) p_20 (fun e he => by simpa [gradedRow] using qG_20ok e he) (by decide +kernel)
def qP_24 : List (ℕ × ℕ) := [(26,8)]
lemma qP_24ok : ∀ e ∈ qP_24, Imp [] e.1 e.2 := cF p_26 <| P5ok
def qPG_24 : List (ℕ × ℕ) := [(26,8)]
lemma qPG_24ok : ∀ e ∈ qPG_24, HasGrade 1 e := cG g_26 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_24 : Imp [] 24 9 := imp_okEG1 (e := (24,9)) (Q := qP_24) (Q1 := qPG_24) (by decide +kernel) qP_24ok qPG_24ok
def qG_24 : List (ℕ × ℕ) := [(26,8)]
lemma qG_24ok : ∀ e ∈ qG_24, HasGrade 1 e := cG g_26 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_24 : HasGrade 1 (24,9) := checkedGrade (before := qG_24) (e := (24,9)) p_24 (fun e he => by simpa [gradedRow] using qG_24ok e he) (by decide +kernel)
def qP_33 : List (ℕ × ℕ) := [(35,8),(37,8),(41,8),(49,7),(97,7),(161,7),(57,5),(105,5),(113,5),(177,4),(225,4)]
lemma qP_33ok : ∀ e ∈ qP_33, Imp [] e.1 e.2 := cF p_35 <| cF p_37 <| cF p_41 <| cF p_49 <| cF p_97 <| cF p_161 <| cF p_57 <| cF p_105 <| cF p_113 <| cF p_177 <| cF p_225 <| P5ok
def qPG_33 : List (ℕ × ℕ) := [(35,8)]
lemma qPG_33ok : ∀ e ∈ qPG_33, HasGrade 1 e := cG g_35 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_33 : Imp [] 33 10 := imp_okEG1 (e := (33,10)) (Q := qP_33) (Q1 := qPG_33) (by decide +kernel) qP_33ok qPG_33ok
def qG_33 : List (ℕ × ℕ) := [(35,8),(37,8),(41,8),(49,7),(97,7),(161,7),(57,5),(105,5),(113,5),(177,4),(225,4)]
lemma qG_33ok : ∀ e ∈ qG_33, HasGrade 1 e := cG g_35 <| cG g_37 <| cG g_41 <| cG g_49 <| cG g_97 <| cG g_161 <| cG g_57 <| cG g_105 <| cG g_113 <| cG g_177 <| cG g_225 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_33 : HasGrade 1 (33,10) := checkedGrade (before := qG_33) (e := (33,10)) p_33 (fun e he => by simpa [gradedRow] using qG_33ok e he) (by decide +kernel)
def qP_34 : List (ℕ × ℕ) := [(42,9)]
lemma qP_34ok : ∀ e ∈ qP_34, Imp [] e.1 e.2 := cF p_42 <| P5ok
def qPG_34 : List (ℕ × ℕ) := [(42,9)]
lemma qPG_34ok : ∀ e ∈ qPG_34, HasGrade 1 e := cG g_42 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_34 : Imp [] 34 10 := imp_okEG1 (e := (34,10)) (Q := qP_34) (Q1 := qPG_34) (by decide +kernel) qP_34ok qPG_34ok
def qG_34 : List (ℕ × ℕ) := [(42,9)]
lemma qG_34ok : ∀ e ∈ qG_34, HasGrade 1 e := cG g_42 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_34 : HasGrade 1 (34,10) := checkedGrade (before := qG_34) (e := (34,10)) p_34 (fun e he => by simpa [gradedRow] using qG_34ok e he) (by decide +kernel)
def qP_36 : List (ℕ × ℕ) := [(37,8),(38,8),(44,8),(52,7),(100,7),(164,7),(60,5),(108,5),(116,5),(180,4),(228,4)]
lemma qP_36ok : ∀ e ∈ qP_36, Imp [] e.1 e.2 := cF p_37 <| cF p_38 <| cF p_44 <| cF p_52 <| cF p_100 <| cF p_164 <| cF p_60 <| cF p_108 <| cF p_116 <| cF p_180 <| cF p_228 <| P5ok
def qPG_36 : List (ℕ × ℕ) := [(37,8)]
lemma qPG_36ok : ∀ e ∈ qPG_36, HasGrade 1 e := cG g_37 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_36 : Imp [] 36 10 := imp_okEG1 (e := (36,10)) (Q := qP_36) (Q1 := qPG_36) (by decide +kernel) qP_36ok qPG_36ok
def qG_36 : List (ℕ × ℕ) := [(37,8),(38,8),(44,8),(52,7),(100,7),(164,7),(60,5),(108,5),(116,5),(180,4),(228,4)]
lemma qG_36ok : ∀ e ∈ qG_36, HasGrade 1 e := cG g_37 <| cG g_38 <| cG g_44 <| cG g_52 <| cG g_100 <| cG g_164 <| cG g_60 <| cG g_108 <| cG g_116 <| cG g_180 <| cG g_228 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_36 : HasGrade 1 (36,10) := checkedGrade (before := qG_36) (e := (36,10)) p_36 (fun e he => by simpa [gradedRow] using qG_36ok e he) (by decide +kernel)
def qP_40 : List (ℕ × ℕ) := [(42,9),(41,8),(44,8),(56,8),(104,8),(168,8),(43,7),(45,7),(46,7),(57,5),(60,5),(105,5),(108,5),(120,5),(169,5),(172,5),(184,5),(232,5)]
lemma qP_40ok : ∀ e ∈ qP_40, Imp [] e.1 e.2 := cF p_42 <| cF p_41 <| cF p_44 <| cF p_56 <| cF p_104 <| cF p_168 <| cF p_43 <| cF p_45 <| cF p_46 <| cF p_57 <| cF p_60 <| cF p_105 <| cF p_108 <| cF p_120 <| cF p_169 <| cF p_172 <| cF p_184 <| cF p_232 <| P5ok
def qPG_40 : List (ℕ × ℕ) := [(42,9)]
lemma qPG_40ok : ∀ e ∈ qPG_40, HasGrade 1 e := cG g_42 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_40 : Imp [] 40 11 := imp_okEG1 (e := (40,11)) (Q := qP_40) (Q1 := qPG_40) (by decide +kernel) qP_40ok qPG_40ok
def qG_40 : List (ℕ × ℕ) := [(42,9),(41,8),(44,8),(56,8),(104,8),(168,8),(43,7),(45,7),(46,7),(57,5),(60,5),(105,5),(108,5),(120,5),(169,5),(172,5),(184,5),(232,5)]
lemma qG_40ok : ∀ e ∈ qG_40, HasGrade 1 e := cG g_42 <| cG g_41 <| cG g_44 <| cG g_56 <| cG g_104 <| cG g_168 <| cG g_43 <| cG g_45 <| cG g_46 <| cG g_57 <| cG g_60 <| cG g_105 <| cG g_108 <| cG g_120 <| cG g_169 <| cG g_172 <| cG g_184 <| cG g_232 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_40 : HasGrade 1 (40,11) := checkedGrade (before := qG_40) (e := (40,11)) p_40 (fun e he => by simpa [gradedRow] using qG_40ok e he) (by decide +kernel)
def qP_48 : List (ℕ × ℕ) := [(50,8),(56,8),(112,8),(49,7),(52,7),(176,7),(53,5)]
lemma qP_48ok : ∀ e ∈ qP_48, Imp [] e.1 e.2 := cF p_50 <| cF p_56 <| cF p_112 <| cF p_49 <| cF p_52 <| cF p_176 <| cF p_53 <| P5ok
def qPG_48 : List (ℕ × ℕ) := [(50,8)]
lemma qPG_48ok : ∀ e ∈ qPG_48, HasGrade 1 e := cG g_50 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_48 : Imp [] 48 10 := imp_okEG1 (e := (48,10)) (Q := qP_48) (Q1 := qPG_48) (by decide +kernel) qP_48ok qPG_48ok
def qG_48 : List (ℕ × ℕ) := [(50,8),(56,8),(112,8),(49,7),(52,7),(176,7),(53,5),(177,4),(180,4)]
lemma qG_48ok : ∀ e ∈ qG_48, HasGrade 1 e := cG g_50 <| cG g_56 <| cG g_112 <| cG g_49 <| cG g_52 <| cG g_176 <| cG g_53 <| cG g_177 <| cG g_180 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_48 : HasGrade 1 (48,10) := checkedGrade (before := qG_48) (e := (48,10)) p_48 (fun e he => by simpa [gradedRow] using qG_48ok e he) (by decide +kernel)
def qP_65 : List (ℕ × ℕ) := [(69,8),(81,8),(67,7),(97,7),(73,6),(193,6),(71,5),(75,5),(77,5),(89,5),(99,5),(105,5),(113,5),(195,4),(225,4)]
lemma qP_65ok : ∀ e ∈ qP_65, Imp [] e.1 e.2 := cF p_69 <| cF p_81 <| cF p_67 <| cF p_97 <| cF p_73 <| cF p_193 <| cF p_71 <| cF p_75 <| cF p_77 <| cF p_89 <| cF p_99 <| cF p_105 <| cF p_113 <| cF p_195 <| cF p_225 <| P5ok
def qPG_65 : List (ℕ × ℕ) := [(69,8)]
lemma qPG_65ok : ∀ e ∈ qPG_65, HasGrade 1 e := cG g_69 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_65 : Imp [] 65 10 := imp_okEG1 (e := (65,10)) (Q := qP_65) (Q1 := qPG_65) (by decide +kernel) qP_65ok qPG_65ok
def qG_65 : List (ℕ × ℕ) := [(69,8),(81,8),(67,7),(97,7),(73,6),(193,6),(71,5),(75,5),(77,5),(89,5),(99,5),(105,5),(113,5),(195,4),(225,4)]
lemma qG_65ok : ∀ e ∈ qG_65, HasGrade 1 e := cG g_69 <| cG g_81 <| cG g_67 <| cG g_97 <| cG g_73 <| cG g_193 <| cG g_71 <| cG g_75 <| cG g_77 <| cG g_89 <| cG g_99 <| cG g_105 <| cG g_113 <| cG g_195 <| cG g_225 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_65 : HasGrade 1 (65,10) := checkedGrade (before := qG_65) (e := (65,10)) p_65 (fun e he => by simpa [gradedRow] using qG_65ok e he) (by decide +kernel)
def qP_66 : List (ℕ × ℕ) := [(74,8),(82,8),(98,8),(67,7),(70,7),(194,7),(71,5),(75,5),(78,5),(195,4),(198,4)]
lemma qP_66ok : ∀ e ∈ qP_66, Imp [] e.1 e.2 := cF p_74 <| cF p_82 <| cF p_98 <| cF p_67 <| cF p_70 <| cF p_194 <| cF p_71 <| cF p_75 <| cF p_78 <| cF p_195 <| cF p_198 <| P5ok
def qPG_66 : List (ℕ × ℕ) := [(74,8)]
lemma qPG_66ok : ∀ e ∈ qPG_66, HasGrade 1 e := cG g_74 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_66 : Imp [] 66 10 := imp_okEG1 (e := (66,10)) (Q := qP_66) (Q1 := qPG_66) (by decide +kernel) qP_66ok qPG_66ok
def qG_66 : List (ℕ × ℕ) := [(74,8),(82,8),(98,8),(67,7),(70,7),(194,7),(71,5),(75,5),(78,5),(195,4),(198,4)]
lemma qG_66ok : ∀ e ∈ qG_66, HasGrade 1 e := cG g_74 <| cG g_82 <| cG g_98 <| cG g_67 <| cG g_70 <| cG g_194 <| cG g_71 <| cG g_75 <| cG g_78 <| cG g_195 <| cG g_198 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_66 : HasGrade 1 (66,10) := checkedGrade (before := qG_66) (e := (66,10)) p_66 (fun e he => by simpa [gradedRow] using qG_66ok e he) (by decide +kernel)
def qP_68 : List (ℕ × ℕ) := [(69,8),(84,8),(70,7),(100,7),(76,6),(196,6),(71,5),(77,5),(78,5),(92,5),(102,5),(108,5),(116,5),(198,4),(228,4)]
lemma qP_68ok : ∀ e ∈ qP_68, Imp [] e.1 e.2 := cF p_69 <| cF p_84 <| cF p_70 <| cF p_100 <| cF p_76 <| cF p_196 <| cF p_71 <| cF p_77 <| cF p_78 <| cF p_92 <| cF p_102 <| cF p_108 <| cF p_116 <| cF p_198 <| cF p_228 <| P5ok
def qPG_68 : List (ℕ × ℕ) := [(69,8)]
lemma qPG_68ok : ∀ e ∈ qPG_68, HasGrade 1 e := cG g_69 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_68 : Imp [] 68 10 := imp_okEG1 (e := (68,10)) (Q := qP_68) (Q1 := qPG_68) (by decide +kernel) qP_68ok qPG_68ok
def qG_68 : List (ℕ × ℕ) := [(69,8),(84,8),(70,7),(100,7),(76,6),(196,6),(71,5),(77,5),(78,5),(92,5),(102,5),(108,5),(116,5),(198,4),(228,4)]
lemma qG_68ok : ∀ e ∈ qG_68, HasGrade 1 e := cG g_69 <| cG g_84 <| cG g_70 <| cG g_100 <| cG g_76 <| cG g_196 <| cG g_71 <| cG g_77 <| cG g_78 <| cG g_92 <| cG g_102 <| cG g_108 <| cG g_116 <| cG g_198 <| cG g_228 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_68 : HasGrade 1 (68,10) := checkedGrade (before := qG_68) (e := (68,10)) p_68 (fun e he => by simpa [gradedRow] using qG_68ok e he) (by decide +kernel)
def qP_72 : List (ℕ × ℕ) := [(74,8)]
lemma qP_72ok : ∀ e ∈ qP_72, Imp [] e.1 e.2 := cF p_74 <| P5ok
def qPG_72 : List (ℕ × ℕ) := [(74,8)]
lemma qPG_72ok : ∀ e ∈ qPG_72, HasGrade 1 e := cG g_74 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_72 : Imp [] 72 9 := imp_okEG1 (e := (72,9)) (Q := qP_72) (Q1 := qPG_72) (by decide +kernel) qP_72ok qPG_72ok
def qG_72 : List (ℕ × ℕ) := [(74,8)]
lemma qG_72ok : ∀ e ∈ qG_72, HasGrade 1 e := cG g_74 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_72 : HasGrade 1 (72,9) := checkedGrade (before := qG_72) (e := (72,9)) p_72 (fun e he => by simpa [gradedRow] using qG_72ok e he) (by decide +kernel)
def qP_80 : List (ℕ × ℕ) := [(81,8),(82,8),(84,8),(88,8),(112,8),(208,8),(85,7),(90,7),(83,5),(86,5),(89,5),(92,5),(113,5),(114,5),(116,5),(120,5),(209,5),(210,5),(212,5),(216,5)]
lemma qP_80ok : ∀ e ∈ qP_80, Imp [] e.1 e.2 := cF p_81 <| cF p_82 <| cF p_84 <| cF p_88 <| cF p_112 <| cF p_208 <| cF p_85 <| cF p_90 <| cF p_83 <| cF p_86 <| cF p_89 <| cF p_92 <| cF p_113 <| cF p_114 <| cF p_116 <| cF p_120 <| cF p_209 <| cF p_210 <| cF p_212 <| cF p_216 <| P5ok
def qPG_80 : List (ℕ × ℕ) := [(81,8),(82,8),(84,8),(88,8),(112,8),(208,8)]
lemma qPG_80ok : ∀ e ∈ qPG_80, HasGrade 1 e := cG g_81 <| cG g_82 <| cG g_84 <| cG g_88 <| cG g_112 <| cG g_208 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_80 : Imp [] 80 11 := imp_okEG1 (e := (80,11)) (Q := qP_80) (Q1 := qPG_80) (by decide +kernel) qP_80ok qPG_80ok
def qG_80 : List (ℕ × ℕ) := [(81,8),(82,8),(84,8),(88,8),(112,8),(208,8),(85,7),(90,7),(83,5),(86,5),(89,5),(92,5),(113,5),(114,5),(116,5),(120,5),(209,5),(210,5),(212,5),(216,5)]
lemma qG_80ok : ∀ e ∈ qG_80, HasGrade 1 e := cG g_81 <| cG g_82 <| cG g_84 <| cG g_88 <| cG g_112 <| cG g_208 <| cG g_85 <| cG g_90 <| cG g_83 <| cG g_86 <| cG g_89 <| cG g_92 <| cG g_113 <| cG g_114 <| cG g_116 <| cG g_120 <| cG g_209 <| cG g_210 <| cG g_212 <| cG g_216 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_80 : HasGrade 1 (80,11) := checkedGrade (before := qG_80) (e := (80,11)) p_80 (fun e he => by simpa [gradedRow] using qG_80ok e he) (by decide +kernel)
def qP_96 : List (ℕ × ℕ) := [(98,8),(104,8),(112,8),(97,7),(100,7),(224,7),(101,5)]
lemma qP_96ok : ∀ e ∈ qP_96, Imp [] e.1 e.2 := cF p_98 <| cF p_104 <| cF p_112 <| cF p_97 <| cF p_100 <| cF p_224 <| cF p_101 <| P5ok
def qPG_96 : List (ℕ × ℕ) := [(98,8)]
lemma qPG_96ok : ∀ e ∈ qPG_96, HasGrade 1 e := cG g_98 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_96 : Imp [] 96 10 := imp_okEG1 (e := (96,10)) (Q := qP_96) (Q1 := qPG_96) (by decide +kernel) qP_96ok qPG_96ok
def qG_96 : List (ℕ × ℕ) := [(98,8),(104,8),(112,8),(97,7),(100,7),(224,7),(101,5),(225,4),(228,4)]
lemma qG_96ok : ∀ e ∈ qG_96, HasGrade 1 e := cG g_98 <| cG g_104 <| cG g_112 <| cG g_97 <| cG g_100 <| cG g_224 <| cG g_101 <| cG g_225 <| cG g_228 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_96 : HasGrade 1 (96,10) := checkedGrade (before := qG_96) (e := (96,10)) p_96 (fun e he => by simpa [gradedRow] using qG_96ok e he) (by decide +kernel)
def qP_129 : List (ℕ × ℕ) := [(133,8)]
lemma qP_129ok : ∀ e ∈ qP_129, Imp [] e.1 e.2 := cF p_133 <| P5ok
def qPG_129 : List (ℕ × ℕ) := [(133,8)]
lemma qPG_129ok : ∀ e ∈ qPG_129, HasGrade 1 e := cG g_133 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_129 : Imp [] 129 9 := imp_okEG1 (e := (129,9)) (Q := qP_129) (Q1 := qPG_129) (by decide +kernel) qP_129ok qPG_129ok
def qG_129 : List (ℕ × ℕ) := [(133,8)]
lemma qG_129ok : ∀ e ∈ qG_129, HasGrade 1 e := cG g_133 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_129 : HasGrade 1 (129,9) := checkedGrade (before := qG_129) (e := (129,9)) p_129 (fun e he => by simpa [gradedRow] using qG_129ok e he) (by decide +kernel)
def qP_130 : List (ℕ × ℕ) := [(138,8),(131,7),(134,7),(146,7),(162,7),(194,7),(170,7),(210,5),(147,4),(150,4),(195,4),(198,4)]
lemma qP_130ok : ∀ e ∈ qP_130, Imp [] e.1 e.2 := cF p_138 <| cF p_131 <| cF p_134 <| cF p_146 <| cF p_162 <| cF p_194 <| cF p_170 <| cF p_210 <| cF p_147 <| cF p_150 <| cF p_195 <| cF p_198 <| P5ok
def qPG_130 : List (ℕ × ℕ) := [(138,8)]
lemma qPG_130ok : ∀ e ∈ qPG_130, HasGrade 1 e := cG g_138 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_130 : Imp [] 130 10 := imp_okEG1 (e := (130,10)) (Q := qP_130) (Q1 := qPG_130) (by decide +kernel) qP_130ok qPG_130ok
def qG_130 : List (ℕ × ℕ) := [(138,8),(131,7),(134,7),(146,7),(194,7),(170,7),(139,5),(142,5),(210,5),(147,4),(150,4),(195,4),(198,4)]
lemma qG_130ok : ∀ e ∈ qG_130, HasGrade 1 e := cG g_138 <| cG g_131 <| cG g_134 <| cG g_146 <| cG g_194 <| cG g_170 <| cG g_139 <| cG g_142 <| cG g_210 <| cG g_147 <| cG g_150 <| cG g_195 <| cG g_198 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_130 : HasGrade 1 (130,10) := checkedGrade (before := qG_130) (e := (130,10)) p_130 (fun e he => by simpa [gradedRow] using qG_130ok e he) (by decide +kernel)
def qP_132 : List (ℕ × ℕ) := [(133,8)]
lemma qP_132ok : ∀ e ∈ qP_132, Imp [] e.1 e.2 := cF p_133 <| P5ok
def qPG_132 : List (ℕ × ℕ) := [(133,8)]
lemma qPG_132ok : ∀ e ∈ qPG_132, HasGrade 1 e := cG g_133 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_132 : Imp [] 132 9 := imp_okEG1 (e := (132,9)) (Q := qP_132) (Q1 := qPG_132) (by decide +kernel) qP_132ok qPG_132ok
def qG_132 : List (ℕ × ℕ) := [(133,8)]
lemma qG_132ok : ∀ e ∈ qG_132, HasGrade 1 e := cG g_133 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_132 : HasGrade 1 (132,9) := checkedGrade (before := qG_132) (e := (132,9)) p_132 (fun e he => by simpa [gradedRow] using qG_132ok e he) (by decide +kernel)
def qP_136 : List (ℕ × ℕ) := [(138,8)]
lemma qP_136ok : ∀ e ∈ qP_136, Imp [] e.1 e.2 := cF p_138 <| P5ok
def qPG_136 : List (ℕ × ℕ) := [(138,8)]
lemma qPG_136ok : ∀ e ∈ qPG_136, HasGrade 1 e := cG g_138 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_136 : Imp [] 136 9 := imp_okEG1 (e := (136,9)) (Q := qP_136) (Q1 := qPG_136) (by decide +kernel) qP_136ok qPG_136ok
def qG_136 : List (ℕ × ℕ) := [(138,8)]
lemma qG_136ok : ∀ e ∈ qG_136, HasGrade 1 e := cG g_138 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_136 : HasGrade 1 (136,9) := checkedGrade (before := qG_136) (e := (136,9)) p_136 (fun e he => by simpa [gradedRow] using qG_136ok e he) (by decide +kernel)
def qP_144 : List (ℕ × ℕ) := [(208,8)]
lemma qP_144ok : ∀ e ∈ qP_144, Imp [] e.1 e.2 := cF p_208 <| P5ok
def qPG_144 : List (ℕ × ℕ) := [(208,8)]
lemma qPG_144ok : ∀ e ∈ qPG_144, HasGrade 1 e := cG g_208 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_144 : Imp [] 144 9 := imp_okEG1 (e := (144,9)) (Q := qP_144) (Q1 := qPG_144) (by decide +kernel) qP_144ok qPG_144ok
def qG_144 : List (ℕ × ℕ) := [(208,8)]
lemma qG_144ok : ∀ e ∈ qG_144, HasGrade 1 e := cG g_208 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_144 : HasGrade 1 (144,9) := checkedGrade (before := qG_144) (e := (144,9)) p_144 (fun e he => by simpa [gradedRow] using qG_144ok e he) (by decide +kernel)
def qP_160 : List (ℕ × ℕ) := [(168,8),(161,7),(162,7),(164,7),(176,7),(224,7),(170,7),(165,5),(177,4),(180,4),(225,4),(228,4)]
lemma qP_160ok : ∀ e ∈ qP_160, Imp [] e.1 e.2 := cF p_168 <| cF p_161 <| cF p_162 <| cF p_164 <| cF p_176 <| cF p_224 <| cF p_170 <| cF p_165 <| cF p_177 <| cF p_180 <| cF p_225 <| cF p_228 <| P5ok
def qPG_160 : List (ℕ × ℕ) := [(168,8)]
lemma qPG_160ok : ∀ e ∈ qPG_160, HasGrade 1 e := cG g_168 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_160 : Imp [] 160 10 := imp_okEG1 (e := (160,10)) (Q := qP_160) (Q1 := qPG_160) (by decide +kernel) qP_160ok qPG_160ok
def qG_160 : List (ℕ × ℕ) := [(168,8),(161,7),(164,7),(176,7),(224,7),(170,7),(165,5),(184,5),(232,5),(177,4),(180,4),(225,4),(228,4)]
lemma qG_160ok : ∀ e ∈ qG_160, HasGrade 1 e := cG g_168 <| cG g_161 <| cG g_164 <| cG g_176 <| cG g_224 <| cG g_170 <| cG g_165 <| cG g_184 <| cG g_232 <| cG g_177 <| cG g_180 <| cG g_225 <| cG g_228 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_160 : HasGrade 1 (160,10) := checkedGrade (before := qG_160) (e := (160,10)) p_160 (fun e he => by simpa [gradedRow] using qG_160ok e he) (by decide +kernel)
def qP_192 : List (ℕ × ℕ) := [(208,8)]
lemma qP_192ok : ∀ e ∈ qP_192, Imp [] e.1 e.2 := cF p_208 <| P5ok
def qPG_192 : List (ℕ × ℕ) := [(208,8)]
lemma qPG_192ok : ∀ e ∈ qPG_192, HasGrade 1 e := cG g_208 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_192 : Imp [] 192 9 := imp_okEG1 (e := (192,9)) (Q := qP_192) (Q1 := qPG_192) (by decide +kernel) qP_192ok qPG_192ok
def qG_192 : List (ℕ × ℕ) := [(208,8)]
lemma qG_192ok : ∀ e ∈ qG_192, HasGrade 1 e := cG g_208 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_192 : HasGrade 1 (192,9) := checkedGrade (before := qG_192) (e := (192,9)) p_192 (fun e he => by simpa [gradedRow] using qG_192ok e he) (by decide +kernel)
def qP_1 : List (ℕ × ℕ) := [(5,11),(3,10),(17,10),(33,10),(65,10),(9,9),(129,9),(7,8),(11,8),(13,8),(35,8),(41,8),(81,8),(133,8),(19,7),(49,7),(67,7),(97,7),(131,7),(161,7),(43,7),(25,6),(73,6),(137,6),(145,6),(193,6),(15,5),(23,5),(27,5),(39,5),(51,5),(57,5),(71,5),(75,5),(83,5),(89,5),(99,5),(105,5),(113,5),(139,5),(149,5),(169,5),(197,5),(209,5),(147,4),(163,4),(177,4),(195,4),(225,4)]
lemma qP_1ok : ∀ e ∈ qP_1, Imp [] e.1 e.2 := cF p_5 <| cF p_3 <| cF p_17 <| cF p_33 <| cF p_65 <| cF p_9 <| cF p_129 <| cF p_7 <| cF p_11 <| cF p_13 <| cF p_35 <| cF p_41 <| cF p_81 <| cF p_133 <| cF p_19 <| cF p_49 <| cF p_67 <| cF p_97 <| cF p_131 <| cF p_161 <| cF p_43 <| cF p_25 <| cF p_73 <| cF p_137 <| cF p_145 <| cF p_193 <| cF p_15 <| cF p_23 <| cF p_27 <| cF p_39 <| cF p_51 <| cF p_57 <| cF p_71 <| cF p_75 <| cF p_83 <| cF p_89 <| cF p_99 <| cF p_105 <| cF p_113 <| cF p_139 <| cF p_149 <| cF p_169 <| cF p_197 <| cF p_209 <| cF p_147 <| cF p_163 <| cF p_177 <| cF p_195 <| cF p_225 <| P5ok
def qPG_1 : List (ℕ × ℕ) := [(5,11)]
lemma qPG_1ok : ∀ e ∈ qPG_1, HasGrade 1 e := cG g_5 <| G5ok
noncomputable def pChk0_1 (p : ℕ × ℕ) : Bool := !chk [] (qP_1) 1 12 0 p.1 p.2
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_0 : pChk0_1 (0x3ff,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_1 : pChk0_1 (0xffc00,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_2 : pChk0_1 (0x3ff00000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_3 : pChk0_1 (0xffc0000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_4 : pChk0_1 (0x3ff0000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_5 : pChk0_1 (0xffc000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_6 : pChk0_1 (0x3ff000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_7 : pChk0_1 (0xffc00000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_8 : pChk0_1 (0x3ff00000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_9 : pChk0_1 (0xffc0000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_10 : pChk0_1 (0x3ff0000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_11 : pChk0_1 (0xffc000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_12 : pChk0_1 (0x3ff000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_13 : pChk0_1 (0xffc00000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_14 : pChk0_1 (0x3ff00000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_15 : pChk0_1 (0xffc0000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_16 : pChk0_1 (0x3ff0000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_17 : pChk0_1 (0xffc000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_18 : pChk0_1 (0x3ff000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_19 : pChk0_1 (0x3fc00000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_20 : pChk0_1 (0x40000000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_21 : pChk0_1 (0x1ff80000000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0_1_22 : pChk0_1 (0x3e0000000000000000000000000000000000000000000000000000,1) = true := by decide +kernel
def p0Cases_1 : List (ℕ × ℕ) := [(0x3ff,0),(0xffc00,0),(0x3ff00000,0),(0xffc0000000,0),(0x3ff0000000000,0),(0xffc000000000000,0),(0x3ff000000000000000,0),(0xffc00000000000000000,0),(0x3ff00000000000000000000,0),(0xffc0000000000000000000000,0),(0x3ff0000000000000000000000000,0),(0xffc000000000000000000000000000,0),(0x3ff000000000000000000000000000000,0),(0xffc00000000000000000000000000000000,0),(0x3ff00000000000000000000000000000000000,0),(0xffc0000000000000000000000000000000000000,0),(0x3ff0000000000000000000000000000000000000000,0),(0xffc000000000000000000000000000000000000000000,0),(0x3ff000000000000000000000000000000000000000000000,0),(0x3fc00000000000000000000000000000000000000000000000,0),(0x40000000000000000000000000000000000000000000000000,0),(0x1ff80000000000000000000000000000000000000000000000000,0),(0x3e0000000000000000000000000000000000000000000000000000,1)]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p0Cover_1 : mFull p0Cases_1 = true := by decide +kernel
lemma p0All_1 : ∀ p ∈ p0Cases_1, pChk0_1 p = true := by
  intro p hp
  simp only [p0Cases_1,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p0_1_0
  · exact p0_1_1
  · exact p0_1_2
  · exact p0_1_3
  · exact p0_1_4
  · exact p0_1_5
  · exact p0_1_6
  · exact p0_1_7
  · exact p0_1_8
  · exact p0_1_9
  · exact p0_1_10
  · exact p0_1_11
  · exact p0_1_12
  · exact p0_1_13
  · exact p0_1_14
  · exact p0_1_15
  · exact p0_1_16
  · exact p0_1_17
  · exact p0_1_18
  · exact p0_1_19
  · exact p0_1_20
  · exact p0_1_21
  · exact p0_1_22
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma pT_1_1 : BinarySearch.chk [] (qPG_1) 1 12 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma pT_1_2 : chk [] (qP_1) 1 12 2 FF 1 = false := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma pT_1_3 : chk [] (qP_1) 1 12 3 FF 1 = false := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma pT_1_4 : chk [] (qP_1) 1 12 4 FF 1 = false := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma pT_1_5 : chk [] (qP_1) 1 12 5 FF 1 = false := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma pT_1_6 : chk [] (qP_1) 1 12 6 FF 1 = false := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma pT_1_7 : chk [] (qP_1) 1 12 7 FF 1 = false := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma pT_1_8 : chk [] (qP_1) 1 12 8 FF 1 = false := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma pT_1_9 : chk [] (qP_1) 1 12 9 FF 1 = false := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma pT_1_10 : chk [] (qP_1) 1 12 10 FF 1 = false := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma pT_1_11 : chk [] (qP_1) 1 12 11 FF 1 = false := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma pT_1_12 : chk [] (qP_1) 1 12 12 FF 1 = false := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_1 : Imp [] 1 13 := by
  refine imp_of_g1 (Q := qP_1) (Q1 := qPG_1) (Z := 1) (L := 13) (by decide +kernel) (by decide +kernel) (by decide) qP_1ok qPG_1ok (Or.inr fun t ht => ?_)
  interval_cases t
  · simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨p0Cases_1, p0Cover_1, fun p hp => by simpa only [pChk0_1, Bool.not_eq_true'] using p0All_1 p hp⟩
  · simp only [↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT_1_1⟩
  · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT_1_2⟩
  · simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT_1_3⟩
  · simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT_1_4⟩
  · simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT_1_5⟩
  · simp only [show (6 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT_1_6⟩
  · simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT_1_7⟩
  · simp only [show (8 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT_1_8⟩
  · simp only [show (9 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT_1_9⟩
  · simp only [show (10 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT_1_10⟩
  · simp only [show (11 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT_1_11⟩
  · simp only [show (12 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT_1_12⟩
lemma g_1 : HasGrade 1 (1,12) := gradeWeak p_1
def qP_2 : List (ℕ × ℕ) := [(10,11)]
lemma qP_2ok : ∀ e ∈ qP_2, Imp [] e.1 e.2 := cF p_10 <| P5ok
def qPG_2 : List (ℕ × ℕ) := [(10,11)]
lemma qPG_2ok : ∀ e ∈ qPG_2, HasGrade 1 e := cG g_10 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_2 : Imp [] 2 12 := imp_okEG1 (e := (2,12)) (Q := qP_2) (Q1 := qPG_2) (by decide +kernel) qP_2ok qPG_2ok
def qG_2 : List (ℕ × ℕ) := [(10,11)]
lemma qG_2ok : ∀ e ∈ qG_2, HasGrade 1 e := cG g_10 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_2 : HasGrade 1 (2,12) := checkedGrade (before := qG_2) (e := (2,12)) p_2 (fun e he => by simpa [gradedRow] using qG_2ok e he) (by decide +kernel)
def qP_4 : List (ℕ × ℕ) := [(5,11)]
lemma qP_4ok : ∀ e ∈ qP_4, Imp [] e.1 e.2 := cF p_5 <| P5ok
def qPG_4 : List (ℕ × ℕ) := [(5,11)]
lemma qPG_4ok : ∀ e ∈ qPG_4, HasGrade 1 e := cG g_5 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_4 : Imp [] 4 12 := imp_okEG1 (e := (4,12)) (Q := qP_4) (Q1 := qPG_4) (by decide +kernel) qP_4ok qPG_4ok
def qG_4 : List (ℕ × ℕ) := [(5,11)]
lemma qG_4ok : ∀ e ∈ qG_4, HasGrade 1 e := cG g_5 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_4 : HasGrade 1 (4,12) := checkedGrade (before := qG_4) (e := (4,12)) p_4 (fun e he => by simpa [gradedRow] using qG_4ok e he) (by decide +kernel)
def qP_8 : List (ℕ × ℕ) := [(10,11)]
lemma qP_8ok : ∀ e ∈ qP_8, Imp [] e.1 e.2 := cF p_10 <| P5ok
def qPG_8 : List (ℕ × ℕ) := [(10,11)]
lemma qPG_8ok : ∀ e ∈ qPG_8, HasGrade 1 e := cG g_10 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_8 : Imp [] 8 12 := imp_okEG1 (e := (8,12)) (Q := qP_8) (Q1 := qPG_8) (by decide +kernel) qP_8ok qPG_8ok
def qG_8 : List (ℕ × ℕ) := [(10,11)]
lemma qG_8ok : ∀ e ∈ qG_8, HasGrade 1 e := cG g_10 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_8 : HasGrade 1 (8,12) := checkedGrade (before := qG_8) (e := (8,12)) p_8 (fun e he => by simpa [gradedRow] using qG_8ok e he) (by decide +kernel)
def qP_16 : List (ℕ × ℕ) := [(80,11)]
lemma qP_16ok : ∀ e ∈ qP_16, Imp [] e.1 e.2 := cF p_80 <| P5ok
def qPG_16 : List (ℕ × ℕ) := [(80,11)]
lemma qPG_16ok : ∀ e ∈ qPG_16, HasGrade 1 e := cG g_80 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_16 : Imp [] 16 12 := imp_okEG1 (e := (16,12)) (Q := qP_16) (Q1 := qPG_16) (by decide +kernel) qP_16ok qPG_16ok
def qG_16 : List (ℕ × ℕ) := [(80,11)]
lemma qG_16ok : ∀ e ∈ qG_16, HasGrade 1 e := cG g_80 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_16 : HasGrade 1 (16,12) := checkedGrade (before := qG_16) (e := (16,12)) p_16 (fun e he => by simpa [gradedRow] using qG_16ok e he) (by decide +kernel)
def qP_32 : List (ℕ × ℕ) := [(40,11)]
lemma qP_32ok : ∀ e ∈ qP_32, Imp [] e.1 e.2 := cF p_40 <| P5ok
def qPG_32 : List (ℕ × ℕ) := [(40,11)]
lemma qPG_32ok : ∀ e ∈ qPG_32, HasGrade 1 e := cG g_40 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_32 : Imp [] 32 12 := imp_okEG1 (e := (32,12)) (Q := qP_32) (Q1 := qPG_32) (by decide +kernel) qP_32ok qPG_32ok
def qG_32 : List (ℕ × ℕ) := [(40,11)]
lemma qG_32ok : ∀ e ∈ qG_32, HasGrade 1 e := cG g_40 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_32 : HasGrade 1 (32,12) := checkedGrade (before := qG_32) (e := (32,12)) p_32 (fun e he => by simpa [gradedRow] using qG_32ok e he) (by decide +kernel)
def qP_64 : List (ℕ × ℕ) := [(80,11)]
lemma qP_64ok : ∀ e ∈ qP_64, Imp [] e.1 e.2 := cF p_80 <| P5ok
def qPG_64 : List (ℕ × ℕ) := [(80,11)]
lemma qPG_64ok : ∀ e ∈ qPG_64, HasGrade 1 e := cG g_80 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_64 : Imp [] 64 12 := imp_okEG1 (e := (64,12)) (Q := qP_64) (Q1 := qPG_64) (by decide +kernel) qP_64ok qPG_64ok
def qG_64 : List (ℕ × ℕ) := [(80,11)]
lemma qG_64ok : ∀ e ∈ qG_64, HasGrade 1 e := cG g_80 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_64 : HasGrade 1 (64,12) := checkedGrade (before := qG_64) (e := (64,12)) p_64 (fun e he => by simpa [gradedRow] using qG_64ok e he) (by decide +kernel)
def qP_128 : List (ℕ × ℕ) := [(130,10),(160,10),(129,9),(132,9),(136,9),(144,9),(192,9),(133,8),(208,8),(137,6),(140,6),(152,6),(200,6)]
lemma qP_128ok : ∀ e ∈ qP_128, Imp [] e.1 e.2 := cF p_130 <| cF p_160 <| cF p_129 <| cF p_132 <| cF p_136 <| cF p_144 <| cF p_192 <| cF p_133 <| cF p_208 <| cF p_137 <| cF p_140 <| cF p_152 <| cF p_200 <| P5ok
def qPG_128 : List (ℕ × ℕ) := [(130,10)]
lemma qPG_128ok : ∀ e ∈ qPG_128, HasGrade 1 e := cG g_130 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma p_128 : Imp [] 128 12 := imp_okEG1 (e := (128,12)) (Q := qP_128) (Q1 := qPG_128) (by decide +kernel) qP_128ok qPG_128ok
def qG_128 : List (ℕ × ℕ) := [(130,10),(160,10),(129,9),(132,9),(136,9),(144,9),(192,9),(133,8),(208,8),(137,6),(140,6),(145,6),(148,6),(152,6),(193,6),(196,6),(200,6)]
lemma qG_128ok : ∀ e ∈ qG_128, HasGrade 1 e := cG g_130 <| cG g_160 <| cG g_129 <| cG g_132 <| cG g_136 <| cG g_144 <| cG g_192 <| cG g_133 <| cG g_208 <| cG g_137 <| cG g_140 <| cG g_145 <| cG g_148 <| cG g_152 <| cG g_193 <| cG g_196 <| cG g_200 <| G5ok
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma g_128 : HasGrade 1 (128,12) := checkedGrade (before := qG_128) (e := (128,12)) p_128 (fun e he => by simpa [gradedRow] using qG_128ok e he) (by decide +kernel)
def basePAct : List (ℕ × ℕ) := [(1,13),(2,12),(4,12),(8,12),(16,12),(32,12),(64,12),(128,12),(6,10),(10,11),(12,9),(18,10),(20,10),(24,9),(34,10),(36,10),(40,11),(48,10),(66,10),(68,10),(72,9),(80,11),(96,10),(130,10),(132,9),(136,9),(144,9),(160,10),(192,9),(22,7),(28,6),(38,8),(50,8),(52,7),(70,7),(76,6),(98,8),(100,7),(134,7),(140,6),(146,7),(148,6),(152,6),(162,7),(164,7),(176,7),(194,7),(196,6),(200,6),(224,7),(54,5),(102,5),(170,7)]
lemma basePActok : ∀ e ∈ basePAct, Imp [] e.1 e.2 := cF p_1 <| cF p_2 <| cF p_4 <| cF p_8 <| cF p_16 <| cF p_32 <| cF p_64 <| cF p_128 <| cF p_6 <| cF p_10 <| cF p_12 <| cF p_18 <| cF p_20 <| cF p_24 <| cF p_34 <| cF p_36 <| cF p_40 <| cF p_48 <| cF p_66 <| cF p_68 <| cF p_72 <| cF p_80 <| cF p_96 <| cF p_130 <| cF p_132 <| cF p_136 <| cF p_144 <| cF p_160 <| cF p_192 <| cF p_22 <| cF p_28 <| cF p_38 <| cF p_50 <| cF p_52 <| cF p_70 <| cF p_76 <| cF p_98 <| cF p_100 <| cF p_134 <| cF p_140 <| cF p_146 <| cF p_148 <| cF p_152 <| cF p_162 <| cF p_164 <| cF p_176 <| cF p_194 <| cF p_196 <| cF p_200 <| cF p_224 <| cF p_54 <| cF p_102 <| cF p_170 <| P5ok
def baseGAct : List (ℕ × ℕ) := [(1,12),(2,12),(4,12),(8,12),(16,12),(32,12),(64,12),(128,12)]
lemma baseGActok : ∀ e ∈ baseGAct, HasGrade 1 e := cG g_1 <| cG g_2 <| cG g_4 <| cG g_8 <| cG g_16 <| cG g_32 <| cG g_64 <| cG g_128 <| G5ok
def rootGAct : List (ℕ × ℕ) := [(1,12),(2,12),(4,12),(8,12),(16,12),(32,12),(64,12),(128,12),(3,10),(5,11),(6,10),(9,9),(10,11),(12,9),(17,10),(18,10),(20,10),(24,9),(33,10),(34,10),(36,10),(40,11),(48,10),(65,10),(66,10),(68,10),(72,9),(80,11),(96,10),(129,9),(130,10),(132,9),(136,9),(144,9),(160,10),(192,9),(19,7),(22,7),(25,6),(28,6),(35,8),(38,8),(49,7),(50,8),(52,7),(67,7),(70,7),(73,6),(76,6),(97,7),(98,8),(100,7),(131,7),(134,7),(137,6),(140,6),(145,6),(146,7),(148,6),(152,6),(161,7),(162,7),(164,7),(176,7),(193,6),(194,7),(196,6),(200,6),(224,7),(27,5),(30,5),(51,5),(54,5),(57,5),(60,5),(75,5),(78,5),(99,5),(102,5),(105,5),(108,5),(139,5),(142,5),(147,4),(150,4),(163,4),(166,4),(170,7),(177,4),(178,4),(180,4),(184,5),(195,4),(198,4),(225,4),(226,4),(228,4),(232,5)]
lemma rootGActok : ∀ e ∈ rootGAct, HasGrade 1 e := cG g_1 <| cG g_2 <| cG g_4 <| cG g_8 <| cG g_16 <| cG g_32 <| cG g_64 <| cG g_128 <| cG g_3 <| cG g_5 <| cG g_6 <| cG g_9 <| cG g_10 <| cG g_12 <| cG g_17 <| cG g_18 <| cG g_20 <| cG g_24 <| cG g_33 <| cG g_34 <| cG g_36 <| cG g_40 <| cG g_48 <| cG g_65 <| cG g_66 <| cG g_68 <| cG g_72 <| cG g_80 <| cG g_96 <| cG g_129 <| cG g_130 <| cG g_132 <| cG g_136 <| cG g_144 <| cG g_160 <| cG g_192 <| cG g_19 <| cG g_22 <| cG g_25 <| cG g_28 <| cG g_35 <| cG g_38 <| cG g_49 <| cG g_50 <| cG g_52 <| cG g_67 <| cG g_70 <| cG g_73 <| cG g_76 <| cG g_97 <| cG g_98 <| cG g_100 <| cG g_131 <| cG g_134 <| cG g_137 <| cG g_140 <| cG g_145 <| cG g_146 <| cG g_148 <| cG g_152 <| cG g_161 <| cG g_162 <| cG g_164 <| cG g_176 <| cG g_193 <| cG g_194 <| cG g_196 <| cG g_200 <| cG g_224 <| cG g_27 <| cG g_30 <| cG g_51 <| cG g_54 <| cG g_57 <| cG g_60 <| cG g_75 <| cG g_78 <| cG g_99 <| cG g_102 <| cG g_105 <| cG g_108 <| cG g_139 <| cG g_142 <| cG g_147 <| cG g_150 <| cG g_163 <| cG g_166 <| cG g_170 <| cG g_177 <| cG g_178 <| cG g_180 <| cG g_184 <| cG g_195 <| cG g_198 <| cG g_225 <| cG g_226 <| cG g_228 <| cG g_232 <| G5ok
noncomputable def baseChk0 (p : ℕ × ℕ) : Bool := !chk [] (basePAct) 0 14 0 p.1 p.2
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_0 : baseChk0 (0x3ff,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_1 : baseChk0 (0xffc00,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_2 : baseChk0 (0x3ff00000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_3 : baseChk0 (0xffc0000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_4 : baseChk0 (0x3ff0000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_5 : baseChk0 (0xffc000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_6 : baseChk0 (0x3ff000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_7 : baseChk0 (0xffc00000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_8 : baseChk0 (0x3ff00000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_9 : baseChk0 (0xffc0000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_10 : baseChk0 (0x3ff0000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_11 : baseChk0 (0xffc000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_12 : baseChk0 (0x3ff000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_13 : baseChk0 (0xffc00000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_14 : baseChk0 (0x3ff00000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_15 : baseChk0 (0xffc0000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_16 : baseChk0 (0x3ff0000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_17 : baseChk0 (0xffc000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_18 : baseChk0 (0x3ff000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_19 : baseChk0 (0xffc00000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_20 : baseChk0 (0x3ff00000000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0_21 : baseChk0 (0x3c0000000000000000000000000000000000000000000000000000,1) = true := by decide +kernel
def base0Cases : List (ℕ × ℕ) := [(0x3ff,0),(0xffc00,0),(0x3ff00000,0),(0xffc0000000,0),(0x3ff0000000000,0),(0xffc000000000000,0),(0x3ff000000000000000,0),(0xffc00000000000000000,0),(0x3ff00000000000000000000,0),(0xffc0000000000000000000000,0),(0x3ff0000000000000000000000000,0),(0xffc000000000000000000000000000,0),(0x3ff000000000000000000000000000000,0),(0xffc00000000000000000000000000000000,0),(0x3ff00000000000000000000000000000000000,0),(0xffc0000000000000000000000000000000000000,0),(0x3ff0000000000000000000000000000000000000000,0),(0xffc000000000000000000000000000000000000000000,0),(0x3ff000000000000000000000000000000000000000000000,0),(0xffc00000000000000000000000000000000000000000000000,0),(0x3ff00000000000000000000000000000000000000000000000000,0),(0x3c0000000000000000000000000000000000000000000000000000,1)]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma base0Cover : mFull base0Cases = true := by decide +kernel
lemma base0All : ∀ p ∈ base0Cases, baseChk0 p = true := by
  intro p hp
  simp only [base0Cases,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact base0_0
  · exact base0_1
  · exact base0_2
  · exact base0_3
  · exact base0_4
  · exact base0_5
  · exact base0_6
  · exact base0_7
  · exact base0_8
  · exact base0_9
  · exact base0_10
  · exact base0_11
  · exact base0_12
  · exact base0_13
  · exact base0_14
  · exact base0_15
  · exact base0_16
  · exact base0_17
  · exact base0_18
  · exact base0_19
  · exact base0_20
  · exact base0_21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_1 : BinarySearch.chk [] (baseGAct) 0 14 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_2 : chk [] (basePAct) 0 14 2 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_3 : chk [] (basePAct) 0 14 3 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_4 : chk [] (basePAct) 0 14 4 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_5 : chk [] (basePAct) 0 14 5 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_6 : chk [] (basePAct) 0 14 6 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_7 : chk [] (basePAct) 0 14 7 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_8 : chk [] (basePAct) 0 14 8 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_9 : chk [] (basePAct) 0 14 9 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_10 : chk [] (basePAct) 0 14 10 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_11 : chk [] (basePAct) 0 14 11 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_12 : chk [] (basePAct) 0 14 12 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_13 : chk [] (basePAct) 0 14 13 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_14 : chk [] (basePAct) 0 14 14 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseFloor : Imp [] 0 15 := by
  refine imp_of_g1 (Q := basePAct) (Q1 := baseGAct) (Z := 0) (L := 15) (by decide +kernel) (by decide +kernel) (by decide)
    basePActok baseGActok (Or.inr fun t ht => ?_)
  interval_cases t
  · simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨base0Cases, base0Cover, fun p hp => by simpa only [baseChk0, Bool.not_eq_true'] using base0All p hp⟩
  · simp only [↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_1⟩
  · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_2⟩
  · simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_3⟩
  · simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_4⟩
  · simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_5⟩
  · simp only [show (6 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_6⟩
  · simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_7⟩
  · simp only [show (8 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_8⟩
  · simp only [show (9 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_9⟩
  · simp only [show (10 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_10⟩
  · simp only [show (11 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_11⟩
  · simp only [show (12 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_12⟩
  · simp only [show (13 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_13⟩
  · simp only [show (14 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_14⟩
noncomputable def rootCheck (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] (rootGAct) 0 15 1 p.1 p.2
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_0 : rootCheck (0x1f,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_1 : rootCheck (0x3e0,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_2 : rootCheck (0x7c00,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_3 : rootCheck (0xf8000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_4 : rootCheck (0x700000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_5 : rootCheck (0xf800000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_6 : rootCheck (0x1f0000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_7 : rootCheck (0x3e00000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_8 : rootCheck (0x7c000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_9 : rootCheck (0xf80000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_10 : rootCheck (0x1f000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_11 : rootCheck (0x3e0000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_12 : rootCheck (0x7c00000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_13 : rootCheck (0xf8000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_14 : rootCheck (0xf00000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_15 : rootCheck (0x1f000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_16 : rootCheck (0x3e0000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_17 : rootCheck (0x7c00000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_18 : rootCheck (0x78000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_19 : rootCheck (0xf80000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_20 : rootCheck (0x1f000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_21 : rootCheck (0x3e0000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_22 : rootCheck (0x7c00000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_23 : rootCheck (0xf8000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_24 : rootCheck (0x1f00000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_25 : rootCheck (0x3e000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_26 : rootCheck (0x7c0000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_27 : rootCheck (0xf800000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_28 : rootCheck (0x1f0000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_29 : rootCheck (0x3e00000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_30 : rootCheck (0x7c000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_31 : rootCheck (0x180000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_32 : rootCheck (0x3e00000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_33 : rootCheck (0x7c000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_34 : rootCheck (0xf80000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_35 : rootCheck (0x3000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_36 : rootCheck (0x3c000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_37 : rootCheck (0x40000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_38 : rootCheck (0xf80000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_39 : rootCheck (0x1f000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_40 : rootCheck (0x3e0000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_41 : rootCheck (0x7c00000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_42 : rootCheck (0x18000000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_43 : rootCheck (0x3e0000000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_44 : rootCheck (0x7c00000000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_45 : rootCheck (0xf8000000000000000000000000000000000000000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma case_46 : rootCheck (0x300000000000000000000000000000000000000000000000000000,1) = true := by decide +kernel
def firstCases : List (ℕ × ℕ) := [(0x1f,0),(0x3e0,0),(0x7c00,0),(0xf8000,0),(0x700000,0),(0xf800000,0),(0x1f0000000,0),(0x3e00000000,0),(0x7c000000000,0),(0xf80000000000,0),(0x1f000000000000,0),(0x3e0000000000000,0),(0x7c00000000000000,0),(0xf8000000000000000,0),(0xf00000000000000000,0),(0x1f000000000000000000,0),(0x3e0000000000000000000,0),(0x7c00000000000000000000,0),(0x78000000000000000000000,0),(0xf80000000000000000000000,0),(0x1f000000000000000000000000,0),(0x3e0000000000000000000000000,0),(0x7c00000000000000000000000000,0),(0xf8000000000000000000000000000,0),(0x1f00000000000000000000000000000,0),(0x3e000000000000000000000000000000,0),(0x7c0000000000000000000000000000000,0),(0xf800000000000000000000000000000000,0),(0x1f0000000000000000000000000000000000,0),(0x3e00000000000000000000000000000000000,0),(0x7c000000000000000000000000000000000000,0),(0x180000000000000000000000000000000000000,0),(0x3e00000000000000000000000000000000000000,0),(0x7c000000000000000000000000000000000000000,0),(0xf80000000000000000000000000000000000000000,0),(0x3000000000000000000000000000000000000000000,0),(0x3c000000000000000000000000000000000000000000,0),(0x40000000000000000000000000000000000000000000,0),(0xf80000000000000000000000000000000000000000000,0),(0x1f000000000000000000000000000000000000000000000,0),(0x3e0000000000000000000000000000000000000000000000,0),(0x7c00000000000000000000000000000000000000000000000,0),(0x18000000000000000000000000000000000000000000000000,0),(0x3e0000000000000000000000000000000000000000000000000,0),(0x7c00000000000000000000000000000000000000000000000000,0),(0xf8000000000000000000000000000000000000000000000000000,0),(0x300000000000000000000000000000000000000000000000000000,1)]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma casesCover : mFull firstCases = true := by decide +kernel
lemma allFirst : ∀ p ∈ firstCases, rootCheck p = true := by
  intro p hp
  simp only [firstCases,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_0
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19
  · exact case_20
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma signedImpossible (S : Finset ℕ) (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 15 1 S) : False := by
  refine BinarySearch.rejectMinimum (Q := rootGAct) (L := 16) (by decide +kernel) (by decide) (by decide) ?_ sw hl baseFloor firstCases casesCover ?_
  · intro e he
    exact rootGActok e he
  · intro e he
    have hc := allFirst e he
    simpa only [rootCheck, Bool.not_eq_true'] using hc

end PEqualNP.Outside.L_meta_53044

open PEqualNP.Outside.L_meta_53044 in
theorem PEqualNP.Outside.L_meta_53044 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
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
