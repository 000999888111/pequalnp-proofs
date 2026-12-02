import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123930__k12_aux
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
lemma gkey_inj {ra rb ra' rb' : ℕ} {d d' : Bool} (ha : ra ≤ 10) (hb : rb ≤ 10) (ha' : ra' ≤ 10) (hb' : rb' ≤ 10)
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
def NN : Nat := 338
def AA : Nat := 0x1fff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffe
def HX : Nat := 0x2001000800400200100080040020010008004002000
def HY : Nat := 0x2000800200080020008002000800200080020008000000000000000000000000000000000000000000000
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
def rawTst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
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
def segsX : List (ℕ × ℕ) := [(0, 13), (13, 26), (26, 39), (39, 52), (52, 65), (65, 78), (78, 91), (91, 104), (104, 117), (117, 130), (130, 143), (143, 156), (156, 169)]
def segsY : List (ℕ × ℕ) := [(169, 183), (183, 197), (197, 211), (211, 225), (225, 239), (239, 253), (253, 267), (267, 281), (281, 295), (295, 309), (309, 323), (323, 337)]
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
lemma feasible_of_live {k k' t z : ℕ} {v : List W} {S : Finset ℕ}
    (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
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
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    simp only [tst, feasible_of_live X hs hm hk]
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
  have : Std.Symm (fun a c : V_meta_123930__k12_aux.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
    {go : (V_meta_123930__k12_aux.X → V_meta_123930__k12_aux.X → Bool) → List V_meta_123930__k12_aux.X → Bool}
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
    {go : (V_meta_123930__k12_aux.X → V_meta_123930__k12_aux.X → Bool) → List V_meta_123930__k12_aux.X → Bool}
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
        have : a.s = c.s := congrArg V_meta_123930__k12_aux.X.s e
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
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma front_ord {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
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
lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb' m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (V_meta_123930__k12_aux.X → V_meta_123930__k12_aux.X → Bool) → List V_meta_123930__k12_aux.X → Bool,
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
theorem look1_sound (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k t lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t lb z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t lb z v S h hs _ k' hk hl hmW
    have hm : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl (C_mono Set.subset_union_right))⟩
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t lb z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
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
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg V_meta_123930__k12_aux.X.s e))
end sound
def rawP : List ℕ := [0x1fff7ffdfff003801c00e007003801c00e007003801c00e0070038003000c003000c003000c003000c003000c003000c000000000000000000000000000000000003ffdffe, 0x7ffc0000000000004002001000800400200100080040020010008004003c00f003c00f003c00f003c00f003c00f003c00f000000000000000000000003ffdffefff7ff8000000, 0x1fff7ffdfff0000000000000003801c00e007003801c00e007003801c00e007003800c003000c003000c003000c003000c003000c003000000000000000000fff7ff80000000000000000000, 0x1fff7ffc0000000000000000000000000c006003001800c006003001800c006003001800c007001c007001c007001c007001c007001c007001c000000007ffbffdffe00000000000000000000000000, 0x7ffdfff7ffc00000000000000000000000000000007003801c00e007003801c00e007003801c00e007001800600180060018006001800600180060018006001ffefff000000000000000000000000000000000000, 0x7ffc000000000000000000000000000000010008004002001000800400200100080040020010001450514145051414505141450514145051414505140000000000001ffe0007ff80000000007ff8001ffe, 0x1fff000000000000000001fff00000000001fff20890448224112089044822411208904482241120882080820208082020808202080820208082020808200000000003ffc0000000000000000fff0000000000, 0x7ffc0007ffc0000000000000000005002801400a005002801400a005002801400a00500812204881220488122048812204881220488122048000fff00000000000000000001ffe0000003ffc000, 0x7ffc0000001fff0001fff000000000000007ffc0004a125092849424a125092849424a125092849424a1002000800200080020008002000800200080020008000000000000000000000003ffc0000000000000000, 0x7ffdfff0000000006003001800c006003001800c006003001800c0061480520148052014805201480520148052014805201ffe0007ff8000000fff00000000000000000000000]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 0
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := AA
def kz (Z : ℕ) : ℕ := (List.range 10).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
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
lemma rIdx_le (m s : ℕ) : rIdx m s ≤ 10 := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = 10 := rfl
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
def MM : ℕ := 214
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
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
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
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl, fun q hq sq => hmW q hq (sq.mono le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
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
    have : Std.Symm (fun a b : V_meta_123930__k12_aux.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg V_meta_123930__k12_aux.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0

def signalC (i : Nat) : Nat := rawP.getD i 0 &&& mz 256

def normalizedC (S : Finset Nat) : Prop := signalC 2 ∉ S ∨ signalC 0 ∈ S

def canLive (Z : Nat) (S : Finset Nat) := Z ≠ 256 ∨ normalizedC S

def presentC (i : Nat) (v : List W) := v.any (fun w => w.s == signalC i)

def canonW (Z : Nat) (v : List W) := Z != 256 || !presentC 2 v || presentC 0 v

lemma canonW_ok {v : List W} {S : Finset Nat} {Z : Nat} (rep : Rep v S) (hc : canLive Z S) : canonW Z v = true := by
  have eq (i : Nat) : presentC i v = true ↔ signalC i ∈ S := by
    simp only [presentC, List.any_eq_true, beq_iff_eq, rep.mem]
  rcases hc with h | h
  · simp [canonW, h]
  · rcases h with h | hh
    · have hFalse : presentC 2 v = false := by cases b : presentC 2 v <;> simp_all [eq]
      simp [canonW,hFalse]
    · simp [canonW,(eq 0).2 hh]

noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => canonW Z r && startv l m g B K t p H ph r)))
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
def scatter (p : List (Nat × Nat)) (x : Nat) : Nat :=
  p.foldr (fun e v => if x.testBit e.1 then e.2 ||| v else v) 0

def separated : List (Nat × Nat) → Bool
  | [] => true
  | e :: es => es.all (fun a => Nat.beq (e.2 &&& a.2) 0) && separated es

lemma scatter_no (p : List (Nat × Nat)) (x i : Nat)
    (h : ∀ a ∈ p, a.2.testBit i = false) : (scatter p x).testBit i = false := by
  induction p with
  | nil => simp [scatter]
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    change (if x.testBit e.1 then e.2 ||| scatter es x else scatter es x).testBit i = false
    cases hx : x.testBit e.1 <;> simp [hx, Nat.testBit_or, he, ht]

lemma scatter_at (p : List (Nat × Nat)) (ok : separated p = true) (x i : Nat) :
    (scatter p x).testBit i =
      match p.find? (fun e => e.2.testBit i) with
      | none => false
      | some e => x.testBit e.1 := by
  induction p with
  | nil => simp [scatter]
  | cons e es ih =>
    simp only [separated, Bool.and_eq_true] at ok
    have recurse := ih ok.2
    change (if x.testBit e.1 then e.2 ||| scatter es x else scatter es x).testBit i = _
    cases he : e.2.testBit i with
    | false =>
      cases hx : x.testBit e.1 <;> simp [hx, he, Nat.testBit_or, List.find?_cons, recurse]
    | true =>
      have noneLeft : (scatter es x).testBit i = false := by
        apply scatter_no
        intro a ha
        have h := Nat.eq_of_beq_eq_true (List.all_eq_true.1 ok.1 a ha)
        have h' := congrArg (fun v : Nat => v.testBit i) h
        simpa [Nat.testBit_and, he] using h'
      cases hx : x.testBit e.1 <;> simp [hx, he, Nat.testBit_or, List.find?_cons, noneLeft]

lemma scatterZero (p : List (Nat × Nat)) (hp : separated p = true) : scatter p 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [scatter_at p hp]
  cases p.find? (fun e => e.2.testBit i) <;> simp

lemma scatterAnd (p : List (Nat × Nat)) (hp : separated p = true) (a b : Nat) :
    scatter p (a &&& b) = scatter p a &&& scatter p b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, scatter_at p hp, scatter_at p hp, scatter_at p hp]
  cases p.find? (fun e => e.2.testBit i) <;> simp [Nat.testBit_and]

lemma scatterOr (p : List (Nat × Nat)) (hp : separated p = true) (a b : Nat) :
    scatter p (a ||| b) = scatter p a ||| scatter p b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, scatter_at p hp, scatter_at p hp, scatter_at p hp]
  cases p.find? (fun e => e.2.testBit i) <;> simp [Nat.testBit_or]

lemma scatterXor (p : List (Nat × Nat)) (hp : separated p = true) (a b : Nat) :
    scatter p (a ^^^ b) = scatter p a ^^^ scatter p b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, scatter_at p hp, scatter_at p hp, scatter_at p hp]
  cases p.find? (fun e => e.2.testBit i) <;> simp [Nat.testBit_xor]

lemma scatterOp (p : List (Nat × Nat)) (hp : separated p = true) (d : Bool) (a b : Nat) :
    scatter p (op d a b) = op d (scatter p a) (scatter p b) := by
  cases d
  · exact scatterAnd p hp a b
  · exact scatterOr p hp a b

lemma transportSolution (p : List (ℕ × ℕ)) (hp : separated p = true) {m T q : ℕ} {S : Set ℕ} (h : Sol Z0 m T q S) :
    ∀ {V : Set ℕ}, (∀ a ∈ S, scatter p a ∈ V) → Sol Z0 (scatter p m) (scatter p T) q V := by
  induction h with
  | done ht => exact fun hh => .done (hh _ ht)
  | un ha _ ih =>
    intro V hh
    apply Sol.un (hh _ ha)
    apply ih
    intro w hw
    rcases hw with rfl | hw
    · rw [scatterXor p hp]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hh _ hw)
  | @bi q S d a b ha hb hd _ ih =>
    intro V hh
    apply Sol.bi (hh _ ha) (hh _ hb) (al0 d _ _)
    apply ih
    intro w hw
    rcases hw with rfl | hw
    · rw [scatterOp p hp]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hh _ hw)

def wiresOn (z : Nat) : List Nat := (rawP.map (fun v => v &&& mz z)) ++ [0, mz z]

lemma wireOn {z v : Nat} : v ∈ wiresOn z ↔ v ∈ C (mz z) (WZ [] z) := by
  simp [wiresOn, C, WZ, rawL, eq_comm]
  constructor
  · rintro (hw | h0 | hm)
    · exact Or.inr (Or.inr hw)
    · exact Or.inl h0
    · exact Or.inr (Or.inl hm)
  · rintro (h0 | hm | hw)
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr hm)
    · exact Or.inl hw

lemma transportMinor (p : List (Nat × Nat)) (hp : separated p = true) {a b k : Nat}
    (hm : scatter p (mz a) = mz b) (ht : scatter p (tz a) = tz b)
    (hv : (wiresOn a).all (fun v => decide (scatter p v ∈ wiresOn b)) = true)
    (hb : Imp [] b k) : Imp [] a k := by
  intro q hq h
  apply hb q hq
  have move : ∀ v ∈ C (mz a) (WZ [] a), scatter p v ∈ C (mz b) (WZ [] b) := by
    intro v h
    exact wireOn.mp (of_decide_eq_true (List.all_eq_true.1 hv v (wireOn.mpr h)))
  simpa only [hm,ht] using transportSolution p hp h move

def indices (b : Nat) (xs : List Nat) : List (Nat × Nat) :=
  ((List.range 25).map (fun c => (xs.getD c (2*NN), mz b &&& rawP.getD (c / 5) 0 &&& rawP.getD (5 + c % 5) 0))).filter (fun e => e.2 != 0)

def auto256 : List (Nat × Nat) := indices 256 [316, 576, 317, 676, 590, 318, 319, 320, 676, 618, 310, 520, 548, 676, 311, 312, 313, 562, 676, 314, 646, 660, 322, 676, 321, 676]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma canonicalLive {E : List (Nat × Nat)} {Z q : Nat} (hE : E = [])
    (hs : Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))) :
    ∃ k ≤ q, ∃ t, ∃ S : Finset Nat, (S : Set Nat) ⊆ C (mz Z) (WZ E Z) ∧ Live Z0 (mz Z) (tz Z) k t S ∧ canLive Z S := by
  subst E
  obtain ⟨k,hk,t,S,hw,hl⟩ := hs.live
  by_cases hz : Z = 256
  · subst Z
    by_cases hc : normalizedC S
    · exact ⟨k,hk,t,S,hw,hl,Or.inr hc⟩
    · have hn : signalC 0 ∉ S := fun h => hc (Or.inr h)
      have good : separated auto256 = true := by decide +kernel
      have hm : scatter auto256 (mz 256) = mz 256 := by decide +kernel
      have ht : scatter auto256 (tz 256) = tz 256 := by decide +kernel
      have hr : (wiresOn 256).all (fun a => decide (scatter auto256 a ∈ wiresOn 256 ∧
          (a = signalC 0 ∨ scatter auto256 a ≠ signalC 2))) = true := by decide +kernel
      let V : Set Nat := {a | a ∈ C (mz 256) (WZ [] 256) ∧ a ≠ signalC 2}
      have into : ∀ a ∈ S, scatter auto256 a ∈ V := by
        intro a ha
        obtain ⟨h1,h2⟩ := of_decide_eq_true (List.all_eq_true.1 hr a (wireOn.mpr (hw ha)))
        exact ⟨wireOn.mp h1,h2.resolve_left (fun eq => hn (eq ▸ ha))⟩
      have sol : Sol Z0 (mz 256) (tz 256) k V := by
        simpa only [hm,ht] using transportSolution auto256 good hl.sol into
      obtain ⟨k',hle,t',S',sub,live'⟩ := sol.live
      exact ⟨k',le_trans hle hk,t',S',fun _ h => (sub h).1,live', Or.inr (Or.inl (fun h => (sub h).2 rfl))⟩
  · exact ⟨k,hk,t,S,hw,hl,Or.inl hz⟩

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
  have hEN : E = [] := by
    rcases hE with rfl | ⟨e, he, _⟩
    · rfl
    · simp [six] at he
  obtain ⟨k, hk, t, S, hS, hl, hCan⟩ := canonicalLive hEN (Nat.find_spec hex)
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
    simp only [canonW_ok hrep hCan, Bool.true_and, startv, bR, hhas, hble, Bool.cond_true] at h3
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

def inputs : List ℕ := rawP.map (· &&& mz 0)
def question (i : Fin 5) (j : Fin 5) : List Bool := PEqualNP.Represents.oneEach i j
def answer (i : Fin 5) (j : Fin 5) : Bool := (21612005 : ℕ).testBit (5 * i.val + j.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows : ∀ k : Fin 676, (mz 0).testBit k.val = true →
    ∃ (i : Fin 5) (j : Fin 5), inputs.map (fun x => x.testBit k.val) = question i j ∧
      answer i j = (tz 0).testBit k.val := by decide +kernel

lemma onRows (D : Circuit) (fan : FanInTwo D)
    (right : ∀ (i : Fin 5) (j : Fin 5), D.eval (question i j) = answer i j) :
    Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gs, out⟩ := D
  have sub : ∀ x ∈ inputs, x &&& mz 0 = x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [Nat.and_assoc, Nat.and_self]
  have initial : ∀ x ∈ inputs, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact Or.inl ⟨w, by simpa [rawL] using hw, rfl⟩
  refine ex_sol (mz 0) gs inputs _ initial (Or.inr (Set.mem_insert _ _))
    (Or.inr (Set.mem_insert_of_mem _ rfl)) fan ⟨out, ?_⟩
  have outSub := getD_mem (S := {x | x &&& mz 0 = x}) (ex_sub (mz 0) sub (gs := gs))
    (by simp) out
  have targetSub : tz 0 &&& mz 0 = tz 0 := by simp [tz, nl, Nat.and_assoc]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases active : (mz 0).testBit k = true
  · have within : k < 676 := by
      by_contra! large
      have small : mz 0 < 2 ^ 676 := by decide +kernel
      have off := Nat.testBit_lt_two_pow (lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) large))
      simp [active] at off
    obtain ⟨i, j, hq, ha⟩ := rows ⟨k, within⟩ active
    rw [← getD_map, ex_bit (mz 0) active gs inputs fan, hq]
    exact (right i j).trans ha
  · have off := Bool.eq_false_iff.mpr active
    have left := congrArg (fun n : ℕ => n.testBit k) outSub
    have rhs := congrArg (fun n : ℕ => n.testBit k) targetSub
    simp only [Nat.testBit_and, off, Bool.and_false] at left rhs
    exact left.symm.trans rhs

lemma subset_step (d : Bool) (l c : ℕ) (w : W) (ws : List W) (h : List W → Bool) :
    anySub d l (w :: ws) c h =
    (anySub d l ws (Nat.lor c (sp d l w.s)) (fun s => h (w :: s)) ||
      Nat.beq (Nat.lor c (cov d l ws)) l && anySub d l ws c h) := by
  change Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
    (anySub d l ws c h) _) true (st _ _) = _
  rw [st_eq]
  change Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l ws c h) _) true (anySub d l ws (Nat.lor c (sp d l w.s)) (fun s => h (w :: s))) = _
  cases anySub d l ws (Nat.lor c (sp d l w.s)) (fun s => h (w :: s)) <;>
    cases Nat.beq (Nat.lor c (cov d l ws)) l <;> rfl

lemma subset_nil (d : Bool) (l c : ℕ) (h : List W → Bool) :
    anySub d l [] c h = (Nat.beq c l && h []) := by
  change Bool.rec (motive := fun _ => Bool) false (h []) (Nat.beq c l) = _
  cases Nat.beq c l <;> rfl

lemma subset_witness (d : Bool) (l : ℕ) (ws : List W) :
    ∀ c (f : List W → Bool), anySub d l ws c f = true →
    ∃ r, f r = true ∧ ∀ g : List W → Bool, g r = true → anySub d l ws c g = true := by
  induction ws with
  | nil =>
    intro c f h
    rw [subset_nil, Bool.and_eq_true] at h
    obtain ⟨eq, hit⟩ := h
    exact ⟨[], hit, fun g hg => by simp [subset_nil, eq, hg]⟩
  | cons w ws ih =>
    intro c f h
    rw [subset_step, Bool.or_eq_true] at h
    rcases h with left | right
    · obtain ⟨r, hr, covers⟩ := ih _ (fun s => f (w :: s)) left
      exact ⟨w :: r, hr, fun g hg => by
        rw [subset_step, Bool.or_eq_true]
        exact Or.inl (covers (fun s => g (w :: s)) hg)⟩
    · rw [Bool.and_eq_true] at right
      obtain ⟨eq, right⟩ := right
      obtain ⟨r, hr, covers⟩ := ih _ f right
      exact ⟨r, hr, fun g hg => by
        rw [subset_step, Bool.or_eq_true]
        right
        rw [Bool.and_eq_true]
        exact ⟨eq, covers g hg⟩⟩

noncomputable def launch (Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) (v : List W) : Bool :=
  canonW Z v && startv (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (pL (Q.map fun e => 16 + (K - e.2)))
    K t (pwr [] Z) H ph v

def sector (v : List W) (n : ℕ) : ℕ := (v.foldl (fun h w => h * 97 + w.r) 0) % n

noncomputable def component (Q : List (ℕ × ℕ)) (Z K t H ph n i : ℕ) : Bool :=
  anySub (pos t) (lz Z) (avl (PZ Q) (mz Z) (rawL [])) 0
    (fun v => Nat.beq (sector v n) i && launch Q Z K t H ph v)

lemma chk_at (Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    chk [] Q Z K t H ph =
    anySub (pos t) (lz Z) (avl (PZ Q) (mz Z) (rawL [])) 0 (launch Q Z K t H ph) := by
  simp only [chk, frc_eq, st_eq]
  rfl

lemma components {Q : List (ℕ × ℕ)} {Z K t H ph n : ℕ} (hn : 0 < n)
    (hc : ∀ i < n, component Q Z K t H ph n i = false) : chk [] Q Z K t H ph = false := by
  cases h : chk [] Q Z K t H ph with
  | false => rfl
  | true =>
    rw [chk_at] at h
    obtain ⟨r, yes, all⟩ := subset_witness _ _ _ _ _ h
    have eq := hc (sector r n) (Nat.mod_lt _ hn)
    have test : component Q Z K t H ph n (sector r n) = true :=
      all _ (by simp [yes])
    rw [eq] at test
    contradiction

abbrev bandMask0 : Nat := 26328072917139296674479506920917608079723773850137277813577744383
abbrev bandMask1 : Nat := 5316911983139663491615228241121378304
abbrev bandMask2 : Nat := 5846006549323611672814739330865132078623730171904
abbrev bandMask3 : Nat := 374144419156711147060143317175368453031918731001856
abbrev bandMask4 : Nat := 100433627766186892221372630771322662657637687111424552206336
abbrev bandMask5 : Nat := 411376139330301510538742295639337626245683966408394965837152256
abbrev bandMask6 : Nat := 1532495540865888858358347027150309183618739122183602176
abbrev bandMask7 : Nat := 365375409332725729550921208179070754913983135744
abbrev bandMask8 : Nat := 21778071482940061661655974875633165533184
abbrev bandMask9 : Nat := 4835703278458516698824704
abbrev bandMask10 : Nat := 335976084473603568505060024946920874697756710817678515370999816
abbrev bandMask11 : Nat := 51823754993115213818836622833235751308365714175569527866130432
abbrev bandMask12 : Nat := 8227522788138525764530565506529624357996382872417250024244645888
abbrev bandMask13 : Nat := 6628643964469610155240880897139160441408706685020532478585632
abbrev bandMask14 : Nat := 3304718507122001531209286780476954812699410637626075944812839106
abbrev bandMask15 : Nat := 14398189250095725167604955522982486772980967015091961554262492161
abbrev bandMask16 : Nat := 3213888351475828229855542175601408403312468123382930959499284
abbrev bandMask17 : Nat := 9345116464793677421585525120788177256766758173947857740723781997
abbrev bandMask18 : Nat := 16982956452345619252893981800129430822957015676189420072853962386
abbrev bandMask19 : Nat := 1749970047927744968545982578912845656964561789345479570556494917
abbrev bandMask20 : Nat := 17741977001651079118851731960776671439867609088880270681225380360
abbrev bandMask21 : Nat := 7371520561179775535810472553284268852840307489901378142208
abbrev bandMask22 : Nat := 6836118496039911407306256570755537698622750131604037660417726898
abbrev bandMask23 : Nat := 392318858461667547739736838950479151006397215279002157056
abbrev bandMask24 : Nat := 383123885216472214589586756787577295904684780545900544


structure Prepared where
  l : Nat
  m : Nat
  g : Nat
  budget : Nat
  wires : List W
  kind : Nat

noncomputable def prepare (q : List (Nat × Nat)) (z k : Nat) : Prepared :=
  ⟨lz z, mz z, pL (q.map fun _ => 16), pL (q.map fun e => 16 + (k - e.2)),
    avl (PZ q) (mz z) (rawL []), z⟩

noncomputable def preparedCheck (a : Prepared) (k t h ph : Nat) : Bool :=
  anySub (pos t) a.l a.wires 0
    (fun v => canonW a.kind v && startv a.l a.m a.g a.budget k t 0 h ph v)

noncomputable def preparedPart (a : Prepared) (k t h ph n i : Nat) : Bool :=
  anySub (pos t) a.l a.wires 0 (fun v => Nat.beq (sector v n) i &&
    (canonW a.kind v && startv a.l a.m a.g a.budget k t 0 h ph v))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma check_prepare (q : List (Nat × Nat)) (z k t h ph : Nat) :
    chk [] q z k t h ph = preparedCheck (prepare q z k) k t h ph := by
  rw [chk_at]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma component_prepare (q : List (Nat × Nat)) (z k t h ph n i : Nat) :
    component q z k t h ph n i = preparedPart (prepare q z k) k t h ph n i := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma emptyCuts : ∀ e ∈ ([] : List (Nat × Nat)), Imp [] e.1 e.2 := by simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma extendCuts {z k : Nat} {q : List (Nat × Nat)}
    (hh : Imp [] z k) (rest : ∀ e ∈ q, Imp [] e.1 e.2) : ∀ e ∈ (z,k)::q, Imp [] e.1 e.2 := by
  intro e he
  rcases List.mem_cons.mp he with rfl | hx
  · exact hh
  · exact rest _ hx

deriving instance DecidableEq for W

def wireCode (v : List W) := v.foldl (fun c w => c ||| ((1 : Nat) <<< w.r)) 0
def wiresFor (a : Prepared) (c : Nat) := a.wires.filter (fun w => c.testBit w.r)
noncomputable def eligible (a : Prepared) (k t : Nat) (r : List W) : Bool :=
  canonW a.kind r && (Nat.ble r.length (k + 1 - t) && Nat.beq ((a.budget - sumc r) &&& a.g) a.g)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma eligible_of_start (a : Prepared) (k t h ph : Nat) (r : List W)
    (hy : (canonW a.kind r && startv a.l a.m a.g a.budget k t 0 h ph r) = true) : eligible a k t r = true := by
  simp only [Bool.and_eq_true] at hy
  unfold eligible
  simp only [hy.1, Bool.true_and]
  obtain ⟨_, hy⟩ := hy
  cases hs : Nat.ble r.length (k + 1 - t) <;>
    cases hc : Nat.beq ((a.budget - sumc r) &&& a.g) a.g <;>
    simp_all [eligible, startv, hasP, child, st_eq]

def listed (a : Prepared) (ks : List Nat) (v : List W) : Bool :=
  decide (wireCode v ∈ ks) && decide (v = wiresFor a (wireCode v))

noncomputable def omitted (a : Prepared) (k t : Nat) (ks : List Nat) : Bool :=
  anySub (pos t) a.l a.wires 0 (fun r => eligible a k t r && !(listed a ks r))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma supports_cover (a : Prepared) (k t : Nat) (ks : List Nat) (hc : omitted a k t ks = false)
    (f : List W → Bool) (hf : ∀ r, f r = true → eligible a k t r = true)
    (hr : ks.all (fun c => !(f (wiresFor a c))) = true) :
    anySub (pos t) a.l a.wires 0 f = false := by
  cases ev : anySub (pos t) a.l a.wires 0 f with
  | false => rfl
  | true =>
    obtain ⟨r, yes, all⟩ := subset_witness _ _ _ _ _ ev
    have hg : listed a ks r = true := by
      cases eq : listed a ks r with
      | true => rfl
      | false =>
        have bad := all (fun r => eligible a k t r && !(listed a ks r)) (by simp [hf r yes, eq])
        change omitted a k t ks = true at bad
        rw [hc] at bad
        contradiction
    simp only [listed, Bool.and_eq_true, decide_eq_true_eq] at hg
    have no := List.all_eq_true.mp hr (wireCode r) hg.1
    have yes' : f (wiresFor a (wireCode r)) = true := (congrArg f hg.2.symm).trans yes
    simp [yes'] at no

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma bySupports (a : Prepared) (k t h ph : Nat) (ks : List Nat) (hc : omitted a k t ks = false)
    (hr : ks.all (fun c => !(canonW a.kind (wiresFor a c) && startv a.l a.m a.g a.budget k t 0 h ph (wiresFor a c))) = true) :
    preparedCheck a k t h ph = false :=
  supports_cover a k t ks hc _ (eligible_of_start a k t h ph) hr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma byParts (a : Prepared) (k t h ph n i : Nat) (ks : List Nat) (hc : omitted a k t ks = false)
    (hr : ks.all (fun c => !(Nat.beq (sector (wiresFor a c) n) i &&
        (canonW a.kind (wiresFor a c) && startv a.l a.m a.g a.budget k t 0 h ph (wiresFor a c)))) = true) :
    preparedPart a k t h ph n i = false :=
  supports_cover a k t ks hc _ (fun r hr => eligible_of_start a k t h ph r (by
    change (Nat.beq (sector r n) i && (canonW a.kind r && startv a.l a.m a.g a.budget k t 0 h ph r)) = true at hr
    exact (Bool.and_eq_true_iff.mp hr).2)) hr

def q_101 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_101 : Imp [] 101 6 :=
  imp_okE (e := (101,6)) (E := []) (Q := q_101) (Or.inl rfl) (by decide +kernel) (by simp [q_101])
def tr_297 : List (Nat × Nat) := indices 101 [676, 676, 676, 676, 676, 676, 676, 314, 313, 562, 676, 676, 676, 676, 676, 676, 676, 590, 576, 317, 676, 676, 321, 660, 322, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_297 : Imp [] 297 6 := transportMinor tr_297 (by decide +kernel) (a:=297) (b:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_101
def q_329 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_329 : Imp [] 329 6 :=
  imp_okE (e := (329,6)) (E := []) (Q := q_329) (Or.inl rfl) (by decide +kernel) (by simp [q_329])
def tr_393 : List (Nat × Nat) := indices 101 [676, 676, 676, 676, 676, 676, 676, 312, 313, 562, 676, 676, 676, 676, 676, 676, 676, 646, 660, 322, 676, 676, 316, 576, 317, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_393 : Imp [] 393 6 := transportMinor tr_393 (by decide +kernel) (a:=393) (b:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_101
def q_281 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_281 : Imp [] 281 5 :=
  imp_okE (e := (281,5)) (E := []) (Q := q_281) (Or.inl rfl) (by decide +kernel) (by simp [q_281])
def tr_269 : List (Nat × Nat) := indices 281 [676, 676, 676, 676, 676, 314, 312, 313, 676, 562, 321, 646, 660, 676, 322, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_269 : Imp [] 269 5 := transportMinor tr_269 (by decide +kernel) (a:=269) (b:=281) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_281
def q_346 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_346 : Imp [] 346 4 :=
  imp_okE (e := (346,4)) (E := []) (Q := q_346) (Or.inl rfl) (by decide +kernel) (by simp [q_346])
def tr_301 : List (Nat × Nat) := indices 346 [314, 676, 313, 676, 562, 676, 676, 676, 676, 676, 321, 676, 660, 676, 322, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_301 : Imp [] 301 4 := transportMinor tr_301 (by decide +kernel) (a:=301) (b:=346) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_346
def q_265 : List (ℕ × ℕ) := [(297, 6), (329, 6), (393, 6), (269, 5), (281, 5), (301, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_265 : Imp [] 265 7 :=
  imp_okE (e := (265,7)) (E := []) (Q := q_265) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_297 (extendCuts rect_329 (extendCuts rect_393 (extendCuts rect_269 (extendCuts rect_281 (extendCuts rect_301 (emptyCuts)))))))
def tr_262 : List (Nat × Nat) := indices 265 [676, 676, 676, 676, 676, 318, 319, 320, 676, 618, 310, 520, 548, 676, 311, 676, 676, 676, 676, 676, 646, 660, 322, 676, 321, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_262 : Imp [] 262 7 := transportMinor tr_262 (by decide +kernel) (a:=262) (b:=265) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_265
def q_116 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_116 : Imp [] 116 6 :=
  imp_okE (e := (116,6)) (E := []) (Q := q_116) (Or.inl rfl) (by decide +kernel) (by simp [q_116])
def tr_771 : List (Nat × Nat) := indices 116 [676, 676, 316, 575, 589, 676, 676, 318, 319, 617, 676, 676, 676, 676, 676, 676, 676, 645, 659, 321, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_771 : Imp [] 771 6 := transportMinor tr_771 (by decide +kernel) (a:=771) (b:=116) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_116
def tr_263 : List (Nat × Nat) := indices 281 [676, 676, 676, 676, 676, 320, 318, 319, 676, 618, 322, 646, 660, 676, 321, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_263 : Imp [] 263 5 := transportMinor tr_263 (by decide +kernel) (a:=263) (b:=281) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_281
def q_323 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_323 : Imp [] 323 5 :=
  imp_okE (e := (323,5)) (E := []) (Q := q_323) (Or.inl rfl) (by decide +kernel) (by simp [q_323])
def tr_295 : List (Nat × Nat) := indices 346 [320, 676, 319, 676, 618, 676, 676, 676, 676, 676, 322, 676, 660, 676, 321, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_295 : Imp [] 295 4 := transportMinor tr_295 (by decide +kernel) (a:=295) (b:=346) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_346
def tr_327 : List (Nat × Nat) := indices 346 [306, 676, 304, 676, 618, 676, 676, 676, 676, 676, 308, 676, 646, 676, 307, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_327 : Imp [] 327 4 := transportMinor tr_327 (by decide +kernel) (a:=327) (b:=346) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_346
def tr_331 : List (Nat × Nat) := indices 346 [303, 676, 302, 676, 590, 676, 676, 676, 676, 676, 308, 676, 646, 676, 307, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_331 : Imp [] 331 4 := transportMinor tr_331 (by decide +kernel) (a:=331) (b:=346) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_346
def q_259 : List (ℕ × ℕ) := [(771, 6), (263, 5), (323, 5), (295, 4), (327, 4), (331, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_259 : Imp [] 259 7 :=
  imp_okE (e := (259,7)) (E := []) (Q := q_259) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_771 (extendCuts rect_263 (extendCuts rect_323 (extendCuts rect_295 (extendCuts rect_327 (extendCuts rect_331 (emptyCuts)))))))
def tr_268 : List (Nat × Nat) := indices 259 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 310, 520, 548, 676, 311, 312, 313, 562, 676, 314, 646, 660, 322, 676, 321, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_268 : Imp [] 268 7 := transportMinor tr_268 (by decide +kernel) (a:=268) (b:=259) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_259
def tr_308 : List (Nat × Nat) := indices 101 [676, 676, 676, 676, 676, 676, 676, 277, 278, 616, 676, 676, 676, 676, 676, 676, 676, 518, 546, 269, 676, 676, 271, 560, 272, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_308 : Imp [] 308 6 := transportMinor tr_308 (by decide +kernel) (a:=308) (b:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_101
def tr_278 : List (Nat × Nat) := indices 281 [676, 676, 676, 676, 676, 276, 277, 278, 676, 616, 268, 518, 546, 676, 269, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_278 : Imp [] 278 5 := transportMinor tr_278 (by decide +kernel) (a:=278) (b:=281) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_281
def tr_340 : List (Nat × Nat) := indices 323 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 269, 676, 546, 676, 268, 272, 676, 560, 676, 270, 616, 676, 278, 676, 276, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_340 : Imp [] 340 5 := transportMinor tr_340 (by decide +kernel) (a:=340) (b:=323) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_323
def tr_309 : List (Nat × Nat) := indices 346 [271, 676, 272, 676, 560, 676, 676, 676, 676, 676, 277, 676, 616, 676, 278, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_309 : Imp [] 309 4 := transportMinor tr_309 (by decide +kernel) (a:=309) (b:=346) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_346
def q_806 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_806 : Imp [] 806 4 :=
  imp_okE (e := (806,4)) (E := []) (Q := q_806) (Or.inl rfl) (by decide +kernel) (by simp [q_806])
def tr_310 : List (Nat × Nat) := indices 806 [676, 518, 277, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 269, 616, 676, 676, 676, 546, 278, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_310 : Imp [] 310 4 := transportMinor tr_310 (by decide +kernel) (a:=310) (b:=806) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_806
def tr_341 : List (Nat × Nat) := indices 346 [270, 676, 272, 676, 560, 676, 676, 676, 676, 676, 276, 676, 616, 676, 278, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_341 : Imp [] 341 4 := transportMinor tr_341 (by decide +kernel) (a:=341) (b:=346) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_346
def q_276 : List (ℕ × ℕ) := [(308, 6), (278, 5), (340, 5), (309, 4), (310, 4), (341, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_276 : Imp [] 276 7 :=
  imp_okE (e := (276,7)) (E := []) (Q := q_276) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_308 (extendCuts rect_278 (extendCuts rect_340 (extendCuts rect_309 (extendCuts rect_310 (extendCuts rect_341 (emptyCuts)))))))
def tr_292 : List (Nat × Nat) := indices 265 [676, 676, 676, 676, 676, 314, 311, 321, 676, 618, 313, 520, 660, 676, 319, 676, 676, 676, 676, 676, 562, 548, 322, 676, 320, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_292 : Imp [] 292 7 := transportMinor tr_292 (by decide +kernel) (a:=292) (b:=265) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_265
def tr_388 : List (Nat × Nat) := indices 259 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 313, 520, 660, 676, 319, 312, 310, 646, 676, 318, 562, 548, 322, 676, 320, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_388 : Imp [] 388 7 := transportMinor tr_388 (by decide +kernel) (a:=388) (b:=259) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_259
def tr_772 : List (Nat × Nat) := indices 276 [313, 519, 319, 676, 659, 312, 310, 318, 676, 645, 676, 676, 676, 676, 676, 314, 311, 617, 676, 321, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_772 : Imp [] 772 7 := transportMinor tr_772 (by decide +kernel) (a:=772) (b:=276) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_276
def tr_293 : List (Nat × Nat) := indices 329 [676, 676, 676, 676, 676, 313, 676, 314, 676, 562, 319, 676, 618, 676, 320, 676, 676, 676, 676, 676, 660, 676, 321, 676, 322, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_293 : Imp [] 293 6 := transportMinor tr_293 (by decide +kernel) (a:=293) (b:=329) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_329
def tr_294 : List (Nat × Nat) := indices 101 [676, 676, 676, 676, 676, 676, 676, 320, 319, 618, 676, 676, 676, 676, 676, 676, 676, 548, 520, 311, 676, 676, 322, 660, 321, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_294 : Imp [] 294 6 := transportMinor tr_294 (by decide +kernel) (a:=294) (b:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_101
def tr_325 : List (Nat × Nat) := indices 329 [676, 676, 676, 676, 676, 298, 676, 300, 676, 562, 304, 676, 618, 676, 306, 676, 676, 676, 676, 676, 646, 676, 307, 676, 308, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_325 : Imp [] 325 6 := transportMinor tr_325 (by decide +kernel) (a:=325) (b:=329) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_329
def tr_326 : List (Nat × Nat) := indices 329 [676, 676, 676, 676, 676, 296, 676, 297, 676, 548, 304, 676, 618, 676, 306, 676, 676, 676, 676, 676, 646, 676, 307, 676, 308, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_326 : Imp [] 326 6 := transportMinor tr_326 (by decide +kernel) (a:=326) (b:=329) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_329
def tr_396 : List (Nat × Nat) := indices 116 [676, 676, 310, 520, 548, 676, 676, 312, 313, 562, 676, 676, 676, 676, 676, 676, 676, 646, 660, 322, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_396 : Imp [] 396 6 := transportMinor tr_396 (by decide +kernel) (a:=396) (b:=116) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_116
def tr_774 : List (Nat × Nat) := indices 101 [676, 676, 676, 676, 676, 676, 676, 318, 319, 617, 676, 676, 676, 676, 676, 676, 676, 645, 659, 321, 676, 676, 310, 519, 311, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_774 : Imp [] 774 6 := transportMinor tr_774 (by decide +kernel) (a:=774) (b:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_101
def q_260 : List (ℕ × ℕ) := [(262, 7), (268, 7), (276, 7), (292, 7), (388, 7), (772, 7), (293, 6), (294, 6), (308, 6), (325, 6), (326, 6), (396, 6), (774, 6), (263, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_260_0_0 : chk [] q_260 260 8 0 bandMask0 1 = false := by decide +kernel
def m_260_0 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_260_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_260 260 8 0 p.1 p.2 = false := by
  refine ⟨m_260_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_260_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_260_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_260_1_0 : chk [] q_260 260 8 1 5916555353806427613208366596889649413517023156378190456663328487 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_260_1_1 : chk [] q_260 260 8 1 20411517563332869061271140324027958666206750693759087356914415896 1 = false := by decide +kernel
def m_260_1 : List (ℕ × ℕ) := [(5916555353806427613208366596889649413517023156378190456663328487, 0), (20411517563332869061271140324027958666206750693759087356914415896, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_260_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_260 260 8 1 p.1 p.2 = false := by
  refine ⟨m_260_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_260_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_260_1_0
  · exact chk_260_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_260_2_0 : chk [] q_260 260 8 2 bandMask0 1 = false := by decide +kernel
def m_260_2 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_260_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_260 260 8 2 p.1 p.2 = false := by
  refine ⟨m_260_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_260_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_260_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_260_3_0 : chk [] q_260 260 8 3 bandMask0 1 = false := by decide +kernel
def m_260_3 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_260_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_260 260 8 3 p.1 p.2 = false := by
  refine ⟨m_260_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_260_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_260_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_260_4_0 : chk [] q_260 260 8 4 bandMask0 1 = false := by decide +kernel
def m_260_4 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_260_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_260 260 8 4 p.1 p.2 = false := by
  refine ⟨m_260_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_260_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_260_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_260_5_0 : chk [] q_260 260 8 5 bandMask0 1 = false := by decide +kernel
def m_260_5 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_260_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_260 260 8 5 p.1 p.2 = false := by
  refine ⟨m_260_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_260_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_260_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_260_6_0 : chk [] q_260 260 8 6 bandMask0 1 = false := by decide +kernel
def m_260_6 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_260_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_260 260 8 6 p.1 p.2 = false := by
  refine ⟨m_260_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_260_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_260_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_260_7_0 : chk [] q_260 260 8 7 bandMask0 1 = false := by decide +kernel
def m_260_7 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_260_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_260 260 8 7 p.1 p.2 = false := by
  refine ⟨m_260_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_260_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_260_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_260_8_0 : chk [] q_260 260 8 8 bandMask0 1 = false := by decide +kernel
def m_260_8 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_260_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_260 260 8 8 p.1 p.2 = false := by
  refine ⟨m_260_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_260_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_260_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_260 : Imp [] 260 9 := by
  apply imp_of (Q := q_260) (Or.inl rfl) (by decide +kernel) (by decide) (by exact extendCuts rect_262 (extendCuts rect_268 (extendCuts rect_276 (extendCuts rect_292 (extendCuts rect_388 (extendCuts rect_772 (extendCuts rect_293 (extendCuts rect_294 (extendCuts rect_308 (extendCuts rect_325 (extendCuts rect_326 (extendCuts rect_396 (extendCuts rect_774 (extendCuts rect_263 (emptyCuts)))))))))))))))
  right
  intro t ht
  interval_cases t
  · exact grade_260_0
  · exact grade_260_1
  · exact grade_260_2
  · exact grade_260_3
  · exact grade_260_4
  · exact grade_260_5
  · exact grade_260_6
  · exact grade_260_7
  · exact grade_260_8
def tr_257 : List (Nat × Nat) := indices 260 [316, 576, 317, 676, 590, 318, 319, 320, 676, 618, 676, 676, 676, 676, 676, 312, 313, 562, 676, 314, 646, 660, 322, 676, 321, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_257 : Imp [] 257 9 := transportMinor tr_257 (by decide +kernel) (a:=257) (b:=260) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_260
def tr_73 : List (Nat × Nat) := indices 265 [676, 676, 676, 676, 676, 326, 329, 328, 676, 562, 330, 604, 590, 676, 331, 676, 676, 676, 676, 676, 646, 674, 335, 676, 336, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_73 : Imp [] 73 7 := transportMinor tr_73 (by decide +kernel) (a:=73) (b:=265) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_265
def q_180 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_180 : Imp [] 180 5 :=
  imp_okE (e := (180,5)) (E := []) (Q := q_180) (Or.inl rfl) (by decide +kernel) (by simp [q_180])
def tr_102 : List (Nat × Nat) := indices 180 [676, 674, 676, 534, 632, 676, 335, 676, 325, 618, 676, 676, 676, 676, 676, 676, 336, 676, 548, 334, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_102 : Imp [] 102 5 := transportMinor tr_102 (by decide +kernel) (a:=102) (b:=180) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_180
def tr_198 : List (Nat × Nat) := indices 180 [676, 632, 676, 534, 674, 676, 332, 676, 324, 646, 676, 676, 676, 676, 676, 676, 334, 676, 548, 336, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_198 : Imp [] 198 5 := transportMinor tr_198 (by decide +kernel) (a:=198) (b:=180) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_180
def tr_582 : List (Nat × Nat) := indices 180 [676, 533, 676, 631, 673, 676, 324, 676, 332, 645, 676, 676, 676, 676, 676, 676, 325, 676, 617, 335, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_582 : Imp [] 582 5 := transportMinor tr_582 (by decide +kernel) (a:=582) (b:=180) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_180
def tr_334 : List (Nat × Nat) := indices 346 [297, 676, 296, 676, 548, 676, 676, 676, 676, 676, 307, 676, 646, 676, 308, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_334 : Imp [] 334 4 := transportMinor tr_334 (by decide +kernel) (a:=334) (b:=346) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_346
def q_70 : List (ℕ × ℕ) := [(326, 6), (102, 5), (198, 5), (582, 5), (327, 4), (334, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_70 : Imp [] 70 7 :=
  imp_okE (e := (70,7)) (E := []) (Q := q_70) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_326 (extendCuts rect_102 (extendCuts rect_198 (extendCuts rect_582 (extendCuts rect_327 (extendCuts rect_334 (emptyCuts)))))))
def tr_74 : List (Nat × Nat) := indices 70 [324, 676, 325, 534, 548, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 330, 676, 590, 604, 331, 646, 676, 335, 674, 336, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_74 : Imp [] 74 7 := transportMinor tr_74 (by decide +kernel) (a:=74) (b:=70) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_70
def tr_76 : List (Nat × Nat) := indices 259 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 324, 534, 548, 676, 325, 326, 329, 562, 676, 328, 646, 674, 336, 676, 335, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_76 : Imp [] 76 7 := transportMinor tr_76 (by decide +kernel) (a:=76) (b:=259) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_259
def tr_88 : List (Nat × Nat) := indices 259 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 255, 529, 543, 676, 254, 258, 259, 557, 676, 256, 585, 599, 261, 676, 260, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_88 : Imp [] 88 7 := transportMinor tr_88 (by decide +kernel) (a:=88) (b:=259) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_259
def tr_778 : List (Nat × Nat) := indices 180 [676, 519, 676, 575, 659, 676, 310, 676, 316, 645, 676, 676, 676, 676, 676, 676, 311, 676, 589, 321, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_778 : Imp [] 778 5 := transportMinor tr_778 (by decide +kernel) (a:=778) (b:=180) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_180
def tr_834 : List (Nat × Nat) := indices 281 [676, 676, 676, 676, 676, 296, 302, 304, 676, 645, 297, 589, 617, 676, 307, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_834 : Imp [] 834 5 := transportMinor tr_834 (by decide +kernel) (a:=834) (b:=281) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_281
def tr_775 : List (Nat × Nat) := indices 806 [676, 645, 318, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 321, 617, 676, 676, 676, 659, 319, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_775 : Imp [] 775 4 := transportMinor tr_775 (by decide +kernel) (a:=775) (b:=806) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_806
def tr_790 : List (Nat × Nat) := indices 346 [268, 676, 269, 676, 517, 676, 676, 676, 676, 676, 276, 676, 615, 676, 277, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_790 : Imp [] 790 4 := transportMinor tr_790 (by decide +kernel) (a:=790) (b:=346) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_346
def q_770 : List (ℕ × ℕ) := [(771, 6), (774, 6), (778, 5), (834, 5), (775, 4), (790, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_770 : Imp [] 770 7 :=
  imp_okE (e := (770,7)) (E := []) (Q := q_770) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_771 (extendCuts rect_774 (extendCuts rect_778 (extendCuts rect_834 (extendCuts rect_775 (extendCuts rect_790 (emptyCuts)))))))
def tr_104 : List (Nat × Nat) := indices 770 [335, 674, 336, 676, 676, 676, 676, 676, 676, 676, 325, 534, 548, 676, 676, 328, 329, 562, 676, 676, 590, 604, 331, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_104 : Imp [] 104 7 := transportMinor tr_104 (by decide +kernel) (a:=104) (b:=770) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_770
def tr_200 : List (Nat × Nat) := indices 770 [330, 604, 331, 676, 676, 676, 676, 676, 676, 676, 324, 534, 548, 676, 676, 326, 329, 562, 676, 676, 646, 674, 336, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_200 : Imp [] 200 7 := transportMinor tr_200 (by decide +kernel) (a:=200) (b:=770) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_770
def q_584 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_584 : Imp [] 584 6 :=
  imp_okE (e := (584,6)) (E := []) (Q := q_584) (Or.inl rfl) (by decide +kernel) (by simp [q_584])
def tr_105 : List (Nat × Nat) := indices 101 [676, 676, 676, 676, 676, 676, 676, 328, 329, 562, 676, 676, 676, 676, 676, 676, 676, 590, 604, 331, 676, 676, 335, 674, 336, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_105 : Imp [] 105 6 := transportMinor tr_105 (by decide +kernel) (a:=105) (b:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_101
def tr_120 : List (Nat × Nat) := indices 116 [676, 676, 255, 529, 543, 676, 676, 258, 259, 557, 676, 676, 676, 676, 676, 676, 676, 585, 599, 261, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_120 : Imp [] 120 6 := transportMinor tr_120 (by decide +kernel) (a:=120) (b:=116) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_116
def tr_201 : List (Nat × Nat) := indices 101 [676, 676, 676, 676, 676, 676, 676, 326, 329, 562, 676, 676, 676, 676, 676, 676, 676, 646, 674, 336, 676, 676, 330, 604, 331, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_201 : Imp [] 201 6 := transportMinor tr_201 (by decide +kernel) (a:=201) (b:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_101
def tr_204 : List (Nat × Nat) := indices 116 [676, 676, 324, 534, 548, 676, 676, 326, 329, 562, 676, 676, 676, 676, 676, 676, 676, 646, 674, 336, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_204 : Imp [] 204 6 := transportMinor tr_204 (by decide +kernel) (a:=204) (b:=116) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_116
def tr_330 : List (Nat × Nat) := indices 329 [676, 676, 676, 676, 676, 296, 676, 297, 676, 548, 302, 676, 590, 676, 303, 676, 676, 676, 676, 676, 646, 676, 307, 676, 308, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_330 : Imp [] 330 6 := transportMinor tr_330 (by decide +kernel) (a:=330) (b:=329) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_329
def tr_77 : List (Nat × Nat) := indices 281 [676, 676, 676, 676, 676, 328, 326, 329, 676, 562, 335, 646, 674, 676, 336, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_77 : Imp [] 77 5 := transportMinor tr_77 (by decide +kernel) (a:=77) (b:=281) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_281
def q_72 : List (ℕ × ℕ) := [(73, 7), (74, 7), (76, 7), (88, 7), (104, 7), (200, 7), (584, 6), (105, 6), (120, 6), (201, 6), (204, 6), (329, 6), (330, 6), (77, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_72_0_0 : chk [] q_72 72 8 0 bandMask0 1 = false := by decide +kernel
def m_72_0 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_72_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_72 72 8 0 p.1 p.2 = false := by
  refine ⟨m_72_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_72_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_72_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_72_1_0 : chk [] q_72 72 8 1 8569141223701340348980817872731439438068090011734742800565652643 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_72_1_1 : chk [] q_72 72 8 1 17758931693437956325498689048186168641655683838402535013012091740 1 = false := by decide +kernel
def m_72_1 : List (ℕ × ℕ) := [(8569141223701340348980817872731439438068090011734742800565652643, 0), (17758931693437956325498689048186168641655683838402535013012091740, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_72_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_72 72 8 1 p.1 p.2 = false := by
  refine ⟨m_72_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_72_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_72_1_0
  · exact chk_72_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_72_2_0 : chk [] q_72 72 8 2 16389405968096306354782368153273674791267741417091296814079836813 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_72_2_1 : chk [] q_72 72 8 2 9938666949042990319697138767643933288456032433045980999497907570 0 = false := by decide +kernel
def m_72_2 : List (ℕ × ℕ) := [(16389405968096306354782368153273674791267741417091296814079836813, 1), (9938666949042990319697138767643933288456032433045980999497907570, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_72_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_72 72 8 2 p.1 p.2 = false := by
  refine ⟨m_72_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_72_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_72_2_0
  · exact chk_72_2_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_72_3_0 : chk [] q_72 72 8 3 bandMask0 1 = false := by decide +kernel
def m_72_3 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_72_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_72 72 8 3 p.1 p.2 = false := by
  refine ⟨m_72_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_72_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_72_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_72_4_0 : chk [] q_72 72 8 4 bandMask0 1 = false := by decide +kernel
def m_72_4 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_72_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_72 72 8 4 p.1 p.2 = false := by
  refine ⟨m_72_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_72_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_72_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_72_5_0 : chk [] q_72 72 8 5 bandMask0 1 = false := by decide +kernel
def m_72_5 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_72_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_72 72 8 5 p.1 p.2 = false := by
  refine ⟨m_72_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_72_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_72_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_72_6_0 : chk [] q_72 72 8 6 bandMask0 1 = false := by decide +kernel
def m_72_6 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_72_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_72 72 8 6 p.1 p.2 = false := by
  refine ⟨m_72_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_72_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_72_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_72_7_0 : chk [] q_72 72 8 7 bandMask0 1 = false := by decide +kernel
def m_72_7 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_72_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_72 72 8 7 p.1 p.2 = false := by
  refine ⟨m_72_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_72_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_72_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_72_8_0 : chk [] q_72 72 8 8 bandMask0 1 = false := by decide +kernel
def m_72_8 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_72_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_72 72 8 8 p.1 p.2 = false := by
  refine ⟨m_72_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_72_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_72_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_72 : Imp [] 72 9 := by
  apply imp_of (Q := q_72) (Or.inl rfl) (by decide +kernel) (by decide) (by exact extendCuts rect_73 (extendCuts rect_74 (extendCuts rect_76 (extendCuts rect_88 (extendCuts rect_104 (extendCuts rect_200 (extendCuts rect_584 (extendCuts rect_105 (extendCuts rect_120 (extendCuts rect_201 (extendCuts rect_204 (extendCuts rect_329 (extendCuts rect_330 (extendCuts rect_77 (emptyCuts)))))))))))))))
  right
  intro t ht
  interval_cases t
  · exact grade_72_0
  · exact grade_72_1
  · exact grade_72_2
  · exact grade_72_3
  · exact grade_72_4
  · exact grade_72_5
  · exact grade_72_6
  · exact grade_72_7
  · exact grade_72_8
def tr_258 : List (Nat × Nat) := indices 72 [316, 676, 317, 576, 590, 318, 676, 320, 319, 618, 310, 676, 548, 520, 311, 676, 676, 676, 676, 676, 646, 676, 322, 660, 321, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_258 : Imp [] 258 9 := transportMinor tr_258 (by decide +kernel) (a:=258) (b:=72) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_72
def tr_264 : List (Nat × Nat) := indices 72 [310, 676, 311, 520, 548, 312, 676, 314, 313, 562, 316, 676, 590, 576, 317, 676, 676, 676, 676, 676, 646, 676, 321, 660, 322, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_264 : Imp [] 264 9 := transportMinor tr_264 (by decide +kernel) (a:=264) (b:=72) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_72
def tr_305 : List (Nat × Nat) := indices 101 [676, 676, 676, 676, 676, 676, 676, 271, 272, 560, 676, 676, 676, 676, 676, 676, 676, 574, 588, 275, 676, 676, 277, 616, 278, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_305 : Imp [] 305 6 := transportMinor tr_305 (by decide +kernel) (a:=305) (b:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_101
def tr_306 : List (Nat × Nat) := indices 116 [676, 676, 275, 574, 588, 676, 676, 278, 277, 616, 676, 676, 676, 676, 676, 676, 676, 546, 518, 269, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_306 : Imp [] 306 6 := transportMinor tr_306 (by decide +kernel) (a:=306) (b:=116) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_116
def tr_312 : List (Nat × Nat) := indices 116 [676, 676, 241, 515, 543, 676, 676, 244, 243, 557, 676, 676, 676, 676, 676, 676, 676, 585, 571, 247, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_312 : Imp [] 312 6 := transportMinor tr_312 (by decide +kernel) (a:=312) (b:=116) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_116
def q_368 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_368 : Imp [] 368 5 :=
  imp_okE (e := (368,5)) (E := []) (Q := q_368) (Or.inl rfl) (by decide +kernel) (by simp [q_368])
def q_304 : List (ℕ × ℕ) := [(305, 6), (306, 6), (308, 6), (312, 6), (368, 5), (309, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_304_0_0 : chk [] q_304 304 7 0 bandMask0 1 = false := by decide +kernel
def m_304_0 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_304_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_304 304 7 0 p.1 p.2 = false := by
  refine ⟨m_304_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_304_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_304_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_304_1_0 : chk [] q_304 304 7 1 7299772219874173041366913121483757378565221534112599409532549270 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_304_1_1 : chk [] q_304 304 7 1 19028300697265123633112593799433850701158552316024678404045195113 0 = false := by decide +kernel
def m_304_1 : List (ℕ × ℕ) := [(7299772219874173041366913121483757378565221534112599409532549270, 1), (19028300697265123633112593799433850701158552316024678404045195113, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_304_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_304 304 7 1 p.1 p.2 = false := by
  refine ⟨m_304_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_304_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_304_1_0
  · exact chk_304_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_304_2_0 : chk [] q_304 304 7 2 bandMask0 1 = false := by decide +kernel
def m_304_2 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_304_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_304 304 7 2 p.1 p.2 = false := by
  refine ⟨m_304_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_304_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_304_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_304_3_0 : chk [] q_304 304 7 3 bandMask0 1 = false := by decide +kernel
def m_304_3 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_304_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_304 304 7 3 p.1 p.2 = false := by
  refine ⟨m_304_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_304_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_304_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_304_4_0 : chk [] q_304 304 7 4 bandMask0 1 = false := by decide +kernel
def m_304_4 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_304_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_304 304 7 4 p.1 p.2 = false := by
  refine ⟨m_304_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_304_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_304_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_304_5_0 : chk [] q_304 304 7 5 bandMask0 1 = false := by decide +kernel
def m_304_5 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_304_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_304 304 7 5 p.1 p.2 = false := by
  refine ⟨m_304_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_304_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_304_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_304_6_0 : chk [] q_304 304 7 6 bandMask0 1 = false := by decide +kernel
def m_304_6 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_304_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_304 304 7 6 p.1 p.2 = false := by
  refine ⟨m_304_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_304_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_304_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_304_7_0 : chk [] q_304 304 7 7 bandMask0 1 = false := by decide +kernel
def m_304_7 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_304_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_304 304 7 7 p.1 p.2 = false := by
  refine ⟨m_304_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_304_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_304_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_304 : Imp [] 304 8 := by
  apply imp_of (Q := q_304) (Or.inl rfl) (by decide +kernel) (by decide) (by exact extendCuts rect_305 (extendCuts rect_306 (extendCuts rect_308 (extendCuts rect_312 (extendCuts rect_368 (extendCuts rect_309 (emptyCuts)))))))
  right
  intro t ht
  interval_cases t
  · exact grade_304_0
  · exact grade_304_1
  · exact grade_304_2
  · exact grade_304_3
  · exact grade_304_4
  · exact grade_304_5
  · exact grade_304_6
  · exact grade_304_7
def tr_273 : List (Nat × Nat) := indices 276 [274, 574, 275, 676, 588, 276, 277, 278, 676, 616, 676, 676, 676, 676, 676, 270, 271, 560, 676, 272, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_273 : Imp [] 273 7 := transportMinor tr_273 (by decide +kernel) (a:=273) (b:=276) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_276
def tr_274 : List (Nat × Nat) := indices 259 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 275, 574, 588, 676, 274, 278, 277, 616, 676, 276, 546, 518, 269, 676, 268, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_274 : Imp [] 274 7 := transportMinor tr_274 (by decide +kernel) (a:=274) (b:=259) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_259
def tr_280 : List (Nat × Nat) := indices 259 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 241, 515, 543, 676, 240, 244, 243, 557, 676, 242, 585, 571, 247, 676, 246, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_280 : Imp [] 280 7 := transportMinor tr_280 (by decide +kernel) (a:=280) (b:=259) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_259
def q_336 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_336 : Imp [] 336 6 :=
  imp_okE (e := (336,6)) (E := []) (Q := q_336) (Or.inl rfl) (by decide +kernel) (by simp [q_336])
def q_400 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_400 : Imp [] 400 5 :=
  imp_okE (e := (400,5)) (E := []) (Q := q_400) (Or.inl rfl) (by decide +kernel) (by simp [q_400])
def tr_784 : List (Nat × Nat) := indices 400 [274, 587, 676, 676, 573, 268, 269, 676, 676, 517, 276, 615, 676, 676, 277, 270, 272, 676, 676, 271, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_784 : Imp [] 784 5 := transportMinor tr_784 (by decide +kernel) (a:=784) (b:=400) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_400
def q_272 : List (ℕ × ℕ) := [(304, 8), (273, 7), (274, 7), (276, 7), (280, 7), (336, 6), (305, 6), (306, 6), (308, 6), (312, 6), (400, 5), (784, 5), (278, 5), (281, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_272_0_0 : chk [] q_272 272 8 0 bandMask0 1 = false := by decide +kernel
def m_272_0 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_272_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_272 272 8 0 p.1 p.2 = false := by
  refine ⟨m_272_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_272_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_272_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_272_1_0 : chk [] q_272 272 8 1 10996513834424090620977394642772576509394249876394070549580219469 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_272_1_1 : chk [] q_272 272 8 1 15331559082715206053502112278145031570329523973743207263997524914 1 = false := by decide +kernel
def m_272_1 : List (ℕ × ℕ) := [(10996513834424090620977394642772576509394249876394070549580219469, 0), (15331559082715206053502112278145031570329523973743207263997524914, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_272_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_272 272 8 1 p.1 p.2 = false := by
  refine ⟨m_272_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_272_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_272_1_0
  · exact chk_272_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_272_2_0 : chk [] q_272 272 8 2 bandMask0 1 = false := by decide +kernel
def m_272_2 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_272_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_272 272 8 2 p.1 p.2 = false := by
  refine ⟨m_272_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_272_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_272_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_272_3_0 : chk [] q_272 272 8 3 bandMask0 1 = false := by decide +kernel
def m_272_3 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_272_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_272 272 8 3 p.1 p.2 = false := by
  refine ⟨m_272_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_272_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_272_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_272_4_0 : chk [] q_272 272 8 4 bandMask0 1 = false := by decide +kernel
def m_272_4 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_272_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_272 272 8 4 p.1 p.2 = false := by
  refine ⟨m_272_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_272_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_272_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_272_5_0 : chk [] q_272 272 8 5 bandMask0 1 = false := by decide +kernel
def m_272_5 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_272_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_272 272 8 5 p.1 p.2 = false := by
  refine ⟨m_272_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_272_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_272_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_272_6_0 : chk [] q_272 272 8 6 bandMask0 1 = false := by decide +kernel
def m_272_6 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_272_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_272 272 8 6 p.1 p.2 = false := by
  refine ⟨m_272_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_272_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_272_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_272_7_0 : chk [] q_272 272 8 7 bandMask0 1 = false := by decide +kernel
def m_272_7 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_272_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_272 272 8 7 p.1 p.2 = false := by
  refine ⟨m_272_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_272_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_272_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_272_8_0 : chk [] q_272 272 8 8 bandMask0 1 = false := by decide +kernel
def m_272_8 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_272_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_272 272 8 8 p.1 p.2 = false := by
  refine ⟨m_272_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_272_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_272_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_272 : Imp [] 272 9 := by
  apply imp_of (Q := q_272) (Or.inl rfl) (by decide +kernel) (by decide) (by exact extendCuts rect_304 (extendCuts rect_273 (extendCuts rect_274 (extendCuts rect_276 (extendCuts rect_280 (extendCuts rect_336 (extendCuts rect_305 (extendCuts rect_306 (extendCuts rect_308 (extendCuts rect_312 (extendCuts rect_400 (extendCuts rect_784 (extendCuts rect_278 (extendCuts rect_281 (emptyCuts)))))))))))))))
  right
  intro t ht
  interval_cases t
  · exact grade_272_0
  · exact grade_272_1
  · exact grade_272_2
  · exact grade_272_3
  · exact grade_272_4
  · exact grade_272_5
  · exact grade_272_6
  · exact grade_272_7
  · exact grade_272_8
def tr_769 : List (Nat × Nat) := indices 259 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 319, 575, 659, 676, 313, 318, 316, 645, 676, 312, 617, 589, 321, 676, 314, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_769 : Imp [] 769 7 := transportMinor tr_769 (by decide +kernel) (a:=769) (b:=259) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_259
def tr_776 : List (Nat × Nat) := indices 584 [310, 676, 311, 519, 676, 312, 676, 314, 313, 676, 316, 676, 589, 575, 676, 676, 676, 676, 676, 676, 645, 676, 321, 659, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_776 : Imp [] 776 6 := transportMinor tr_776 (by decide +kernel) (a:=776) (b:=584) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_584
def q_768 : List (ℕ × ℕ) := [(769, 7), (770, 7), (772, 7), (776, 6), (771, 6), (774, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_768 : Imp [] 768 8 :=
  imp_okE (e := (768,8)) (E := []) (Q := q_768) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_769 (extendCuts rect_770 (extendCuts rect_772 (extendCuts rect_776 (extendCuts rect_771 (extendCuts rect_774 (emptyCuts)))))))
def tr_384 : List (Nat × Nat) := indices 768 [316, 576, 317, 676, 676, 318, 319, 320, 676, 676, 310, 520, 548, 676, 676, 312, 313, 562, 676, 676, 646, 660, 322, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_384 : Imp [] 384 8 := transportMinor tr_384 (by decide +kernel) (a:=384) (b:=768) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_768
def q_352 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_352 : Imp [] 352 6 :=
  imp_okE (e := (352,6)) (E := []) (Q := q_352) (Or.inl rfl) (by decide +kernel) (by simp [q_352])
def q_320 : List (ℕ × ℕ) := [(336, 6), (352, 6), (325, 6), (326, 6), (329, 6), (330, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_320 : Imp [] 320 7 :=
  imp_okE (e := (320,7)) (E := []) (Q := q_320) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_336 (extendCuts rect_352 (extendCuts rect_325 (extendCuts rect_326 (extendCuts rect_329 (extendCuts rect_330 (emptyCuts)))))))
def tr_266 : List (Nat × Nat) := indices 70 [310, 676, 311, 520, 548, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 316, 676, 590, 576, 317, 646, 676, 321, 660, 322, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_266 : Imp [] 266 7 := transportMinor tr_266 (by decide +kernel) (a:=266) (b:=70) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_70
def tr_289 : List (Nat × Nat) := indices 265 [676, 676, 676, 676, 676, 320, 317, 322, 676, 562, 319, 576, 660, 676, 313, 676, 676, 676, 676, 676, 618, 590, 321, 676, 314, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_289 : Imp [] 289 7 := transportMinor tr_289 (by decide +kernel) (a:=289) (b:=265) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_265
def tr_290 : List (Nat × Nat) := indices 770 [322, 660, 321, 676, 676, 676, 676, 676, 676, 676, 317, 576, 590, 676, 676, 320, 319, 618, 676, 676, 548, 520, 311, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_290 : Imp [] 290 7 := transportMinor tr_290 (by decide +kernel) (a:=290) (b:=770) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_770
def tr_296 : List (Nat × Nat) := indices 770 [321, 660, 322, 676, 676, 676, 676, 676, 676, 676, 311, 520, 548, 676, 676, 314, 313, 562, 676, 676, 590, 576, 317, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_296 : Imp [] 296 7 := transportMinor tr_296 (by decide +kernel) (a:=296) (b:=770) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_770
def tr_385 : List (Nat × Nat) := indices 276 [319, 576, 313, 676, 660, 318, 316, 312, 676, 646, 676, 676, 676, 676, 676, 320, 317, 562, 676, 322, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_385 : Imp [] 385 7 := transportMinor tr_385 (by decide +kernel) (a:=385) (b:=276) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_276
def tr_392 : List (Nat × Nat) := indices 770 [316, 576, 317, 676, 676, 676, 676, 676, 676, 676, 310, 520, 548, 676, 676, 312, 313, 562, 676, 676, 646, 660, 322, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_392 : Imp [] 392 7 := transportMinor tr_392 (by decide +kernel) (a:=392) (b:=770) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_770
def tr_386 : List (Nat × Nat) := indices 584 [316, 676, 317, 576, 676, 318, 676, 320, 319, 676, 310, 676, 548, 520, 676, 676, 676, 676, 676, 676, 646, 676, 322, 660, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_386 : Imp [] 386 6 := transportMinor tr_386 (by decide +kernel) (a:=386) (b:=584) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_584
def tr_298 : List (Nat × Nat) := indices 180 [676, 660, 676, 520, 576, 676, 321, 676, 311, 590, 676, 676, 676, 676, 676, 676, 322, 676, 548, 317, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_298 : Imp [] 298 5 := transportMinor tr_298 (by decide +kernel) (a:=298) (b:=180) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_180
def tr_332 : List (Nat × Nat) := indices 323 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 296, 676, 548, 676, 297, 298, 676, 562, 676, 300, 646, 676, 308, 676, 307, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_332 : Imp [] 332 5 := transportMinor tr_332 (by decide +kernel) (a:=332) (b:=323) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_323
def tr_337 : List (Nat × Nat) := indices 323 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 275, 676, 588, 676, 274, 278, 676, 616, 676, 276, 560, 676, 272, 676, 270, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_337 : Imp [] 337 5 := transportMinor tr_337 (by decide +kernel) (a:=337) (b:=323) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_323
def tr_338 : List (Nat × Nat) := indices 323 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 275, 676, 588, 676, 274, 278, 676, 616, 676, 276, 546, 676, 269, 676, 268, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_338 : Imp [] 338 5 := transportMinor tr_338 (by decide +kernel) (a:=338) (b:=323) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_323
def tr_344 : List (Nat × Nat) := indices 323 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 241, 676, 543, 676, 240, 244, 676, 557, 676, 242, 585, 676, 247, 676, 246, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_344 : Imp [] 344 5 := transportMinor tr_344 (by decide +kernel) (a:=344) (b:=323) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_323
def tr_353 : List (Nat × Nat) := indices 281 [676, 676, 676, 676, 676, 280, 275, 278, 676, 562, 279, 590, 618, 676, 272, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_353 : Imp [] 353 5 := transportMinor tr_353 (by decide +kernel) (a:=353) (b:=281) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_281
def tr_354 : List (Nat × Nat) := indices 281 [676, 676, 676, 676, 676, 280, 275, 278, 676, 548, 279, 590, 618, 676, 269, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_354 : Imp [] 354 5 := transportMinor tr_354 (by decide +kernel) (a:=354) (b:=281) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_281
def q_256 : List (ℕ × ℕ) := [(257, 9), (258, 9), (260, 9), (264, 9), (272, 9), (384, 8), (768, 8), (304, 8), (320, 7), (259, 7), (262, 7), (265, 7), (266, 7), (268, 7), (273, 7), (274, 7), (276, 7), (280, 7), (289, 7), (290, 7), (292, 7), (296, 7), (385, 7), (388, 7), (392, 7), (769, 7), (770, 7), (772, 7), (336, 6), (352, 6), (386, 6), (776, 6), (293, 6), (294, 6), (297, 6), (305, 6), (306, 6), (308, 6), (312, 6), (325, 6), (326, 6), (329, 6), (330, 6), (393, 6), (396, 6), (771, 6), (774, 6), (400, 5), (784, 5), (263, 5), (269, 5), (278, 5), (281, 5), (298, 5), (323, 5), (332, 5), (337, 5), (338, 5), (340, 5), (344, 5), (353, 5), (354, 5)]

def data_256 : Prepared := ⟨0x7f7dfdf0001fdf0001fdf7f7dfdf7f7c0007f7cd7a6bd35e9af4d7a6bd35e8000d7a6bd35e9af4d7a, 0x1fdf7f7c0007f7c0007f7dfdf7f7dfdf0001fdf35e9af4d7a6bd35e9af4d7a00035e9af4d7a6bd35e80007f7dfdf0001fdf0001fdf7f7dfdf7f7c0007f7cd7a6bd35e9af4d7a6bd35e8000d7a6bd35e9af4d7a, 0x210842108421084210842108421084210842108421084210842108421084210842108421084210, 0x2b5ad6b5ad6b5ad6b5ad294a5294a5294a5294a52949ce739ce739ce739ce739ce7394a518c631, [⟨0x1fdf7f7c00000000000000000000000000000003001800c006003001800c000003001800c006003000000600180000018000001800600180060000006000d7a6bd000000000000000000000000000000000000, 0x84210000108001080000000000421080000000100000000000002108400000000800100000, 0x0, 0x84210000108001080000000000421080000000100000000000002108400000000800100000, 0x5⟩,
    ⟨0x1fdf000000000000000001fdf00000000001fdf20890448224112089044822000208904482241120880000820208000020800002080820208082000008200000000001af400000000000000006bd0000000000, 0x21084210840000000000000042108000000000002100000000000000000000000010000000000, 0x0, 0x21084210840000000000000042108000000000002100000000000000000000000010000000000, 0x7⟩,
    ⟨0x7f7c000000000000000000000000000000010008004002001000800400000100080040020010000000514145000014500001450514145051400005140000000000000d7a00035e800000000035e8000d7a, 0x21000000002000000000000000000421084210002000000000210840000000000000800000000, 0x0, 0x21000000002000000000000000000421084210002000000000210840000000000000800000000, 0x6⟩,
    ⟨0x7f7c0007f7c0000000000000000005002801400a0050028014000005002801400a005000002048812000081200008122048812204800020480006bd00000000000000000000d7a0000001af4000, 0x80010800000000000000040000001084000000000000000000002000000, 0x0, 0x80010800000000000000040000001084000000000000000000002000000, 0x8⟩,
    ⟨0x7f7c00000000000000000000000004002001000800400200100000040020010008004000001c00700000070000007001c007001c000001c0000000035e9af4d7a00000000000000000000000000, 0x80000802100400000010842000400004000800000001000200002000021080000000008000, 0x0, 0x80000802100400000010842000400004000800000001000200002000021080000000008000, 0x4⟩,
    ⟨0x7f7dfdf0000000000000001800c006003001800c006000001800c0060030018000003000c000000c000000c003000c00300000030000000000000000006bd35e80000000000000000000, 0x4000800008420004010000108020000210000008000080010000100020004000000000400, 0x0, 0x4000800008420004010000108020000210000008000080010000100020004000000000400, 0x3⟩,
    ⟨0x7f7dfdf0000000006003001800c0060030018000006003001800c0060000520148000014800001480520148052000005200d7a00035e80000006bd00000000000000000000000, 0x1004200000000000000000800008420000000000000000000000040000000, 0x0, 0x1004200000000000000000800008420000000000000000000000040000000, 0xa⟩,
    ⟨0x7f7c00000000000040020010008004002001000000400200100080040000007001c000001c000001c007001c0070000007000000000000000000000000000d7a6bd35e8000000, 0x20000200042008020004200040100001000200040000400000000800008001004200000000020, 0x0, 0x20000200042008020004200040100001000200040000400000000800008001004200000000020, 0x2⟩,
    ⟨0x1fdf0001fdf002801400a005002801400a000002801400a0050028000000c00300000030000003000c003000c000000c000000000000000000000000000000000001af4d7a, 0x1000010040100420000200802008000084010000000020004000040000400080200000000001, 0x0, 0x1000010040100420000200802008000084010000000020004000040000400080200000000001, 0x1⟩], 256⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma eqData_256 : prepare q_256 256 10 = data_256 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fast_256 (t h ph : Nat) : chk [] q_256 256 10 t h ph = preparedCheck data_256 10 t h ph := by
  rw [check_prepare, eqData_256]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma part_256 (t h ph n i : Nat) : component q_256 256 10 t h ph n i = preparedPart data_256 10 t h ph n i := by
  rw [component_prepare, eqData_256]

def ks_256_1 : List Nat := [506, 502, 494, 1274, 1270, 1262, 1466, 1462, 1454, 1402, 1398, 1390, 478, 1246, 1438, 1374, 1530, 510, 1526, 1518, 1278, 1470, 1406, 1502, 1534]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cover_256_1 : omitted data_256 10 1 ks_256_1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma useBand_256_1 {h ph : Nat}
    (hr : ks_256_1.all (fun c => !(canonW data_256.kind (wiresFor data_256 c) && startv data_256.l data_256.m data_256.g data_256.budget 10 1 0 h ph (wiresFor data_256 c))) = true) :
    chk [] q_256 256 10 1 h ph = false :=
  (fast_256 1 h ph).trans (bySupports _ _ _ _ _ _ cover_256_1 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma usePart_256_1 {h ph n i : Nat}
    (hr : ks_256_1.all (fun c => !(Nat.beq (sector (wiresFor data_256 c) n) i &&
        (canonW data_256.kind (wiresFor data_256 c) && startv data_256.l data_256.m data_256.g data_256.budget 10 1 0 h ph (wiresFor data_256 c)))) = true) :
    component q_256 256 10 1 h ph n i = false :=
  (part_256 1 h ph n i).trans (byParts _ _ _ _ _ _ _ _ cover_256_1 hr)
def ks_256_2 : List Nat := [506, 502, 494, 1274, 1270, 1262, 1466, 1462, 1454, 1402, 1398, 1390, 478, 1246, 1438, 1374, 1530, 510, 1526, 1518, 1278, 1470, 1406, 1502, 1534]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cover_256_2 : omitted data_256 10 2 ks_256_2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma useBand_256_2 {h ph : Nat}
    (hr : ks_256_2.all (fun c => !(canonW data_256.kind (wiresFor data_256 c) && startv data_256.l data_256.m data_256.g data_256.budget 10 2 0 h ph (wiresFor data_256 c))) = true) :
    chk [] q_256 256 10 2 h ph = false :=
  (fast_256 2 h ph).trans (bySupports _ _ _ _ _ _ cover_256_2 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma usePart_256_2 {h ph n i : Nat}
    (hr : ks_256_2.all (fun c => !(Nat.beq (sector (wiresFor data_256 c) n) i &&
        (canonW data_256.kind (wiresFor data_256 c) && startv data_256.l data_256.m data_256.g data_256.budget 10 2 0 h ph (wiresFor data_256 c)))) = true) :
    component q_256 256 10 2 h ph n i = false :=
  (part_256 2 h ph n i).trans (byParts _ _ _ _ _ _ _ _ cover_256_2 hr)
def ks_256_3 : List Nat := [506, 502, 494, 1274, 1270, 1262, 1466, 1462, 1454, 1402, 1398, 1390, 478, 1246, 1438, 1374, 1530, 510, 1526, 1518, 1278, 1470, 1406, 1502]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cover_256_3 : omitted data_256 10 3 ks_256_3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma useBand_256_3 {h ph : Nat}
    (hr : ks_256_3.all (fun c => !(canonW data_256.kind (wiresFor data_256 c) && startv data_256.l data_256.m data_256.g data_256.budget 10 3 0 h ph (wiresFor data_256 c))) = true) :
    chk [] q_256 256 10 3 h ph = false :=
  (fast_256 3 h ph).trans (bySupports _ _ _ _ _ _ cover_256_3 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma usePart_256_3 {h ph n i : Nat}
    (hr : ks_256_3.all (fun c => !(Nat.beq (sector (wiresFor data_256 c) n) i &&
        (canonW data_256.kind (wiresFor data_256 c) && startv data_256.l data_256.m data_256.g data_256.budget 10 3 0 h ph (wiresFor data_256 c)))) = true) :
    component q_256 256 10 3 h ph n i = false :=
  (part_256 3 h ph n i).trans (byParts _ _ _ _ _ _ _ _ cover_256_3 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_0_0 : chk [] q_256 256 10 0 bandMask0 1 = false := (fast_256 0 bandMask0 1).trans (by decide +kernel)
def m_256_0 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 10 0 p.1 p.2 = false := by
  refine ⟨m_256_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_0_0 : component q_256 256 10 1 bandMask1 0 11 0 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_0_1 : component q_256 256 10 1 bandMask1 0 11 1 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_0_2 : component q_256 256 10 1 bandMask1 0 11 2 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_0_3 : component q_256 256 10 1 bandMask1 0 11 3 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_0_4 : component q_256 256 10 1 bandMask1 0 11 4 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_0_5 : component q_256 256 10 1 bandMask1 0 11 5 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_0_6 : component q_256 256 10 1 bandMask1 0 11 6 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_0_7 : component q_256 256 10 1 bandMask1 0 11 7 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_0_8 : component q_256 256 10 1 bandMask1 0 11 8 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_0_9 : component q_256 256 10 1 bandMask1 0 11 9 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_0_10 : component q_256 256 10 1 bandMask1 0 11 10 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_0 : chk [] q_256 256 10 1 bandMask1 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_1_0_0
  · exact chk_256_1_0_1
  · exact chk_256_1_0_2
  · exact chk_256_1_0_3
  · exact chk_256_1_0_4
  · exact chk_256_1_0_5
  · exact chk_256_1_0_6
  · exact chk_256_1_0_7
  · exact chk_256_1_0_8
  · exact chk_256_1_0_9
  · exact chk_256_1_0_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_1_0 : component q_256 256 10 1 bandMask2 0 11 0 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_1_1 : component q_256 256 10 1 bandMask2 0 11 1 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_1_2 : component q_256 256 10 1 bandMask2 0 11 2 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_1_3 : component q_256 256 10 1 bandMask2 0 11 3 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_1_4 : component q_256 256 10 1 bandMask2 0 11 4 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_1_5 : component q_256 256 10 1 bandMask2 0 11 5 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_1_6 : component q_256 256 10 1 bandMask2 0 11 6 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_1_7 : component q_256 256 10 1 bandMask2 0 11 7 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_1_8 : component q_256 256 10 1 bandMask2 0 11 8 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_1_9 : component q_256 256 10 1 bandMask2 0 11 9 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_1_10 : component q_256 256 10 1 bandMask2 0 11 10 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_1 : chk [] q_256 256 10 1 bandMask2 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_1_1_0
  · exact chk_256_1_1_1
  · exact chk_256_1_1_2
  · exact chk_256_1_1_3
  · exact chk_256_1_1_4
  · exact chk_256_1_1_5
  · exact chk_256_1_1_6
  · exact chk_256_1_1_7
  · exact chk_256_1_1_8
  · exact chk_256_1_1_9
  · exact chk_256_1_1_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_2_0 : component q_256 256 10 1 bandMask3 0 11 0 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_2_1 : component q_256 256 10 1 bandMask3 0 11 1 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_2_2 : component q_256 256 10 1 bandMask3 0 11 2 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_2_3 : component q_256 256 10 1 bandMask3 0 11 3 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_2_4 : component q_256 256 10 1 bandMask3 0 11 4 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_2_5 : component q_256 256 10 1 bandMask3 0 11 5 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_2_6 : component q_256 256 10 1 bandMask3 0 11 6 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_2_7 : component q_256 256 10 1 bandMask3 0 11 7 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_2_8 : component q_256 256 10 1 bandMask3 0 11 8 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_2_9 : component q_256 256 10 1 bandMask3 0 11 9 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_2_10 : component q_256 256 10 1 bandMask3 0 11 10 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_2 : chk [] q_256 256 10 1 bandMask3 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_1_2_0
  · exact chk_256_1_2_1
  · exact chk_256_1_2_2
  · exact chk_256_1_2_3
  · exact chk_256_1_2_4
  · exact chk_256_1_2_5
  · exact chk_256_1_2_6
  · exact chk_256_1_2_7
  · exact chk_256_1_2_8
  · exact chk_256_1_2_9
  · exact chk_256_1_2_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_3_0 : component q_256 256 10 1 4194304 0 11 0 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_3_1 : component q_256 256 10 1 4194304 0 11 1 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_3_2 : component q_256 256 10 1 4194304 0 11 2 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_3_3 : component q_256 256 10 1 4194304 0 11 3 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_3_4 : component q_256 256 10 1 4194304 0 11 4 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_3_5 : component q_256 256 10 1 4194304 0 11 5 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_3_6 : component q_256 256 10 1 4194304 0 11 6 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_3_7 : component q_256 256 10 1 4194304 0 11 7 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_3_8 : component q_256 256 10 1 4194304 0 11 8 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_3_9 : component q_256 256 10 1 4194304 0 11 9 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_3_10 : component q_256 256 10 1 4194304 0 11 10 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_3 : chk [] q_256 256 10 1 4194304 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_1_3_0
  · exact chk_256_1_3_1
  · exact chk_256_1_3_2
  · exact chk_256_1_3_3
  · exact chk_256_1_3_4
  · exact chk_256_1_3_5
  · exact chk_256_1_3_6
  · exact chk_256_1_3_7
  · exact chk_256_1_3_8
  · exact chk_256_1_3_9
  · exact chk_256_1_3_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_4_0 : component q_256 256 10 1 bandMask4 0 11 0 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_4_1 : component q_256 256 10 1 bandMask4 0 11 1 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_4_2 : component q_256 256 10 1 bandMask4 0 11 2 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_4_3 : component q_256 256 10 1 bandMask4 0 11 3 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_4_4 : component q_256 256 10 1 bandMask4 0 11 4 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_4_5 : component q_256 256 10 1 bandMask4 0 11 5 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_4_6 : component q_256 256 10 1 bandMask4 0 11 6 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_4_7 : component q_256 256 10 1 bandMask4 0 11 7 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_4_8 : component q_256 256 10 1 bandMask4 0 11 8 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_4_9 : component q_256 256 10 1 bandMask4 0 11 9 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_4_10 : component q_256 256 10 1 bandMask4 0 11 10 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_4 : chk [] q_256 256 10 1 bandMask4 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_1_4_0
  · exact chk_256_1_4_1
  · exact chk_256_1_4_2
  · exact chk_256_1_4_3
  · exact chk_256_1_4_4
  · exact chk_256_1_4_5
  · exact chk_256_1_4_6
  · exact chk_256_1_4_7
  · exact chk_256_1_4_8
  · exact chk_256_1_4_9
  · exact chk_256_1_4_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_5_0 : component q_256 256 10 1 262144 0 11 0 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_5_1 : component q_256 256 10 1 262144 0 11 1 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_5_2 : component q_256 256 10 1 262144 0 11 2 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_5_3 : component q_256 256 10 1 262144 0 11 3 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_5_4 : component q_256 256 10 1 262144 0 11 4 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_5_5 : component q_256 256 10 1 262144 0 11 5 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_5_6 : component q_256 256 10 1 262144 0 11 6 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_5_7 : component q_256 256 10 1 262144 0 11 7 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_5_8 : component q_256 256 10 1 262144 0 11 8 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_5_9 : component q_256 256 10 1 262144 0 11 9 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_5_10 : component q_256 256 10 1 262144 0 11 10 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_5 : chk [] q_256 256 10 1 262144 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_1_5_0
  · exact chk_256_1_5_1
  · exact chk_256_1_5_2
  · exact chk_256_1_5_3
  · exact chk_256_1_5_4
  · exact chk_256_1_5_5
  · exact chk_256_1_5_6
  · exact chk_256_1_5_7
  · exact chk_256_1_5_8
  · exact chk_256_1_5_9
  · exact chk_256_1_5_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_6_0 : component q_256 256 10 1 bandMask5 0 11 0 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_6_1 : component q_256 256 10 1 bandMask5 0 11 1 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_6_2 : component q_256 256 10 1 bandMask5 0 11 2 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_6_3 : component q_256 256 10 1 bandMask5 0 11 3 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_6_4 : component q_256 256 10 1 bandMask5 0 11 4 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_6_5 : component q_256 256 10 1 bandMask5 0 11 5 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_6_6 : component q_256 256 10 1 bandMask5 0 11 6 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_6_7 : component q_256 256 10 1 bandMask5 0 11 7 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_6_8 : component q_256 256 10 1 bandMask5 0 11 8 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_6_9 : component q_256 256 10 1 bandMask5 0 11 9 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_6_10 : component q_256 256 10 1 bandMask5 0 11 10 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_6 : chk [] q_256 256 10 1 bandMask5 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_1_6_0
  · exact chk_256_1_6_1
  · exact chk_256_1_6_2
  · exact chk_256_1_6_3
  · exact chk_256_1_6_4
  · exact chk_256_1_6_5
  · exact chk_256_1_6_6
  · exact chk_256_1_6_7
  · exact chk_256_1_6_8
  · exact chk_256_1_6_9
  · exact chk_256_1_6_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_7_0 : component q_256 256 10 1 bandMask6 0 11 0 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_7_1 : component q_256 256 10 1 bandMask6 0 11 1 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_7_2 : component q_256 256 10 1 bandMask6 0 11 2 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_7_3 : component q_256 256 10 1 bandMask6 0 11 3 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_7_4 : component q_256 256 10 1 bandMask6 0 11 4 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_7_5 : component q_256 256 10 1 bandMask6 0 11 5 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_7_6 : component q_256 256 10 1 bandMask6 0 11 6 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_7_7 : component q_256 256 10 1 bandMask6 0 11 7 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_7_8 : component q_256 256 10 1 bandMask6 0 11 8 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_7_9 : component q_256 256 10 1 bandMask6 0 11 9 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_7_10 : component q_256 256 10 1 bandMask6 0 11 10 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_7 : chk [] q_256 256 10 1 bandMask6 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_1_7_0
  · exact chk_256_1_7_1
  · exact chk_256_1_7_2
  · exact chk_256_1_7_3
  · exact chk_256_1_7_4
  · exact chk_256_1_7_5
  · exact chk_256_1_7_6
  · exact chk_256_1_7_7
  · exact chk_256_1_7_8
  · exact chk_256_1_7_9
  · exact chk_256_1_7_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_8_0 : component q_256 256 10 1 bandMask7 0 11 0 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_8_1 : component q_256 256 10 1 bandMask7 0 11 1 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_8_2 : component q_256 256 10 1 bandMask7 0 11 2 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_8_3 : component q_256 256 10 1 bandMask7 0 11 3 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_8_4 : component q_256 256 10 1 bandMask7 0 11 4 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_8_5 : component q_256 256 10 1 bandMask7 0 11 5 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_8_6 : component q_256 256 10 1 bandMask7 0 11 6 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_8_7 : component q_256 256 10 1 bandMask7 0 11 7 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_8_8 : component q_256 256 10 1 bandMask7 0 11 8 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_8_9 : component q_256 256 10 1 bandMask7 0 11 9 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_8_10 : component q_256 256 10 1 bandMask7 0 11 10 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_8 : chk [] q_256 256 10 1 bandMask7 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_1_8_0
  · exact chk_256_1_8_1
  · exact chk_256_1_8_2
  · exact chk_256_1_8_3
  · exact chk_256_1_8_4
  · exact chk_256_1_8_5
  · exact chk_256_1_8_6
  · exact chk_256_1_8_7
  · exact chk_256_1_8_8
  · exact chk_256_1_8_9
  · exact chk_256_1_8_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_9_0 : component q_256 256 10 1 1073741824 0 11 0 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_9_1 : component q_256 256 10 1 1073741824 0 11 1 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_9_2 : component q_256 256 10 1 1073741824 0 11 2 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_9_3 : component q_256 256 10 1 1073741824 0 11 3 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_9_4 : component q_256 256 10 1 1073741824 0 11 4 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_9_5 : component q_256 256 10 1 1073741824 0 11 5 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_9_6 : component q_256 256 10 1 1073741824 0 11 6 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_9_7 : component q_256 256 10 1 1073741824 0 11 7 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_9_8 : component q_256 256 10 1 1073741824 0 11 8 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_9_9 : component q_256 256 10 1 1073741824 0 11 9 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_9_10 : component q_256 256 10 1 1073741824 0 11 10 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_9 : chk [] q_256 256 10 1 1073741824 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_1_9_0
  · exact chk_256_1_9_1
  · exact chk_256_1_9_2
  · exact chk_256_1_9_3
  · exact chk_256_1_9_4
  · exact chk_256_1_9_5
  · exact chk_256_1_9_6
  · exact chk_256_1_9_7
  · exact chk_256_1_9_8
  · exact chk_256_1_9_9
  · exact chk_256_1_9_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_10_0 : component q_256 256 10 1 281474976710656 0 11 0 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_10_1 : component q_256 256 10 1 281474976710656 0 11 1 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_10_2 : component q_256 256 10 1 281474976710656 0 11 2 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_10_3 : component q_256 256 10 1 281474976710656 0 11 3 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_10_4 : component q_256 256 10 1 281474976710656 0 11 4 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_10_5 : component q_256 256 10 1 281474976710656 0 11 5 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_10_6 : component q_256 256 10 1 281474976710656 0 11 6 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_10_7 : component q_256 256 10 1 281474976710656 0 11 7 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_10_8 : component q_256 256 10 1 281474976710656 0 11 8 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_10_9 : component q_256 256 10 1 281474976710656 0 11 9 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_10_10 : component q_256 256 10 1 281474976710656 0 11 10 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_10 : chk [] q_256 256 10 1 281474976710656 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_1_10_0
  · exact chk_256_1_10_1
  · exact chk_256_1_10_2
  · exact chk_256_1_10_3
  · exact chk_256_1_10_4
  · exact chk_256_1_10_5
  · exact chk_256_1_10_6
  · exact chk_256_1_10_7
  · exact chk_256_1_10_8
  · exact chk_256_1_10_9
  · exact chk_256_1_10_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_11_0 : component q_256 256 10 1 bandMask8 0 11 0 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_11_1 : component q_256 256 10 1 bandMask8 0 11 1 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_11_2 : component q_256 256 10 1 bandMask8 0 11 2 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_11_3 : component q_256 256 10 1 bandMask8 0 11 3 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_11_4 : component q_256 256 10 1 bandMask8 0 11 4 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_11_5 : component q_256 256 10 1 bandMask8 0 11 5 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_11_6 : component q_256 256 10 1 bandMask8 0 11 6 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_11_7 : component q_256 256 10 1 bandMask8 0 11 7 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_11_8 : component q_256 256 10 1 bandMask8 0 11 8 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_11_9 : component q_256 256 10 1 bandMask8 0 11 9 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_11_10 : component q_256 256 10 1 bandMask8 0 11 10 = false := usePart_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_11 : chk [] q_256 256 10 1 bandMask8 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_1_11_0
  · exact chk_256_1_11_1
  · exact chk_256_1_11_2
  · exact chk_256_1_11_3
  · exact chk_256_1_11_4
  · exact chk_256_1_11_5
  · exact chk_256_1_11_6
  · exact chk_256_1_11_7
  · exact chk_256_1_11_8
  · exact chk_256_1_11_9
  · exact chk_256_1_11_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_12 : chk [] q_256 256 10 1 bandMask9 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_13 : chk [] q_256 256 10 1 19807040628566084398385987584 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_14 : chk [] q_256 256 10 1 1180591620717411303424 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_15 : chk [] q_256 256 10 1 288230376151711744 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_16 : chk [] q_256 256 10 1 22300745198530623141535718272648361505980416 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_17 : chk [] q_256 256 10 1 83076749736557242056487941267521536 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_18 : chk [] q_256 256 10 1 91343852333181432387730302044767688728495783936 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_19 : chk [] q_256 256 10 1 4398046511104 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_20 : chk [] q_256 256 10 1 0 1 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_21 : chk [] q_256 256 10 1 822752376788348426303614362252026754189906564735274047191908356 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_22 : chk [] q_256 256 10 1 796179323965481320943985300832974874296492107057072128 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_23 : chk [] q_256 256 10 1 3291009114642412085739984965360475414334993603400541969988976640 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_24 : chk [] q_256 256 10 1 803469215188015601736792804903600069209960677412161746125824 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_25 : chk [] q_256 256 10 1 12855504354071922918307992235441434642350629053503103576309760 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_26 : chk [] q_256 256 10 1 5708992131953389605276012861355412754844877152 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_27 : chk [] q_256 256 10 1 392318858461667556076657424661900778152053170170383826944 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_28 : chk [] q_256 256 10 1 451951325696129853309599174778650601576987536792564556378113 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_29 : chk [] q_256 256 10 1 6582018241640592873713266028485624292124183888646037988312088584 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_30 : chk [] q_256 256 10 1 18831305206388446523830718911878222762936756069482805362688 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_31 : chk [] q_256 256 10 1 49422981193014119343415547960041749904290480574005641216 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_32 : chk [] q_256 256 10 1 27584919738440669060454799592886772777924714190323318784 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_33 : chk [] q_256 256 10 1 128555049673697463863440752135305669694995948765609664009207808 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_34 : chk [] q_256 256 10 1 11984313795469507085143988840143043279678551321739264 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_35 : chk [] q_256 256 10 1 51623669309724058146459367928281820353313444005560136281162240 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_36 : chk [] q_256 256 10 1 13167250334658167059959637613010292888800218091453689709335674882 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_37 : chk [] q_256 256 10 1 207295203868838976378774096054047733867534389619236401649287296 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_38 : chk [] q_256 256 10 1 29816233244548235309107056039055300246500424077627076116480 0 = false := useBand_256_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_39 : chk [] q_256 256 10 1 1651932309498242003262712217226834589086086426081804851789955088 0 = false := useBand_256_1 (by decide +kernel)
def m_256_1 : List (ℕ × ℕ) := [(bandMask1, 0), (bandMask2, 0), (bandMask3, 0), (4194304, 0), (bandMask4, 0), (262144, 0), (bandMask5, 0), (bandMask6, 0), (bandMask7, 0), (1073741824, 0), (281474976710656, 0), (bandMask8, 0), (bandMask9, 0), (19807040628566084398385987584, 0), (1180591620717411303424, 0), (288230376151711744, 0), (22300745198530623141535718272648361505980416, 0), (83076749736557242056487941267521536, 0), (91343852333181432387730302044767688728495783936, 0), (4398046511104, 0), (0, 1), (822752376788348426303614362252026754189906564735274047191908356, 0), (796179323965481320943985300832974874296492107057072128, 0), (3291009114642412085739984965360475414334993603400541969988976640, 0), (803469215188015601736792804903600069209960677412161746125824, 0), (12855504354071922918307992235441434642350629053503103576309760, 0), (5708992131953389605276012861355412754844877152, 0), (392318858461667556076657424661900778152053170170383826944, 0), (451951325696129853309599174778650601576987536792564556378113, 0), (6582018241640592873713266028485624292124183888646037988312088584, 0), (18831305206388446523830718911878222762936756069482805362688, 0), (49422981193014119343415547960041749904290480574005641216, 0), (27584919738440669060454799592886772777924714190323318784, 0), (128555049673697463863440752135305669694995948765609664009207808, 0), (11984313795469507085143988840143043279678551321739264, 0), (51623669309724058146459367928281820353313444005560136281162240, 0), (13167250334658167059959637613010292888800218091453689709335674882, 0), (207295203868838976378774096054047733867534389619236401649287296, 0), (29816233244548235309107056039055300246500424077627076116480, 0), (1651932309498242003262712217226834589086086426081804851789955088, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 10 1 p.1 p.2 = false := by
  refine ⟨m_256_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk_256_1_0
  · exact chk_256_1_1
  · exact chk_256_1_2
  · exact chk_256_1_3
  · exact chk_256_1_4
  · exact chk_256_1_5
  · exact chk_256_1_6
  · exact chk_256_1_7
  · exact chk_256_1_8
  · exact chk_256_1_9
  · exact chk_256_1_10
  · exact chk_256_1_11
  · exact chk_256_1_12
  · exact chk_256_1_13
  · exact chk_256_1_14
  · exact chk_256_1_15
  · exact chk_256_1_16
  · exact chk_256_1_17
  · exact chk_256_1_18
  · exact chk_256_1_19
  · exact chk_256_1_20
  · exact chk_256_1_21
  · exact chk_256_1_22
  · exact chk_256_1_23
  · exact chk_256_1_24
  · exact chk_256_1_25
  · exact chk_256_1_26
  · exact chk_256_1_27
  · exact chk_256_1_28
  · exact chk_256_1_29
  · exact chk_256_1_30
  · exact chk_256_1_31
  · exact chk_256_1_32
  · exact chk_256_1_33
  · exact chk_256_1_34
  · exact chk_256_1_35
  · exact chk_256_1_36
  · exact chk_256_1_37
  · exact chk_256_1_38
  · exact chk_256_1_39
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_0_0 : component q_256 256 10 2 bandMask1 0 11 0 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_0_1 : component q_256 256 10 2 bandMask1 0 11 1 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_0_2 : component q_256 256 10 2 bandMask1 0 11 2 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_0_3 : component q_256 256 10 2 bandMask1 0 11 3 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_0_4 : component q_256 256 10 2 bandMask1 0 11 4 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_0_5 : component q_256 256 10 2 bandMask1 0 11 5 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_0_6 : component q_256 256 10 2 bandMask1 0 11 6 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_0_7 : component q_256 256 10 2 bandMask1 0 11 7 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_0_8 : component q_256 256 10 2 bandMask1 0 11 8 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_0_9 : component q_256 256 10 2 bandMask1 0 11 9 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_0_10 : component q_256 256 10 2 bandMask1 0 11 10 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_0 : chk [] q_256 256 10 2 bandMask1 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_2_0_0
  · exact chk_256_2_0_1
  · exact chk_256_2_0_2
  · exact chk_256_2_0_3
  · exact chk_256_2_0_4
  · exact chk_256_2_0_5
  · exact chk_256_2_0_6
  · exact chk_256_2_0_7
  · exact chk_256_2_0_8
  · exact chk_256_2_0_9
  · exact chk_256_2_0_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_1_0 : component q_256 256 10 2 bandMask2 0 11 0 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_1_1 : component q_256 256 10 2 bandMask2 0 11 1 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_1_2 : component q_256 256 10 2 bandMask2 0 11 2 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_1_3 : component q_256 256 10 2 bandMask2 0 11 3 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_1_4 : component q_256 256 10 2 bandMask2 0 11 4 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_1_5 : component q_256 256 10 2 bandMask2 0 11 5 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_1_6 : component q_256 256 10 2 bandMask2 0 11 6 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_1_7 : component q_256 256 10 2 bandMask2 0 11 7 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_1_8 : component q_256 256 10 2 bandMask2 0 11 8 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_1_9 : component q_256 256 10 2 bandMask2 0 11 9 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_1_10 : component q_256 256 10 2 bandMask2 0 11 10 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_1 : chk [] q_256 256 10 2 bandMask2 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_2_1_0
  · exact chk_256_2_1_1
  · exact chk_256_2_1_2
  · exact chk_256_2_1_3
  · exact chk_256_2_1_4
  · exact chk_256_2_1_5
  · exact chk_256_2_1_6
  · exact chk_256_2_1_7
  · exact chk_256_2_1_8
  · exact chk_256_2_1_9
  · exact chk_256_2_1_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_2_0 : component q_256 256 10 2 bandMask3 0 11 0 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_2_1 : component q_256 256 10 2 bandMask3 0 11 1 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_2_2 : component q_256 256 10 2 bandMask3 0 11 2 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_2_3 : component q_256 256 10 2 bandMask3 0 11 3 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_2_4 : component q_256 256 10 2 bandMask3 0 11 4 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_2_5 : component q_256 256 10 2 bandMask3 0 11 5 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_2_6 : component q_256 256 10 2 bandMask3 0 11 6 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_2_7 : component q_256 256 10 2 bandMask3 0 11 7 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_2_8 : component q_256 256 10 2 bandMask3 0 11 8 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_2_9 : component q_256 256 10 2 bandMask3 0 11 9 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_2_10 : component q_256 256 10 2 bandMask3 0 11 10 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_2 : chk [] q_256 256 10 2 bandMask3 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_2_2_0
  · exact chk_256_2_2_1
  · exact chk_256_2_2_2
  · exact chk_256_2_2_3
  · exact chk_256_2_2_4
  · exact chk_256_2_2_5
  · exact chk_256_2_2_6
  · exact chk_256_2_2_7
  · exact chk_256_2_2_8
  · exact chk_256_2_2_9
  · exact chk_256_2_2_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_3_0 : component q_256 256 10 2 bandMask10 0 11 0 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_3_1 : component q_256 256 10 2 bandMask10 0 11 1 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_3_2 : component q_256 256 10 2 bandMask10 0 11 2 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_3_3 : component q_256 256 10 2 bandMask10 0 11 3 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_3_4 : component q_256 256 10 2 bandMask10 0 11 4 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_3_5 : component q_256 256 10 2 bandMask10 0 11 5 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_3_6 : component q_256 256 10 2 bandMask10 0 11 6 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_3_7 : component q_256 256 10 2 bandMask10 0 11 7 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_3_8 : component q_256 256 10 2 bandMask10 0 11 8 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_3_9 : component q_256 256 10 2 bandMask10 0 11 9 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_3_10 : component q_256 256 10 2 bandMask10 0 11 10 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_3 : chk [] q_256 256 10 2 bandMask10 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_2_3_0
  · exact chk_256_2_3_1
  · exact chk_256_2_3_2
  · exact chk_256_2_3_3
  · exact chk_256_2_3_4
  · exact chk_256_2_3_5
  · exact chk_256_2_3_6
  · exact chk_256_2_3_7
  · exact chk_256_2_3_8
  · exact chk_256_2_3_9
  · exact chk_256_2_3_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_4_0 : component q_256 256 10 2 bandMask11 1 11 0 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_4_1 : component q_256 256 10 2 bandMask11 1 11 1 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_4_2 : component q_256 256 10 2 bandMask11 1 11 2 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_4_3 : component q_256 256 10 2 bandMask11 1 11 3 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_4_4 : component q_256 256 10 2 bandMask11 1 11 4 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_4_5 : component q_256 256 10 2 bandMask11 1 11 5 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_4_6 : component q_256 256 10 2 bandMask11 1 11 6 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_4_7 : component q_256 256 10 2 bandMask11 1 11 7 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_4_8 : component q_256 256 10 2 bandMask11 1 11 8 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_4_9 : component q_256 256 10 2 bandMask11 1 11 9 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_4_10 : component q_256 256 10 2 bandMask11 1 11 10 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_4 : chk [] q_256 256 10 2 bandMask11 1 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_2_4_0
  · exact chk_256_2_4_1
  · exact chk_256_2_4_2
  · exact chk_256_2_4_3
  · exact chk_256_2_4_4
  · exact chk_256_2_4_5
  · exact chk_256_2_4_6
  · exact chk_256_2_4_7
  · exact chk_256_2_4_8
  · exact chk_256_2_4_9
  · exact chk_256_2_4_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_5_0 : component q_256 256 10 2 bandMask12 0 11 0 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_5_1 : component q_256 256 10 2 bandMask12 0 11 1 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_5_2 : component q_256 256 10 2 bandMask12 0 11 2 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_5_3 : component q_256 256 10 2 bandMask12 0 11 3 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_5_4 : component q_256 256 10 2 bandMask12 0 11 4 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_5_5 : component q_256 256 10 2 bandMask12 0 11 5 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_5_6 : component q_256 256 10 2 bandMask12 0 11 6 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_5_7 : component q_256 256 10 2 bandMask12 0 11 7 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_5_8 : component q_256 256 10 2 bandMask12 0 11 8 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_5_9 : component q_256 256 10 2 bandMask12 0 11 9 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_5_10 : component q_256 256 10 2 bandMask12 0 11 10 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_5 : chk [] q_256 256 10 2 bandMask12 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_2_5_0
  · exact chk_256_2_5_1
  · exact chk_256_2_5_2
  · exact chk_256_2_5_3
  · exact chk_256_2_5_4
  · exact chk_256_2_5_5
  · exact chk_256_2_5_6
  · exact chk_256_2_5_7
  · exact chk_256_2_5_8
  · exact chk_256_2_5_9
  · exact chk_256_2_5_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_6_0 : component q_256 256 10 2 bandMask13 0 11 0 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_6_1 : component q_256 256 10 2 bandMask13 0 11 1 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_6_2 : component q_256 256 10 2 bandMask13 0 11 2 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_6_3 : component q_256 256 10 2 bandMask13 0 11 3 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_6_4 : component q_256 256 10 2 bandMask13 0 11 4 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_6_5 : component q_256 256 10 2 bandMask13 0 11 5 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_6_6 : component q_256 256 10 2 bandMask13 0 11 6 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_6_7 : component q_256 256 10 2 bandMask13 0 11 7 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_6_8 : component q_256 256 10 2 bandMask13 0 11 8 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_6_9 : component q_256 256 10 2 bandMask13 0 11 9 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_6_10 : component q_256 256 10 2 bandMask13 0 11 10 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_6 : chk [] q_256 256 10 2 bandMask13 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_2_6_0
  · exact chk_256_2_6_1
  · exact chk_256_2_6_2
  · exact chk_256_2_6_3
  · exact chk_256_2_6_4
  · exact chk_256_2_6_5
  · exact chk_256_2_6_6
  · exact chk_256_2_6_7
  · exact chk_256_2_6_8
  · exact chk_256_2_6_9
  · exact chk_256_2_6_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_7_0 : component q_256 256 10 2 bandMask14 0 11 0 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_7_1 : component q_256 256 10 2 bandMask14 0 11 1 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_7_2 : component q_256 256 10 2 bandMask14 0 11 2 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_7_3 : component q_256 256 10 2 bandMask14 0 11 3 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_7_4 : component q_256 256 10 2 bandMask14 0 11 4 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_7_5 : component q_256 256 10 2 bandMask14 0 11 5 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_7_6 : component q_256 256 10 2 bandMask14 0 11 6 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_7_7 : component q_256 256 10 2 bandMask14 0 11 7 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_7_8 : component q_256 256 10 2 bandMask14 0 11 8 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_7_9 : component q_256 256 10 2 bandMask14 0 11 9 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_7_10 : component q_256 256 10 2 bandMask14 0 11 10 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_7 : chk [] q_256 256 10 2 bandMask14 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_2_7_0
  · exact chk_256_2_7_1
  · exact chk_256_2_7_2
  · exact chk_256_2_7_3
  · exact chk_256_2_7_4
  · exact chk_256_2_7_5
  · exact chk_256_2_7_6
  · exact chk_256_2_7_7
  · exact chk_256_2_7_8
  · exact chk_256_2_7_9
  · exact chk_256_2_7_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_8_0 : component q_256 256 10 2 bandMask15 0 11 0 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_8_1 : component q_256 256 10 2 bandMask15 0 11 1 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_8_2 : component q_256 256 10 2 bandMask15 0 11 2 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_8_3 : component q_256 256 10 2 bandMask15 0 11 3 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_8_4 : component q_256 256 10 2 bandMask15 0 11 4 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_8_5 : component q_256 256 10 2 bandMask15 0 11 5 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_8_6 : component q_256 256 10 2 bandMask15 0 11 6 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_8_7 : component q_256 256 10 2 bandMask15 0 11 7 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_8_8 : component q_256 256 10 2 bandMask15 0 11 8 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_8_9 : component q_256 256 10 2 bandMask15 0 11 9 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_8_10 : component q_256 256 10 2 bandMask15 0 11 10 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_8 : chk [] q_256 256 10 2 bandMask15 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_2_8_0
  · exact chk_256_2_8_1
  · exact chk_256_2_8_2
  · exact chk_256_2_8_3
  · exact chk_256_2_8_4
  · exact chk_256_2_8_5
  · exact chk_256_2_8_6
  · exact chk_256_2_8_7
  · exact chk_256_2_8_8
  · exact chk_256_2_8_9
  · exact chk_256_2_8_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_9_0 : component q_256 256 10 2 bandMask16 0 11 0 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_9_1 : component q_256 256 10 2 bandMask16 0 11 1 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_9_2 : component q_256 256 10 2 bandMask16 0 11 2 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_9_3 : component q_256 256 10 2 bandMask16 0 11 3 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_9_4 : component q_256 256 10 2 bandMask16 0 11 4 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_9_5 : component q_256 256 10 2 bandMask16 0 11 5 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_9_6 : component q_256 256 10 2 bandMask16 0 11 6 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_9_7 : component q_256 256 10 2 bandMask16 0 11 7 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_9_8 : component q_256 256 10 2 bandMask16 0 11 8 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_9_9 : component q_256 256 10 2 bandMask16 0 11 9 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_9_10 : component q_256 256 10 2 bandMask16 0 11 10 = false := usePart_256_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_9 : chk [] q_256 256 10 2 bandMask16 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_256_2_9_0
  · exact chk_256_2_9_1
  · exact chk_256_2_9_2
  · exact chk_256_2_9_3
  · exact chk_256_2_9_4
  · exact chk_256_2_9_5
  · exact chk_256_2_9_6
  · exact chk_256_2_9_7
  · exact chk_256_2_9_8
  · exact chk_256_2_9_9
  · exact chk_256_2_9_10
def m_256_2 : List (ℕ × ℕ) := [(bandMask1, 0), (bandMask2, 0), (bandMask3, 0), (bandMask10, 0), (bandMask11, 1), (bandMask12, 0), (bandMask13, 0), (bandMask14, 0), (bandMask15, 0), (bandMask16, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 10 2 p.1 p.2 = false := by
  refine ⟨m_256_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk_256_2_0
  · exact chk_256_2_1
  · exact chk_256_2_2
  · exact chk_256_2_3
  · exact chk_256_2_4
  · exact chk_256_2_5
  · exact chk_256_2_6
  · exact chk_256_2_7
  · exact chk_256_2_8
  · exact chk_256_2_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_3_0 : chk [] q_256 256 10 3 23636050984274515769530986207256653332006675194216956627486338030 0 = false := useBand_256_3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_3_1 : chk [] q_256 256 10 3 2692021932864780904948520713660954747717098655920321186091406353 1 = false := useBand_256_3 (by decide +kernel)
def m_256_3 : List (ℕ × ℕ) := [(23636050984274515769530986207256653332006675194216956627486338030, 0), (2692021932864780904948520713660954747717098655920321186091406353, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 10 3 p.1 p.2 = false := by
  refine ⟨m_256_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_256_3_0
  · exact chk_256_3_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_4_0 : chk [] q_256 256 10 4 bandMask0 1 = false := (fast_256 4 bandMask0 1).trans (by decide +kernel)
def m_256_4 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 10 4 p.1 p.2 = false := by
  refine ⟨m_256_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_5_0 : chk [] q_256 256 10 5 bandMask0 1 = false := (fast_256 5 bandMask0 1).trans (by decide +kernel)
def m_256_5 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 10 5 p.1 p.2 = false := by
  refine ⟨m_256_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_6_0 : chk [] q_256 256 10 6 bandMask0 1 = false := (fast_256 6 bandMask0 1).trans (by decide +kernel)
def m_256_6 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 10 6 p.1 p.2 = false := by
  refine ⟨m_256_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_7_0 : chk [] q_256 256 10 7 bandMask0 1 = false := (fast_256 7 bandMask0 1).trans (by decide +kernel)
def m_256_7 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 10 7 p.1 p.2 = false := by
  refine ⟨m_256_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_8_0 : chk [] q_256 256 10 8 bandMask0 1 = false := (fast_256 8 bandMask0 1).trans (by decide +kernel)
def m_256_8 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 10 8 p.1 p.2 = false := by
  refine ⟨m_256_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_9_0 : chk [] q_256 256 10 9 bandMask0 1 = false := (fast_256 9 bandMask0 1).trans (by decide +kernel)
def m_256_9 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_9 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 10 9 p.1 p.2 = false := by
  refine ⟨m_256_9, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_10_0 : chk [] q_256 256 10 10 bandMask0 1 = false := (fast_256 10 bandMask0 1).trans (by decide +kernel)
def m_256_10 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_10 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 10 10 p.1 p.2 = false := by
  refine ⟨m_256_10, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_10_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_256 : Imp [] 256 11 := by
  apply imp_of (Q := q_256) (Or.inl rfl) (by decide +kernel) (by decide) (by exact extendCuts rect_257 (extendCuts rect_258 (extendCuts rect_260 (extendCuts rect_264 (extendCuts rect_272 (extendCuts rect_384 (extendCuts rect_768 (extendCuts rect_304 (extendCuts rect_320 (extendCuts rect_259 (extendCuts rect_262 (extendCuts rect_265 (extendCuts rect_266 (extendCuts rect_268 (extendCuts rect_273 (extendCuts rect_274 (extendCuts rect_276 (extendCuts rect_280 (extendCuts rect_289 (extendCuts rect_290 (extendCuts rect_292 (extendCuts rect_296 (extendCuts rect_385 (extendCuts rect_388 (extendCuts rect_392 (extendCuts rect_769 (extendCuts rect_770 (extendCuts rect_772 (extendCuts rect_336 (extendCuts rect_352 (extendCuts rect_386 (extendCuts rect_776 (extendCuts rect_293 (extendCuts rect_294 (extendCuts rect_297 (extendCuts rect_305 (extendCuts rect_306 (extendCuts rect_308 (extendCuts rect_312 (extendCuts rect_325 (extendCuts rect_326 (extendCuts rect_329 (extendCuts rect_330 (extendCuts rect_393 (extendCuts rect_396 (extendCuts rect_771 (extendCuts rect_774 (extendCuts rect_400 (extendCuts rect_784 (extendCuts rect_263 (extendCuts rect_269 (extendCuts rect_278 (extendCuts rect_281 (extendCuts rect_298 (extendCuts rect_323 (extendCuts rect_332 (extendCuts rect_337 (extendCuts rect_338 (extendCuts rect_340 (extendCuts rect_344 (extendCuts rect_353 (extendCuts rect_354 (emptyCuts)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  right
  intro t ht
  interval_cases t
  · exact grade_256_0
  · exact grade_256_1
  · exact grade_256_2
  · exact grade_256_3
  · exact grade_256_4
  · exact grade_256_5
  · exact grade_256_6
  · exact grade_256_7
  · exact grade_256_8
  · exact grade_256_9
  · exact grade_256_10
def q_9 : List (ℕ × ℕ) := [(73, 7), (265, 7), (105, 6), (201, 6), (297, 6), (329, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_9_0_0 : chk [] q_9 9 7 0 bandMask0 1 = false := by decide +kernel
def m_9_0 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_9_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_9 9 7 0 p.1 p.2 = false := by
  refine ⟨m_9_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_9_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_9_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_9_1_0 : chk [] q_9 9 7 1 10398604289313800966083537076457349523244835594444895546340855557 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_9_1_1 : chk [] q_9 9 7 1 15929468627825495708395969844460258556478938255692382267236888826 0 = false := by decide +kernel
def m_9_1 : List (ℕ × ℕ) := [(10398604289313800966083537076457349523244835594444895546340855557, 1), (15929468627825495708395969844460258556478938255692382267236888826, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_9_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_9 9 7 1 p.1 p.2 = false := by
  refine ⟨m_9_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_9_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_9_1_0
  · exact chk_9_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_9_2_0 : chk [] q_9 9 7 2 bandMask0 1 = false := by decide +kernel
def m_9_2 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_9_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_9 9 7 2 p.1 p.2 = false := by
  refine ⟨m_9_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_9_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_9_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_9_3_0 : chk [] q_9 9 7 3 bandMask0 1 = false := by decide +kernel
def m_9_3 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_9_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_9 9 7 3 p.1 p.2 = false := by
  refine ⟨m_9_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_9_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_9_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_9_4_0 : chk [] q_9 9 7 4 bandMask0 1 = false := by decide +kernel
def m_9_4 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_9_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_9 9 7 4 p.1 p.2 = false := by
  refine ⟨m_9_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_9_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_9_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_9_5_0 : chk [] q_9 9 7 5 bandMask0 1 = false := by decide +kernel
def m_9_5 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_9_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_9 9 7 5 p.1 p.2 = false := by
  refine ⟨m_9_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_9_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_9_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_9_6_0 : chk [] q_9 9 7 6 bandMask0 1 = false := by decide +kernel
def m_9_6 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_9_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_9 9 7 6 p.1 p.2 = false := by
  refine ⟨m_9_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_9_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_9_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_9_7_0 : chk [] q_9 9 7 7 bandMask0 1 = false := by decide +kernel
def m_9_7 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_9_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_9 9 7 7 p.1 p.2 = false := by
  refine ⟨m_9_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_9_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_9_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_9 : Imp [] 9 8 := by
  apply imp_of (Q := q_9) (Or.inl rfl) (by decide +kernel) (by decide) (by exact extendCuts rect_73 (extendCuts rect_265 (extendCuts rect_105 (extendCuts rect_201 (extendCuts rect_297 (extendCuts rect_329 (emptyCuts)))))))
  right
  intro t ht
  interval_cases t
  · exact grade_9_0
  · exact grade_9_1
  · exact grade_9_2
  · exact grade_9_3
  · exact grade_9_4
  · exact grade_9_5
  · exact grade_9_6
  · exact grade_9_7
def tr_37 : List (Nat × Nat) := indices 265 [676, 676, 676, 676, 676, 327, 329, 328, 676, 562, 333, 632, 618, 676, 334, 676, 676, 676, 676, 676, 660, 674, 335, 676, 336, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_37 : Imp [] 37 7 := transportMinor tr_37 (by decide +kernel) (a:=37) (b:=265) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_265
def tr_165 : List (Nat × Nat) := indices 101 [676, 676, 676, 676, 676, 676, 676, 327, 329, 562, 676, 676, 676, 676, 676, 676, 676, 660, 674, 336, 676, 676, 333, 632, 334, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_165 : Imp [] 165 6 := transportMinor tr_165 (by decide +kernel) (a:=165) (b:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_101
def tr_177 : List (Nat × Nat) := indices 101 [676, 676, 676, 676, 676, 676, 676, 285, 287, 560, 676, 676, 676, 676, 676, 676, 676, 574, 602, 289, 676, 676, 291, 630, 292, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_177 : Imp [] 177 6 := transportMinor tr_177 (by decide +kernel) (a:=177) (b:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_101
def q_33 : List (ℕ × ℕ) := [(37, 7), (289, 7), (101, 6), (105, 6), (165, 6), (177, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_33 : Imp [] 33 8 :=
  imp_okE (e := (33,8)) (E := []) (Q := q_33) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_37 (extendCuts rect_289 (extendCuts rect_101 (extendCuts rect_105 (extendCuts rect_165 (extendCuts rect_177 (emptyCuts)))))))
def tr_145 : List (Nat × Nat) := indices 276 [288, 574, 289, 676, 602, 290, 291, 292, 676, 630, 676, 676, 676, 676, 676, 284, 285, 560, 676, 287, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_145 : Imp [] 145 7 := transportMinor tr_145 (by decide +kernel) (a:=145) (b:=276) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_276
def tr_197 : List (Nat × Nat) := indices 101 [676, 676, 676, 676, 676, 676, 676, 326, 329, 562, 676, 676, 676, 676, 676, 676, 676, 646, 674, 336, 676, 676, 332, 632, 334, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_197 : Imp [] 197 6 := transportMinor tr_197 (by decide +kernel) (a:=197) (b:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_101
def q_129 : List (ℕ × ℕ) := [(145, 7), (385, 7), (165, 6), (177, 6), (197, 6), (201, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_129 : Imp [] 129 8 :=
  imp_okE (e := (129,8)) (E := []) (Q := q_129) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_145 (extendCuts rect_385 (extendCuts rect_165 (extendCuts rect_177 (extendCuts rect_197 (extendCuts rect_201 (emptyCuts)))))))
def tr_69 : List (Nat × Nat) := indices 265 [676, 676, 676, 676, 676, 326, 329, 328, 676, 562, 332, 632, 618, 676, 334, 676, 676, 676, 676, 676, 646, 674, 335, 676, 336, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_69 : Imp [] 69 7 := transportMinor tr_69 (by decide +kernel) (a:=69) (b:=265) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_265
def q_1 : List (ℕ × ℕ) := [(257, 9), (9, 8), (33, 8), (129, 8), (37, 7), (69, 7), (73, 7), (145, 7), (259, 7), (265, 7), (273, 7), (289, 7), (385, 7), (769, 7)]

def data_1 : Prepared := ⟨0x1ffc7ff1ffc7ff1ffc7ff1ffc7ff1ffc00000000001ff0ff87fc3fe1ff0ff87fc3fe1ff0ff87fc0000000, 0x7ff1ffc7ff1ffc7ff1ffc7ff1ffc7ff000000000007fc3fe1ff0ff87fc3fe1ff0ff87fc3fe1ff00000001ffc7ff1ffc7ff1ffc7ff1ffc7ff1ffc00000000001ff0ff87fc3fe1ff0ff87fc3fe1ff0ff87fc0000000, 0x210842108421084210, 0x25294a5294a528c630, [⟨0x7ff1ffc7ff000000000000000000000000000000007003801c00e007003801c00e007003801c000000001800600180060018006001800600180000000000001ff0ff8000000000000000000000000000000000000, 0x4000800000000, 0x0, 0x4000800000000, 0x5⟩,
    ⟨0x7ff00000001ffc0001ffc0000000000000000000004a025012809404a025012809404a02501280000000002000800200080020008002000800200000000000000000000000000000000003fe00000000000000000, 0x21084210000000001, 0x0, 0x21084210000000001, 0x9⟩,
    ⟨0x1ffc000000000000000001ffc0000000000000020810408204102081040820410208104082000000002080820208082020808202080820208000000000000000000003fe00000000000000000ff80000000000, 0x42000000, 0x0, 0x42000000, 0x7⟩,
    ⟨0x7ff0000000000000000000000000000000010008004002001000800400200100080040000000001440510144051014405101440510144000000000000000000000001ff00007fc00000000007fc0000000, 0x80000000100400, 0x0, 0x80000000100400, 0x6⟩,
    ⟨0x1ffc7ff00000000000000000000000000c006003001800c006003001800c0060030000000007001c007001c007001c007001c00700000000000000000007fc3fe1ff000000000000000000000000000, 0x200040000020, 0x0, 0x200040000020, 0x4⟩,
    ⟨0x7ff00007ff00000000000000000005002801400a005002801400a005002801400000000810204081020408102040810204081000000000000000ff800000000000000000001ff00000000000000, 0x1000000800008000, 0x0, 0x1000000800008000, 0x8⟩,
    ⟨0x1ffc7ff1ffc0000000000000003801c00e007003801c00e007003801c00e000000000c003000c003000c003000c003000c0000000000000000000000000000ff87fc00000000000000000000, 0x2100000, 0x0, 0x2100000, 0x3⟩,
    ⟨0x7ff000000000000040020010008004002001000800400200100000001480520148052014805201480520148000000000001ff00007fc0000000ff800000000000000000000000, 0x20000000000000000, 0x0, 0x20000000000000000, 0xa⟩,
    ⟨0x7ff00000000000004002001000800400200100080040020010000000003c00f003c00f003c00f003c00f003c0000000000000000000000000000000003fe1ff0ff87fc0000000, 0x10000000000, 0x0, 0x10000000000, 0x2⟩], 1⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma eqData_1 : prepare q_1 1 9 = data_1 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fast_1 (t h ph : Nat) : chk [] q_1 1 9 t h ph = preparedCheck data_1 9 t h ph := by
  rw [check_prepare, eqData_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma part_1 (t h ph n i : Nat) : component q_1 1 9 t h ph n i = preparedPart data_1 9 t h ph n i := by
  rw [component_prepare, eqData_1]

def ks_1_1 : List Nat := [1528, 1524, 1516, 1500, 1532]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cover_1_1 : omitted data_1 9 1 ks_1_1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma useBand_1_1 {h ph : Nat}
    (hr : ks_1_1.all (fun c => !(canonW data_1.kind (wiresFor data_1 c) && startv data_1.l data_1.m data_1.g data_1.budget 9 1 0 h ph (wiresFor data_1 c))) = true) :
    chk [] q_1 1 9 1 h ph = false :=
  (fast_1 1 h ph).trans (bySupports _ _ _ _ _ _ cover_1_1 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma usePart_1_1 {h ph n i : Nat}
    (hr : ks_1_1.all (fun c => !(Nat.beq (sector (wiresFor data_1 c) n) i &&
        (canonW data_1.kind (wiresFor data_1 c) && startv data_1.l data_1.m data_1.g data_1.budget 9 1 0 h ph (wiresFor data_1 c)))) = true) :
    component q_1 1 9 1 h ph n i = false :=
  (part_1 1 h ph n i).trans (byParts _ _ _ _ _ _ _ _ cover_1_1 hr)
def ks_1_2 : List Nat := [1528, 1524, 1516, 1500, 1532]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cover_1_2 : omitted data_1 9 2 ks_1_2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma useBand_1_2 {h ph : Nat}
    (hr : ks_1_2.all (fun c => !(canonW data_1.kind (wiresFor data_1 c) && startv data_1.l data_1.m data_1.g data_1.budget 9 2 0 h ph (wiresFor data_1 c))) = true) :
    chk [] q_1 1 9 2 h ph = false :=
  (fast_1 2 h ph).trans (bySupports _ _ _ _ _ _ cover_1_2 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma usePart_1_2 {h ph n i : Nat}
    (hr : ks_1_2.all (fun c => !(Nat.beq (sector (wiresFor data_1 c) n) i &&
        (canonW data_1.kind (wiresFor data_1 c) && startv data_1.l data_1.m data_1.g data_1.budget 9 2 0 h ph (wiresFor data_1 c)))) = true) :
    component q_1 1 9 2 h ph n i = false :=
  (part_1 2 h ph n i).trans (byParts _ _ _ _ _ _ _ _ cover_1_2 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_0_0 : chk [] q_1 1 9 0 bandMask0 1 = false := (fast_1 0 bandMask0 1).trans (by decide +kernel)
def m_1_0 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_1_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_1 1 9 0 p.1 p.2 = false := by
  refine ⟨m_1_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_1_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_1_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_0_0 : component q_1 1 9 1 bandMask17 0 11 0 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_0_1 : component q_1 1 9 1 bandMask17 0 11 1 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_0_2 : component q_1 1 9 1 bandMask17 0 11 2 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_0_3 : component q_1 1 9 1 bandMask17 0 11 3 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_0_4 : component q_1 1 9 1 bandMask17 0 11 4 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_0_5 : component q_1 1 9 1 bandMask17 0 11 5 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_0_6 : component q_1 1 9 1 bandMask17 0 11 6 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_0_7 : component q_1 1 9 1 bandMask17 0 11 7 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_0_8 : component q_1 1 9 1 bandMask17 0 11 8 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_0_9 : component q_1 1 9 1 bandMask17 0 11 9 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_0_10 : component q_1 1 9 1 bandMask17 0 11 10 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_0 : chk [] q_1 1 9 1 bandMask17 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_1_1_0_0
  · exact chk_1_1_0_1
  · exact chk_1_1_0_2
  · exact chk_1_1_0_3
  · exact chk_1_1_0_4
  · exact chk_1_1_0_5
  · exact chk_1_1_0_6
  · exact chk_1_1_0_7
  · exact chk_1_1_0_8
  · exact chk_1_1_0_9
  · exact chk_1_1_0_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_1_0 : component q_1 1 9 1 bandMask18 1 11 0 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_1_1 : component q_1 1 9 1 bandMask18 1 11 1 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_1_2 : component q_1 1 9 1 bandMask18 1 11 2 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_1_3 : component q_1 1 9 1 bandMask18 1 11 3 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_1_4 : component q_1 1 9 1 bandMask18 1 11 4 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_1_5 : component q_1 1 9 1 bandMask18 1 11 5 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_1_6 : component q_1 1 9 1 bandMask18 1 11 6 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_1_7 : component q_1 1 9 1 bandMask18 1 11 7 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_1_8 : component q_1 1 9 1 bandMask18 1 11 8 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_1_9 : component q_1 1 9 1 bandMask18 1 11 9 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_1_10 : component q_1 1 9 1 bandMask18 1 11 10 = false := usePart_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_1_1 : chk [] q_1 1 9 1 bandMask18 1 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_1_1_1_0
  · exact chk_1_1_1_1
  · exact chk_1_1_1_2
  · exact chk_1_1_1_3
  · exact chk_1_1_1_4
  · exact chk_1_1_1_5
  · exact chk_1_1_1_6
  · exact chk_1_1_1_7
  · exact chk_1_1_1_8
  · exact chk_1_1_1_9
  · exact chk_1_1_1_10
def m_1_1 : List (ℕ × ℕ) := [(bandMask17, 0), (bandMask18, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_1_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_1 1 9 1 p.1 p.2 = false := by
  refine ⟨m_1_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_1_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_1_1_0
  · exact chk_1_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_2_0 : chk [] q_1 1 9 2 20030587694478904826469782431785773824634247318960559488623022938 0 = false := useBand_1_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_2_1 : chk [] q_1 1 9 2 6297485222660391848009724489131834255089526531176718324954721445 1 = false := useBand_1_2 (by decide +kernel)
def m_1_2 : List (ℕ × ℕ) := [(20030587694478904826469782431785773824634247318960559488623022938, 0), (6297485222660391848009724489131834255089526531176718324954721445, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_1_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_1 1 9 2 p.1 p.2 = false := by
  refine ⟨m_1_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_1_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_1_2_0
  · exact chk_1_2_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_3_0 : chk [] q_1 1 9 3 bandMask0 1 = false := (fast_1 3 bandMask0 1).trans (by decide +kernel)
def m_1_3 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_1_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_1 1 9 3 p.1 p.2 = false := by
  refine ⟨m_1_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_1_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_1_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_4_0 : chk [] q_1 1 9 4 bandMask0 1 = false := (fast_1 4 bandMask0 1).trans (by decide +kernel)
def m_1_4 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_1_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_1 1 9 4 p.1 p.2 = false := by
  refine ⟨m_1_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_1_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_1_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_5_0 : chk [] q_1 1 9 5 bandMask0 1 = false := (fast_1 5 bandMask0 1).trans (by decide +kernel)
def m_1_5 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_1_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_1 1 9 5 p.1 p.2 = false := by
  refine ⟨m_1_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_1_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_1_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_6_0 : chk [] q_1 1 9 6 bandMask0 1 = false := (fast_1 6 bandMask0 1).trans (by decide +kernel)
def m_1_6 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_1_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_1 1 9 6 p.1 p.2 = false := by
  refine ⟨m_1_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_1_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_1_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_7_0 : chk [] q_1 1 9 7 bandMask0 1 = false := (fast_1 7 bandMask0 1).trans (by decide +kernel)
def m_1_7 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_1_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_1 1 9 7 p.1 p.2 = false := by
  refine ⟨m_1_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_1_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_1_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_8_0 : chk [] q_1 1 9 8 bandMask0 1 = false := (fast_1 8 bandMask0 1).trans (by decide +kernel)
def m_1_8 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_1_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_1 1 9 8 p.1 p.2 = false := by
  refine ⟨m_1_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_1_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_1_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_1_9_0 : chk [] q_1 1 9 9 bandMask0 1 = false := (fast_1 9 bandMask0 1).trans (by decide +kernel)
def m_1_9 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_1_9 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_1 1 9 9 p.1 p.2 = false := by
  refine ⟨m_1_9, by decide +kernel, ?_⟩
  intro p h
  simp only [m_1_9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_1_9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_1 : Imp [] 1 10 := by
  apply imp_of (Q := q_1) (Or.inl rfl) (by decide +kernel) (by decide) (by exact extendCuts rect_257 (extendCuts rect_9 (extendCuts rect_33 (extendCuts rect_129 (extendCuts rect_37 (extendCuts rect_69 (extendCuts rect_73 (extendCuts rect_145 (extendCuts rect_259 (extendCuts rect_265 (extendCuts rect_273 (extendCuts rect_289 (extendCuts rect_385 (extendCuts rect_769 (emptyCuts)))))))))))))))
  right
  intro t ht
  interval_cases t
  · exact grade_1_0
  · exact grade_1_1
  · exact grade_1_2
  · exact grade_1_3
  · exact grade_1_4
  · exact grade_1_5
  · exact grade_1_6
  · exact grade_1_7
  · exact grade_1_8
  · exact grade_1_9
def q_178 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_178 : Imp [] 178 4 :=
  imp_okE (e := (178,4)) (E := []) (Q := q_178) (Or.inl rfl) (by decide +kernel) (by simp [q_178])
def tr_166 : List (Nat × Nat) := indices 178 [676, 520, 676, 534, 548, 676, 676, 676, 676, 676, 676, 660, 676, 674, 336, 676, 333, 676, 632, 334, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_166 : Imp [] 166 4 := transportMinor tr_166 (by decide +kernel) (a:=166) (b:=178) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_178
def tr_173 : List (Nat × Nat) := indices 806 [676, 660, 327, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 336, 562, 676, 676, 676, 674, 329, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_173 : Imp [] 173 4 := transportMinor tr_173 (by decide +kernel) (a:=173) (b:=806) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_806
def tr_181 : List (Nat × Nat) := indices 346 [285, 676, 287, 676, 560, 676, 676, 676, 676, 676, 291, 676, 630, 676, 292, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_181 : Imp [] 181 4 := transportMinor tr_181 (by decide +kernel) (a:=181) (b:=346) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_346
def tr_229 : List (Nat × Nat) := indices 806 [676, 632, 334, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 329, 562, 676, 676, 676, 674, 336, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_229 : Imp [] 229 4 := transportMinor tr_229 (by decide +kernel) (a:=229) (b:=806) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_806
def q_164 : List (ℕ × ℕ) := [(165, 6), (180, 5), (166, 4), (173, 4), (181, 4), (229, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_164 : Imp [] 164 7 :=
  imp_okE (e := (164,7)) (E := []) (Q := q_164) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_165 (extendCuts rect_180 (extendCuts rect_166 (extendCuts rect_173 (extendCuts rect_181 (extendCuts rect_229 (emptyCuts)))))))
def tr_38 : List (Nat × Nat) := indices 164 [676, 674, 676, 534, 632, 676, 335, 676, 325, 618, 676, 676, 676, 676, 676, 676, 336, 676, 548, 334, 676, 660, 676, 520, 333, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_38 : Imp [] 38 7 := transportMinor tr_38 (by decide +kernel) (a:=38) (b:=164) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_164
def tr_518 : List (Nat × Nat) := indices 164 [676, 533, 676, 673, 631, 676, 325, 676, 335, 617, 676, 676, 676, 676, 676, 676, 324, 676, 645, 332, 676, 519, 676, 659, 333, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_518 : Imp [] 518 7 := transportMinor tr_518 (by decide +kernel) (a:=518) (b:=164) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_164
def q_134 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_134 : Imp [] 134 6 :=
  imp_okE (e := (134,6)) (E := []) (Q := q_134) (Or.inl rfl) (by decide +kernel) (by simp [q_134])
def q_6 : List (ℕ × ℕ) := [(38, 7), (70, 7), (262, 7), (518, 7), (134, 6), (294, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_6 : Imp [] 6 8 :=
  imp_okE (e := (6,8)) (E := []) (Q := q_6) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_38 (extendCuts rect_70 (extendCuts rect_262 (extendCuts rect_518 (extendCuts rect_134 (extendCuts rect_294 (emptyCuts)))))))
def q_131 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_131 : Imp [] 131 5 :=
  imp_okE (e := (131,5)) (E := []) (Q := q_131) (Or.inl rfl) (by decide +kernel) (by simp [q_131])
def tr_146 : List (Nat × Nat) := indices 131 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 289, 574, 676, 602, 288, 292, 291, 676, 630, 290, 546, 518, 676, 532, 282, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_146 : Imp [] 146 5 := transportMinor tr_146 (by decide +kernel) (a:=146) (b:=131) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_131
def tr_202 : List (Nat × Nat) := indices 180 [676, 604, 676, 534, 674, 676, 330, 676, 324, 646, 676, 676, 676, 676, 676, 676, 331, 676, 548, 336, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_202 : Imp [] 202 5 := transportMinor tr_202 (by decide +kernel) (a:=202) (b:=180) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_180
def q_130 : List (ℕ × ℕ) := [(134, 6), (386, 6), (131, 5), (146, 5), (198, 5), (202, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_130 : Imp [] 130 7 :=
  imp_okE (e := (130,7)) (E := []) (Q := q_130) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_134 (extendCuts rect_386 (extendCuts rect_131 (extendCuts rect_146 (extendCuts rect_198 (extendCuts rect_202 (emptyCuts)))))))
def q_2 : List (ℕ × ℕ) := [(258, 9), (6, 8), (130, 7), (38, 7), (70, 7), (74, 7), (259, 7), (262, 7), (266, 7), (274, 7), (290, 7), (518, 7), (770, 7), (134, 6)]

def data_2 : Prepared := ⟨0x1fc37f0dfc37f0dfc37f0dfc37f0c0007f0dfc37f0dfeeff77fbbfddfeeff77fb80000000000003fddfee, 0x7f0dfc37f0dfc37f0dfc37f0dfc30001fc37f0dfc37fbbfddfeeff77fbbfddfee0000000000000ff77fb9fc37f0dfc37f0dfc37f0dfc37f0c0007f0dfc37f0dfeeff77fbbfddfeeff77fb80000000000003fddfee, 0x210842108421084210, 0x27294a5294a5294a30, [⟨0x7f0dfc37f0c00000000000000000000000000000007003801c00e007003801c000000000000000e007001800600180060018006001800600000060018006001feeff7000000000000000000000000000000000000, 0x200000000000, 0x0, 0x200000000000, 0x5⟩,
    ⟨0x7f0c0000001fc30001fc3000000000000007f0c0004a125092849424a1250928400000000000009424a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1004210840000001, 0x0, 0x1004210840000001, 0x9⟩,
    ⟨0x1fc3000000000000000001fc300000000001fc320890448224112089044822000000000000041120882000800200080020008002000800000080020008000000000003fdc00000000000000000000000000000, 0x2100000, 0x0, 0x2100000, 0x7⟩,
    ⟨0x7f0c000000000000000000000000000000010008004002001000800400000000000000020010001410504141050414105041410504000050414105040000000000001fee0007fb80000000000000001fee, 0x4000000008000, 0x0, 0x4000000008000, 0x6⟩,
    ⟨0x1fc37f0c0000000000000000000000000c006003001800c0060030000000000000001800c007001c007001c007001c007001c000001c007001c000000007fbbfddfee00000000000000000000000000, 0x10002000000, 0x0, 0x10002000000, 0x4⟩,
    ⟨0x7f0c0007f0c0000000000000000005002801400a0050028014000000000000000a00500802200880220088022008802200800020088022008000ff7000000000000000000000000000003fdc000, 0x20000000000000400, 0x0, 0x20000000000000400, 0x8⟩,
    ⟨0x1fc37f0dfc30000000000000003801c00e007003801c00e0000000000000007003800c003000c003000c003000c0030000003000c003000000000000000000ff77fb80000000000000000000, 0x20080000800108020, 0x0, 0x20080000800108020, 0x3⟩,
    ⟨0x1fc37f0dfc3003801c00e007003801c00e00000000000000070038003000c003000c003000c003000c000000c003000c000000000000000000000000000000000003fddfee, 0x40000000, 0x0, 0x40000000, 0x1⟩,
    ⟨0x1fc300000000020010008004002001000800000000000000040021480520148052014805201480520000052014805201fee0007fb8000000ff700000000000000000000000, 0x1080000000000000, 0x0, 0x1080000000000000, 0xa⟩], 2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma eqData_2 : prepare q_2 2 9 = data_2 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fast_2 (t h ph : Nat) : chk [] q_2 2 9 t h ph = preparedCheck data_2 9 t h ph := by
  rw [check_prepare, eqData_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma part_2 (t h ph n i : Nat) : component q_2 2 9 t h ph n i = preparedPart data_2 9 t h ph n i := by
  rw [component_prepare, eqData_2]

def ks_2_1 : List Nat := [1528, 1522, 1514, 1498, 1530]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cover_2_1 : omitted data_2 9 1 ks_2_1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma useBand_2_1 {h ph : Nat}
    (hr : ks_2_1.all (fun c => !(canonW data_2.kind (wiresFor data_2 c) && startv data_2.l data_2.m data_2.g data_2.budget 9 1 0 h ph (wiresFor data_2 c))) = true) :
    chk [] q_2 2 9 1 h ph = false :=
  (fast_2 1 h ph).trans (bySupports _ _ _ _ _ _ cover_2_1 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma usePart_2_1 {h ph n i : Nat}
    (hr : ks_2_1.all (fun c => !(Nat.beq (sector (wiresFor data_2 c) n) i &&
        (canonW data_2.kind (wiresFor data_2 c) && startv data_2.l data_2.m data_2.g data_2.budget 9 1 0 h ph (wiresFor data_2 c)))) = true) :
    component q_2 2 9 1 h ph n i = false :=
  (part_2 1 h ph n i).trans (byParts _ _ _ _ _ _ _ _ cover_2_1 hr)
def ks_2_2 : List Nat := [1528, 1522, 1514, 1498, 1530]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cover_2_2 : omitted data_2 9 2 ks_2_2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma useBand_2_2 {h ph : Nat}
    (hr : ks_2_2.all (fun c => !(canonW data_2.kind (wiresFor data_2 c) && startv data_2.l data_2.m data_2.g data_2.budget 9 2 0 h ph (wiresFor data_2 c))) = true) :
    chk [] q_2 2 9 2 h ph = false :=
  (fast_2 2 h ph).trans (bySupports _ _ _ _ _ _ cover_2_2 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma usePart_2_2 {h ph n i : Nat}
    (hr : ks_2_2.all (fun c => !(Nat.beq (sector (wiresFor data_2 c) n) i &&
        (canonW data_2.kind (wiresFor data_2 c) && startv data_2.l data_2.m data_2.g data_2.budget 9 2 0 h ph (wiresFor data_2 c)))) = true) :
    component q_2 2 9 2 h ph n i = false :=
  (part_2 2 h ph n i).trans (byParts _ _ _ _ _ _ _ _ cover_2_2 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_0_0 : chk [] q_2 2 9 0 bandMask0 1 = false := (fast_2 0 bandMask0 1).trans (by decide +kernel)
def m_2_0 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_2_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_2 2 9 0 p.1 p.2 = false := by
  refine ⟨m_2_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_2_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_2_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_0_0 : component q_2 2 9 1 bandMask19 0 11 0 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_0_1 : component q_2 2 9 1 bandMask19 0 11 1 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_0_2 : component q_2 2 9 1 bandMask19 0 11 2 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_0_3 : component q_2 2 9 1 bandMask19 0 11 3 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_0_4 : component q_2 2 9 1 bandMask19 0 11 4 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_0_5 : component q_2 2 9 1 bandMask19 0 11 5 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_0_6 : component q_2 2 9 1 bandMask19 0 11 6 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_0_7 : component q_2 2 9 1 bandMask19 0 11 7 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_0_8 : component q_2 2 9 1 bandMask19 0 11 8 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_0_9 : component q_2 2 9 1 bandMask19 0 11 9 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_0_10 : component q_2 2 9 1 bandMask19 0 11 10 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_0 : chk [] q_2 2 9 1 bandMask19 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_2_1_0_0
  · exact chk_2_1_0_1
  · exact chk_2_1_0_2
  · exact chk_2_1_0_3
  · exact chk_2_1_0_4
  · exact chk_2_1_0_5
  · exact chk_2_1_0_6
  · exact chk_2_1_0_7
  · exact chk_2_1_0_8
  · exact chk_2_1_0_9
  · exact chk_2_1_0_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_1_0 : component q_2 2 9 1 bandMask20 0 11 0 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_1_1 : component q_2 2 9 1 bandMask20 0 11 1 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_1_2 : component q_2 2 9 1 bandMask20 0 11 2 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_1_3 : component q_2 2 9 1 bandMask20 0 11 3 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_1_4 : component q_2 2 9 1 bandMask20 0 11 4 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_1_5 : component q_2 2 9 1 bandMask20 0 11 5 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_1_6 : component q_2 2 9 1 bandMask20 0 11 6 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_1_7 : component q_2 2 9 1 bandMask20 0 11 7 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_1_8 : component q_2 2 9 1 bandMask20 0 11 8 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_1_9 : component q_2 2 9 1 bandMask20 0 11 9 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_1_10 : component q_2 2 9 1 bandMask20 0 11 10 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_1 : chk [] q_2 2 9 1 bandMask20 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_2_1_1_0
  · exact chk_2_1_1_1
  · exact chk_2_1_1_2
  · exact chk_2_1_1_3
  · exact chk_2_1_1_4
  · exact chk_2_1_1_5
  · exact chk_2_1_1_6
  · exact chk_2_1_1_7
  · exact chk_2_1_1_8
  · exact chk_2_1_1_9
  · exact chk_2_1_1_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_2_0 : component q_2 2 9 1 bandMask21 0 11 0 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_2_1 : component q_2 2 9 1 bandMask21 0 11 1 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_2_2 : component q_2 2 9 1 bandMask21 0 11 2 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_2_3 : component q_2 2 9 1 bandMask21 0 11 3 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_2_4 : component q_2 2 9 1 bandMask21 0 11 4 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_2_5 : component q_2 2 9 1 bandMask21 0 11 5 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_2_6 : component q_2 2 9 1 bandMask21 0 11 6 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_2_7 : component q_2 2 9 1 bandMask21 0 11 7 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_2_8 : component q_2 2 9 1 bandMask21 0 11 8 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_2_9 : component q_2 2 9 1 bandMask21 0 11 9 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_2_10 : component q_2 2 9 1 bandMask21 0 11 10 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_2 : chk [] q_2 2 9 1 bandMask21 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_2_1_2_0
  · exact chk_2_1_2_1
  · exact chk_2_1_2_2
  · exact chk_2_1_2_3
  · exact chk_2_1_2_4
  · exact chk_2_1_2_5
  · exact chk_2_1_2_6
  · exact chk_2_1_2_7
  · exact chk_2_1_2_8
  · exact chk_2_1_2_9
  · exact chk_2_1_2_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_3_0 : component q_2 2 9 1 bandMask22 1 11 0 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_3_1 : component q_2 2 9 1 bandMask22 1 11 1 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_3_2 : component q_2 2 9 1 bandMask22 1 11 2 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_3_3 : component q_2 2 9 1 bandMask22 1 11 3 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_3_4 : component q_2 2 9 1 bandMask22 1 11 4 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_3_5 : component q_2 2 9 1 bandMask22 1 11 5 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_3_6 : component q_2 2 9 1 bandMask22 1 11 6 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_3_7 : component q_2 2 9 1 bandMask22 1 11 7 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_3_8 : component q_2 2 9 1 bandMask22 1 11 8 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_3_9 : component q_2 2 9 1 bandMask22 1 11 9 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_3_10 : component q_2 2 9 1 bandMask22 1 11 10 = false := usePart_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_3 : chk [] q_2 2 9 1 bandMask22 1 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_2_1_3_0
  · exact chk_2_1_3_1
  · exact chk_2_1_3_2
  · exact chk_2_1_3_3
  · exact chk_2_1_3_4
  · exact chk_2_1_3_5
  · exact chk_2_1_3_6
  · exact chk_2_1_3_7
  · exact chk_2_1_3_8
  · exact chk_2_1_3_9
  · exact chk_2_1_3_10
def m_2_1 : List (ℕ × ℕ) := [(bandMask19, 0), (bandMask20, 0), (bandMask21, 0), (bandMask22, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_2_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_2 2 9 1 p.1 p.2 = false := by
  refine ⟨m_2_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_2_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact chk_2_1_0
  · exact chk_2_1_1
  · exact chk_2_1_2
  · exact chk_2_1_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_2_0 : chk [] q_2 2 9 2 21445765671808151984039988287245598046193250486081174130958677781 1 = false := useBand_2_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_2_1 : chk [] q_2 2 9 2 4882307245331144690439518633672010033530523364056103682619066602 0 = false := useBand_2_2 (by decide +kernel)
def m_2_2 : List (ℕ × ℕ) := [(21445765671808151984039988287245598046193250486081174130958677781, 1), (4882307245331144690439518633672010033530523364056103682619066602, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_2_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_2 2 9 2 p.1 p.2 = false := by
  refine ⟨m_2_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_2_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_2_2_0
  · exact chk_2_2_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_3_0 : chk [] q_2 2 9 3 bandMask0 1 = false := (fast_2 3 bandMask0 1).trans (by decide +kernel)
def m_2_3 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_2_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_2 2 9 3 p.1 p.2 = false := by
  refine ⟨m_2_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_2_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_2_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_4_0 : chk [] q_2 2 9 4 bandMask0 1 = false := (fast_2 4 bandMask0 1).trans (by decide +kernel)
def m_2_4 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_2_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_2 2 9 4 p.1 p.2 = false := by
  refine ⟨m_2_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_2_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_2_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_5_0 : chk [] q_2 2 9 5 bandMask0 1 = false := (fast_2 5 bandMask0 1).trans (by decide +kernel)
def m_2_5 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_2_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_2 2 9 5 p.1 p.2 = false := by
  refine ⟨m_2_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_2_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_2_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_6_0 : chk [] q_2 2 9 6 bandMask0 1 = false := (fast_2 6 bandMask0 1).trans (by decide +kernel)
def m_2_6 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_2_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_2 2 9 6 p.1 p.2 = false := by
  refine ⟨m_2_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_2_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_2_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_7_0 : chk [] q_2 2 9 7 bandMask0 1 = false := (fast_2 7 bandMask0 1).trans (by decide +kernel)
def m_2_7 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_2_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_2 2 9 7 p.1 p.2 = false := by
  refine ⟨m_2_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_2_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_2_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_8_0 : chk [] q_2 2 9 8 bandMask0 1 = false := (fast_2 8 bandMask0 1).trans (by decide +kernel)
def m_2_8 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_2_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_2 2 9 8 p.1 p.2 = false := by
  refine ⟨m_2_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_2_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_2_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_9_0 : chk [] q_2 2 9 9 bandMask0 1 = false := (fast_2 9 bandMask0 1).trans (by decide +kernel)
def m_2_9 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_2_9 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_2 2 9 9 p.1 p.2 = false := by
  refine ⟨m_2_9, by decide +kernel, ?_⟩
  intro p h
  simp only [m_2_9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_2_9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_2 : Imp [] 2 10 := by
  apply imp_of (Q := q_2) (Or.inl rfl) (by decide +kernel) (by decide) (by exact extendCuts rect_258 (extendCuts rect_6 (extendCuts rect_130 (extendCuts rect_38 (extendCuts rect_70 (extendCuts rect_74 (extendCuts rect_259 (extendCuts rect_262 (extendCuts rect_266 (extendCuts rect_274 (extendCuts rect_290 (extendCuts rect_518 (extendCuts rect_770 (extendCuts rect_134 (emptyCuts)))))))))))))))
  right
  intro t ht
  interval_cases t
  · exact grade_2_0
  · exact grade_2_1
  · exact grade_2_2
  · exact grade_2_3
  · exact grade_2_4
  · exact grade_2_5
  · exact grade_2_6
  · exact grade_2_7
  · exact grade_2_8
  · exact grade_2_9
def tr_68 : List (Nat × Nat) := indices 72 [324, 676, 325, 534, 548, 326, 676, 328, 329, 562, 332, 676, 618, 632, 334, 676, 676, 676, 676, 676, 646, 676, 335, 674, 336, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_68 : Imp [] 68 9 := transportMinor tr_68 (by decide +kernel) (a:=68) (b:=72) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_72
def tr_20 : List (Nat × Nat) := indices 768 [285, 518, 291, 676, 676, 284, 282, 290, 676, 676, 287, 532, 630, 676, 676, 286, 283, 616, 676, 676, 560, 546, 292, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_20 : Imp [] 20 8 := transportMinor tr_20 (by decide +kernel) (a:=20) (b:=768) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_768
def tr_52 : List (Nat × Nat) := indices 770 [285, 518, 291, 676, 676, 676, 676, 676, 676, 676, 287, 532, 630, 676, 676, 286, 283, 616, 676, 676, 560, 546, 292, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_52 : Imp [] 52 7 := transportMinor tr_52 (by decide +kernel) (a:=52) (b:=770) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_770
def tr_100 : List (Nat × Nat) := indices 770 [335, 674, 336, 676, 676, 676, 676, 676, 676, 676, 325, 534, 548, 676, 676, 328, 329, 562, 676, 676, 618, 632, 334, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_100 : Imp [] 100 7 := transportMinor tr_100 (by decide +kernel) (a:=100) (b:=770) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_770
def q_36 : List (ℕ × ℕ) := [(37, 7), (38, 7), (52, 7), (100, 7), (164, 7), (292, 7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_36 : Imp [] 36 8 :=
  imp_okE (e := (36,8)) (E := []) (Q := q_36) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_37 (extendCuts rect_38 (extendCuts rect_52 (extendCuts rect_100 (extendCuts rect_164 (extendCuts rect_292 (emptyCuts)))))))
def tr_196 : List (Nat × Nat) := indices 770 [332, 632, 334, 676, 676, 676, 676, 676, 676, 676, 324, 534, 548, 676, 676, 326, 329, 562, 676, 676, 646, 674, 336, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_196 : Imp [] 196 7 := transportMinor tr_196 (by decide +kernel) (a:=196) (b:=770) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_770
def tr_148 : List (Nat × Nat) := indices 584 [285, 676, 291, 518, 676, 284, 676, 290, 282, 676, 287, 676, 630, 532, 676, 676, 676, 676, 676, 676, 560, 676, 292, 546, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_148 : Imp [] 148 6 := transportMinor tr_148 (by decide +kernel) (a:=148) (b:=584) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_584
def q_132 : List (ℕ × ℕ) := [(164, 7), (196, 7), (388, 7), (134, 6), (148, 6), (165, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_132 : Imp [] 132 8 :=
  imp_okE (e := (132,8)) (E := []) (Q := q_132) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_164 (extendCuts rect_196 (extendCuts rect_388 (extendCuts rect_134 (extendCuts rect_148 (extendCuts rect_165 (emptyCuts)))))))
def tr_176 : List (Nat × Nat) := indices 164 [676, 518, 676, 532, 546, 676, 285, 676, 287, 560, 676, 676, 676, 676, 676, 676, 291, 676, 630, 292, 676, 574, 676, 602, 289, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_176 : Imp [] 176 7 := transportMinor tr_176 (by decide +kernel) (a:=176) (b:=164) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_164
def q_144 : List (ℕ × ℕ) := [(145, 7), (176, 7), (148, 6), (177, 6), (146, 5), (400, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_144 : Imp [] 144 8 :=
  imp_okE (e := (144,8)) (E := []) (Q := q_144) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_145 (extendCuts rect_176 (extendCuts rect_148 (extendCuts rect_177 (extendCuts rect_146 (extendCuts rect_400 (emptyCuts)))))))
def tr_516 : List (Nat × Nat) := indices 144 [329, 533, 676, 673, 631, 328, 325, 676, 335, 617, 327, 519, 676, 659, 333, 326, 324, 676, 645, 332, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_516 : Imp [] 516 8 := transportMinor tr_516 (by decide +kernel) (a:=516) (b:=144) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_144
def tr_84 : List (Nat × Nat) := indices 259 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 283, 532, 546, 676, 282, 286, 287, 560, 676, 284, 616, 630, 292, 676, 290, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_84 : Imp [] 84 7 := transportMinor tr_84 (by decide +kernel) (a:=84) (b:=259) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_259
def q_4 : List (ℕ × ℕ) := [(68, 9), (260, 9), (6, 8), (20, 8), (36, 8), (132, 8), (516, 8), (37, 7), (38, 7), (52, 7), (69, 7), (70, 7), (76, 7), (84, 7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_4 : Imp [] 4 10 :=
  imp_okE (e := (4,10)) (E := []) (Q := q_4) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_68 (extendCuts rect_260 (extendCuts rect_6 (extendCuts rect_20 (extendCuts rect_36 (extendCuts rect_132 (extendCuts rect_516 (extendCuts rect_37 (extendCuts rect_38 (extendCuts rect_52 (extendCuts rect_69 (extendCuts rect_70 (extendCuts rect_76 (extendCuts rect_84 (emptyCuts)))))))))))))))
def q_8 : List (ℕ × ℕ) := [(72, 9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_8 : Imp [] 8 9 :=
  imp_okE (e := (8,9)) (E := []) (Q := q_8) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_72 (emptyCuts))
def tr_117 : List (Nat × Nat) := indices 806 [676, 616, 286, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 292, 560, 676, 676, 676, 630, 287, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_117 : Imp [] 117 4 := transportMinor tr_117 (by decide +kernel) (a:=117) (b:=806) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_806
def tr_121 : List (Nat × Nat) := indices 806 [676, 585, 258, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 261, 557, 676, 676, 676, 599, 259, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_121 : Imp [] 121 4 := transportMinor tr_121 (by decide +kernel) (a:=121) (b:=806) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_806
def tr_241 : List (Nat × Nat) := indices 806 [676, 602, 289, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 287, 560, 676, 676, 676, 630, 292, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_241 : Imp [] 241 4 := transportMinor tr_241 (by decide +kernel) (a:=241) (b:=806) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_806
def q_112 : List (ℕ × ℕ) := [(116, 6), (120, 6), (368, 5), (117, 4), (121, 4), (241, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_112 : Imp [] 112 7 :=
  imp_okE (e := (112,7)) (E := []) (Q := q_112) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_116 (extendCuts rect_120 (extendCuts rect_368 (extendCuts rect_117 (extendCuts rect_121 (extendCuts rect_241 (emptyCuts)))))))
def tr_53 : List (Nat × Nat) := indices 281 [676, 676, 676, 676, 676, 285, 286, 287, 676, 560, 291, 616, 630, 676, 292, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_53 : Imp [] 53 5 := transportMinor tr_53 (by decide +kernel) (a:=53) (b:=281) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_281
def q_48 : List (ℕ × ℕ) := [(304, 8), (52, 7), (112, 7), (176, 7), (116, 6), (120, 6), (177, 6), (305, 6), (306, 6), (308, 6), (312, 6), (53, 5), (180, 5), (368, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_48_0_0 : chk [] q_48 48 8 0 bandMask0 1 = false := by decide +kernel
def m_48_0 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_48_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_48 48 8 0 p.1 p.2 = false := by
  refine ⟨m_48_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_48_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_48_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_48_1_0 : chk [] q_48 48 8 1 22294672518655419602993354091374853108063050603202062496634488676 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_48_1_1 : chk [] q_48 48 8 1 4033400398483877071486152829542754971660723246935215316943255707 1 = false := by decide +kernel
def m_48_1 : List (ℕ × ℕ) := [(22294672518655419602993354091374853108063050603202062496634488676, 0), (4033400398483877071486152829542754971660723246935215316943255707, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_48_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_48 48 8 1 p.1 p.2 = false := by
  refine ⟨m_48_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_48_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_48_1_0
  · exact chk_48_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_48_2_0 : chk [] q_48 48 8 2 bandMask0 1 = false := by decide +kernel
def m_48_2 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_48_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_48 48 8 2 p.1 p.2 = false := by
  refine ⟨m_48_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_48_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_48_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_48_3_0 : chk [] q_48 48 8 3 bandMask0 1 = false := by decide +kernel
def m_48_3 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_48_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_48 48 8 3 p.1 p.2 = false := by
  refine ⟨m_48_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_48_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_48_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_48_4_0 : chk [] q_48 48 8 4 bandMask0 1 = false := by decide +kernel
def m_48_4 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_48_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_48 48 8 4 p.1 p.2 = false := by
  refine ⟨m_48_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_48_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_48_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_48_5_0 : chk [] q_48 48 8 5 bandMask0 1 = false := by decide +kernel
def m_48_5 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_48_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_48 48 8 5 p.1 p.2 = false := by
  refine ⟨m_48_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_48_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_48_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_48_6_0 : chk [] q_48 48 8 6 bandMask0 1 = false := by decide +kernel
def m_48_6 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_48_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_48 48 8 6 p.1 p.2 = false := by
  refine ⟨m_48_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_48_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_48_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_48_7_0 : chk [] q_48 48 8 7 bandMask0 1 = false := by decide +kernel
def m_48_7 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_48_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_48 48 8 7 p.1 p.2 = false := by
  refine ⟨m_48_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_48_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_48_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_48_8_0 : chk [] q_48 48 8 8 bandMask0 1 = false := by decide +kernel
def m_48_8 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_48_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_48 48 8 8 p.1 p.2 = false := by
  refine ⟨m_48_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_48_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_48_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_48 : Imp [] 48 9 := by
  apply imp_of (Q := q_48) (Or.inl rfl) (by decide +kernel) (by decide) (by exact extendCuts rect_304 (extendCuts rect_52 (extendCuts rect_112 (extendCuts rect_176 (extendCuts rect_116 (extendCuts rect_120 (extendCuts rect_177 (extendCuts rect_305 (extendCuts rect_306 (extendCuts rect_308 (extendCuts rect_312 (extendCuts rect_53 (extendCuts rect_180 (extendCuts rect_368 (emptyCuts)))))))))))))))
  right
  intro t ht
  interval_cases t
  · exact grade_48_0
  · exact grade_48_1
  · exact grade_48_2
  · exact grade_48_3
  · exact grade_48_4
  · exact grade_48_5
  · exact grade_48_6
  · exact grade_48_7
  · exact grade_48_8
def q_80 : List (ℕ × ℕ) := [(84, 7), (88, 7), (112, 7), (336, 6), (116, 6), (120, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_80 : Imp [] 80 8 :=
  imp_okE (e := (80,8)) (E := []) (Q := q_80) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_84 (extendCuts rect_88 (extendCuts rect_112 (extendCuts rect_336 (extendCuts rect_116 (extendCuts rect_120 (emptyCuts)))))))
def q_16 : List (ℕ × ℕ) := [(48, 9), (272, 9), (20, 8), (80, 8), (144, 8), (304, 8), (52, 7), (84, 7), (88, 7), (112, 7), (145, 7), (176, 7), (273, 7), (274, 7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_16 : Imp [] 16 10 :=
  imp_okE (e := (16,10)) (E := []) (Q := q_16) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_48 (extendCuts rect_272 (extendCuts rect_20 (extendCuts rect_80 (extendCuts rect_144 (extendCuts rect_304 (extendCuts rect_52 (extendCuts rect_84 (extendCuts rect_88 (extendCuts rect_112 (extendCuts rect_145 (extendCuts rect_176 (extendCuts rect_273 (extendCuts rect_274 (emptyCuts)))))))))))))))
def q_64 : List (ℕ × ℕ) := [(68, 9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_64 : Imp [] 64 9 :=
  imp_okE (e := (64,9)) (E := []) (Q := q_64) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_68 (emptyCuts))
def q_128 : List (ℕ × ℕ) := [(129, 8), (132, 8), (144, 8), (384, 8), (130, 7), (145, 7), (164, 7), (176, 7), (196, 7), (200, 7), (385, 7), (388, 7), (392, 7), (134, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_128 : Imp [] 128 9 :=
  imp_okE (e := (128,9)) (E := []) (Q := q_128) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_129 (extendCuts rect_132 (extendCuts rect_144 (extendCuts rect_384 (extendCuts rect_130 (extendCuts rect_145 (extendCuts rect_164 (extendCuts rect_176 (extendCuts rect_196 (extendCuts rect_200 (extendCuts rect_385 (extendCuts rect_388 (extendCuts rect_392 (extendCuts rect_134 (emptyCuts)))))))))))))))
def q_96 : List (ℕ × ℕ) := [(100, 7), (104, 7), (112, 7), (352, 6), (101, 6), (105, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_96 : Imp [] 96 8 :=
  imp_okE (e := (96,8)) (E := []) (Q := q_96) (Or.inl rfl) (by decide +kernel) (by exact extendCuts rect_100 (extendCuts rect_104 (extendCuts rect_112 (extendCuts rect_352 (extendCuts rect_101 (extendCuts rect_105 (emptyCuts)))))))
def tr_580 : List (Nat × Nat) := indices 584 [324, 676, 325, 533, 676, 326, 676, 328, 329, 676, 332, 676, 617, 631, 676, 676, 676, 676, 676, 676, 645, 676, 335, 673, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_580 : Imp [] 580 6 := transportMinor tr_580 (by decide +kernel) (a:=580) (b:=584) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_584
def tr_532 : List (Nat × Nat) := indices 400 [287, 629, 676, 676, 531, 285, 291, 676, 676, 517, 286, 615, 676, 676, 283, 284, 290, 676, 676, 282, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_532 : Imp [] 532 5 := transportMinor tr_532 (by decide +kernel) (a:=532) (b:=400) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_400
def tr_644 : List (Nat × Nat) := indices 131 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 333, 517, 676, 657, 327, 332, 324, 676, 643, 326, 629, 531, 676, 671, 329, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_644 : Imp [] 644 5 := transportMinor tr_644 (by decide +kernel) (a:=644) (b:=131) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_131
def tr_45 : List (Nat × Nat) := indices 281 [676, 676, 676, 676, 676, 328, 327, 329, 676, 562, 335, 660, 674, 676, 336, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_45 : Imp [] 45 5 := transportMinor tr_45 (by decide +kernel) (a:=45) (b:=281) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_281
def tr_85 : List (Nat × Nat) := indices 281 [676, 676, 676, 676, 676, 284, 286, 287, 676, 560, 290, 616, 630, 676, 292, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_85 : Imp [] 85 5 := transportMinor tr_85 (by decide +kernel) (a:=85) (b:=281) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_281
def tr_89 : List (Nat × Nat) := indices 281 [676, 676, 676, 676, 676, 256, 258, 259, 676, 557, 260, 585, 599, 676, 261, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_89 : Imp [] 89 5 := transportMinor tr_89 (by decide +kernel) (a:=89) (b:=281) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_281
def tr_106 : List (Nat × Nat) := indices 180 [676, 674, 676, 534, 604, 676, 335, 676, 325, 590, 676, 676, 676, 676, 676, 676, 336, 676, 548, 331, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_106 : Imp [] 106 5 := transportMinor tr_106 (by decide +kernel) (a:=106) (b:=180) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_180
def tr_153 : List (Nat × Nat) := indices 281 [676, 676, 676, 676, 676, 256, 257, 259, 676, 557, 260, 571, 599, 676, 261, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_153 : Imp [] 153 5 := transportMinor tr_153 (by decide +kernel) (a:=153) (b:=281) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_281
def tr_209 : List (Nat × Nat) := indices 323 [676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 289, 676, 602, 676, 288, 292, 676, 630, 676, 290, 560, 676, 287, 676, 284, 676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_209 : Imp [] 209 5 := transportMinor tr_209 (by decide +kernel) (a:=209) (b:=323) (by decide +kernel) (by decide +kernel) (by decide +kernel) rect_323
def q_0 : List (ℕ × ℕ) := [(256, 11), (1, 10), (2, 10), (4, 10), (8, 9), (16, 10), (64, 9), (128, 9), (48, 9), (68, 9), (72, 9), (257, 9), (258, 9), (260, 9), (264, 9), (272, 9), (6, 8), (9, 8), (20, 8), (33, 8), (36, 8), (80, 8), (96, 8), (129, 8), (132, 8), (144, 8), (384, 8), (516, 8), (768, 8), (304, 8), (130, 7), (320, 7), (37, 7), (38, 7), (52, 7), (69, 7), (70, 7), (73, 7), (74, 7), (76, 7), (84, 7), (88, 7), (100, 7), (104, 7), (112, 7), (145, 7), (164, 7), (176, 7), (196, 7), (200, 7), (259, 7), (262, 7), (265, 7), (266, 7), (268, 7), (273, 7), (274, 7), (276, 7), (280, 7), (289, 7), (290, 7), (292, 7), (296, 7), (385, 7), (388, 7), (392, 7), (518, 7), (769, 7), (770, 7), (772, 7), (134, 6), (148, 6), (336, 6), (352, 6), (386, 6), (580, 6), (584, 6), (776, 6), (101, 6), (105, 6), (116, 6), (120, 6), (165, 6), (177, 6), (197, 6), (201, 6), (204, 6), (293, 6), (294, 6), (297, 6), (305, 6), (306, 6), (308, 6), (312, 6), (325, 6), (326, 6), (329, 6), (330, 6), (393, 6), (396, 6), (771, 6), (774, 6), (131, 5), (146, 5), (400, 5), (532, 5), (644, 5), (784, 5), (45, 5), (53, 5), (77, 5), (85, 5), (89, 5), (102, 5), (106, 5), (153, 5), (180, 5), (198, 5), (202, 5), (209, 5)]

def data_0 : Prepared := ⟨0x1fff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffe, 0x7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ff9fff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffe, 0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210, 0xb5ad6b5ad6b5ad6b5ad6b5ab5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad694a5294a5294a5294a5294a5294a5294a5294a5294a5294a52739ce739ce739ce7394a5294a5294a328c630, [⟨0x7ffdfff7ffc00000000000000000000000000000007003801c00e007003801c00e007003801c00e007001800600180060018006001800600180060018006001ffefff000000000000000000000000000000000000, 0x80010800108020080210800000000000210840000000080210000000001080000000000000004210800000000080210002100000004000002000020000200040008000000010002000000, 0x0, 0x80010800108020080210800000000000210840000000080210000000001080000000000000004210800000000080210002100000004000002000020000200040008000000010002000000, 0x5⟩,
    ⟨0x7ffc0000001fff0001fff000000000000007ffc0004a125092849424a125092849424a125092849424a1002000800200080020008002000800200080020008000000000000000000000003ffc0000000000000000, 0x80010002108421084210842108000000000002000421000210802108421084210842108400000000000000000000000802100400000000000008421080000000000001, 0x0, 0x80010002108421084210842108000000000002000421000210802108421084210842108400000000000000000000000802100400000000000008421080000000000001, 0x9⟩,
    ⟨0x1fff000000000000000001fff00000000001fff20890448224112089044822411208904482241120882080820208082020808202080820208082020808200000000003ffc0000000000000000fff0000000000, 0x84200042108400000000000000021084000000000421000210840108021000000000000000000000000000021000010842108421080000800000000004200000000000004200040000000, 0x0, 0x84200042108400000000000000021084000000000421000210840108021000000000000000000000000000021000010842108421080000800000000004200000000000004200040000000, 0x7⟩,
    ⟨0x7ffc000000000000000000000000000000010008004002001000800400200100080040020010001450514145051414505141450514145051414505140000000000001ffe0007ff80000000007ff8001ffe, 0x10042000021000000000000000000210842108000084210840000020000000000000421080000000000000084010840000000004210002000000004010800000000000010000000000, 0x0, 0x10042000021000000000000000000210842108000084210840000020000000000000421080000000000000084010840000000004210002000000004010800000000000010000000000, 0x6⟩,
    ⟨0x1fff7ffc0000000000000000000000000c006003001800c006003001800c006003001800c007001c007001c007001c007001c007001c007001c000000007ffbffdffe00000000000000000000000000, 0x4000840100401000000000008421000200002000420000200802100000000000002000400004000042100020000000802008420000000000000000000000002000400004000000100000, 0x0, 0x4000840100401000000000008421000200002000420000200802100000000000002000400004000042100020000000802008420000000000000000000000002000400004000000100000, 0x4⟩,
    ⟨0x7ffc0007ffc0000000000000000005002801400a005002801400a005002801400a00500812204881220488122048812204881220488122048000fff00000000000000000001ffe0000003ffc000, 0x84210800000000004010840008400000000000000421084000000000400084000002108000000000000000021084200000000000000000040000421080000000000000000000800000000, 0x0, 0x84210800000000004010840008400000000000000421084000000000400084000002108000000000000000021084200000000000000000040000421080000000000000000000800000000, 0x8⟩,
    ⟨0x1fff7ffdfff0000000000000003801c00e007003801c00e007003801c00e007003800c003000c003000c003000c003000c003000c003000000000000000000fff7ff80000000000000000000, 0x210002008421004200002008000084010000108401004010040008000084200040100020000200040008001004000040108001084210000008001000010040100020000200000008000, 0x0, 0x210002008421004200002008000084010000108401004010040008000084200040100020000200040008001004000040108001084210000008001000010040100020000200000008000, 0x3⟩,
    ⟨0x7ffdfff0000000006003001800c006003001800c006003001800c0061480520148052014805201480520148052014805201ffe0007ff8000000fff00000000000000000000000, 0x84200002100000000000000000000000000002108000000210840000000000000000000000000000000000000000000000108000000000000000000000000000000000, 0x0, 0x84200002100000000000000000000000000002108000000210840000000000000000000000000000000000000000000000108000000000000000000000000000000000, 0xa⟩,
    ⟨0x7ffc0000000000004002001000800400200100080040020010008004003c00f003c00f003c00f003c00f003c00f003c00f000000000000000000000003ffdffefff7ff8000000, 0x4200042000000000000842100020080000800100000000000000000400004010040000001000010002008400000000000000401000200040000000000000000100001000000000000400, 0x0, 0x4200042000000000000842100020080000800100000000000000000400004010040000001000010002008400000000000000401000200040000000000000000100001000000000000400, 0x2⟩,
    ⟨0x1fff7ffdfff003801c00e007003801c00e007003801c00e0070038003000c003000c003000c003000c003000c003000c000000000000000000000000000000000003ffdffe, 0x80000800108421000000040100401004000042008021084000840000000000000800008000080000800100400000200000000020080010000000000080000802000000080000000000020, 0x0, 0x80000800108421000000040100401004000042008021084000840000000000000800008000080000800100400000200000000020080010000000000080000802000000080000000000020, 0x1⟩], 0⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma eqData_0 : prepare q_0 0 11 = data_0 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fast_0 (t h ph : Nat) : chk [] q_0 0 11 t h ph = preparedCheck data_0 11 t h ph := by
  rw [check_prepare, eqData_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma part_0 (t h ph n i : Nat) : component q_0 0 11 t h ph n i = preparedPart data_0 11 t h ph n i := by
  rw [component_prepare, eqData_0]

def ks_0_1 : List Nat := [1532, 1530, 1526, 1518, 1502, 1534]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cover_0_1 : omitted data_0 11 1 ks_0_1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma useBand_0_1 {h ph : Nat}
    (hr : ks_0_1.all (fun c => !(canonW data_0.kind (wiresFor data_0 c) && startv data_0.l data_0.m data_0.g data_0.budget 11 1 0 h ph (wiresFor data_0 c))) = true) :
    chk [] q_0 0 11 1 h ph = false :=
  (fast_0 1 h ph).trans (bySupports _ _ _ _ _ _ cover_0_1 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma usePart_0_1 {h ph n i : Nat}
    (hr : ks_0_1.all (fun c => !(Nat.beq (sector (wiresFor data_0 c) n) i &&
        (canonW data_0.kind (wiresFor data_0 c) && startv data_0.l data_0.m data_0.g data_0.budget 11 1 0 h ph (wiresFor data_0 c)))) = true) :
    component q_0 0 11 1 h ph n i = false :=
  (part_0 1 h ph n i).trans (byParts _ _ _ _ _ _ _ _ cover_0_1 hr)
def ks_0_2 : List Nat := [1532, 1530, 1526, 1518, 1502, 1534]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cover_0_2 : omitted data_0 11 2 ks_0_2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma useBand_0_2 {h ph : Nat}
    (hr : ks_0_2.all (fun c => !(canonW data_0.kind (wiresFor data_0 c) && startv data_0.l data_0.m data_0.g data_0.budget 11 2 0 h ph (wiresFor data_0 c))) = true) :
    chk [] q_0 0 11 2 h ph = false :=
  (fast_0 2 h ph).trans (bySupports _ _ _ _ _ _ cover_0_2 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma usePart_0_2 {h ph n i : Nat}
    (hr : ks_0_2.all (fun c => !(Nat.beq (sector (wiresFor data_0 c) n) i &&
        (canonW data_0.kind (wiresFor data_0 c) && startv data_0.l data_0.m data_0.g data_0.budget 11 2 0 h ph (wiresFor data_0 c)))) = true) :
    component q_0 0 11 2 h ph n i = false :=
  (part_0 2 h ph n i).trans (byParts _ _ _ _ _ _ _ _ cover_0_2 hr)
def ks_0_3 : List Nat := [1532, 1530, 1526, 1518, 1502, 1534]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cover_0_3 : omitted data_0 11 3 ks_0_3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma useBand_0_3 {h ph : Nat}
    (hr : ks_0_3.all (fun c => !(canonW data_0.kind (wiresFor data_0 c) && startv data_0.l data_0.m data_0.g data_0.budget 11 3 0 h ph (wiresFor data_0 c))) = true) :
    chk [] q_0 0 11 3 h ph = false :=
  (fast_0 3 h ph).trans (bySupports _ _ _ _ _ _ cover_0_3 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma usePart_0_3 {h ph n i : Nat}
    (hr : ks_0_3.all (fun c => !(Nat.beq (sector (wiresFor data_0 c) n) i &&
        (canonW data_0.kind (wiresFor data_0 c) && startv data_0.l data_0.m data_0.g data_0.budget 11 3 0 h ph (wiresFor data_0 c)))) = true) :
    component q_0 0 11 3 h ph n i = false :=
  (part_0 3 h ph n i).trans (byParts _ _ _ _ _ _ _ _ cover_0_3 hr)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_0_0 : chk [] q_0 0 11 0 bandMask0 1 = false := (fast_0 0 bandMask0 1).trans (by decide +kernel)
def m_0_0 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 0 p.1 p.2 = false := by
  refine ⟨m_0_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_0_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_0 : component q_0 0 11 1 bandMask23 0 11 0 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_1 : component q_0 0 11 1 bandMask23 0 11 1 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_2 : component q_0 0 11 1 bandMask23 0 11 2 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_3 : component q_0 0 11 1 bandMask23 0 11 3 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_4 : component q_0 0 11 1 bandMask23 0 11 4 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_5 : component q_0 0 11 1 bandMask23 0 11 5 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_6 : component q_0 0 11 1 bandMask23 0 11 6 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_7 : component q_0 0 11 1 bandMask23 0 11 7 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_8 : component q_0 0 11 1 bandMask23 0 11 8 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_9 : component q_0 0 11 1 bandMask23 0 11 9 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_10 : component q_0 0 11 1 bandMask23 0 11 10 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0 : chk [] q_0 0 11 1 bandMask23 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_0_0
  · exact chk_0_1_0_1
  · exact chk_0_1_0_2
  · exact chk_0_1_0_3
  · exact chk_0_1_0_4
  · exact chk_0_1_0_5
  · exact chk_0_1_0_6
  · exact chk_0_1_0_7
  · exact chk_0_1_0_8
  · exact chk_0_1_0_9
  · exact chk_0_1_0_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_0 : component q_0 0 11 1 18014398509481984 0 11 0 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_1 : component q_0 0 11 1 18014398509481984 0 11 1 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_2 : component q_0 0 11 1 18014398509481984 0 11 2 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_3 : component q_0 0 11 1 18014398509481984 0 11 3 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_4 : component q_0 0 11 1 18014398509481984 0 11 4 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_5 : component q_0 0 11 1 18014398509481984 0 11 5 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_6 : component q_0 0 11 1 18014398509481984 0 11 6 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_7 : component q_0 0 11 1 18014398509481984 0 11 7 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_8 : component q_0 0 11 1 18014398509481984 0 11 8 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_9 : component q_0 0 11 1 18014398509481984 0 11 9 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_10 : component q_0 0 11 1 18014398509481984 0 11 10 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1 : chk [] q_0 0 11 1 18014398509481984 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_1_0
  · exact chk_0_1_1_1
  · exact chk_0_1_1_2
  · exact chk_0_1_1_3
  · exact chk_0_1_1_4
  · exact chk_0_1_1_5
  · exact chk_0_1_1_6
  · exact chk_0_1_1_7
  · exact chk_0_1_1_8
  · exact chk_0_1_1_9
  · exact chk_0_1_1_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_0 : component q_0 0 11 1 bandMask24 0 11 0 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_1 : component q_0 0 11 1 bandMask24 0 11 1 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_2 : component q_0 0 11 1 bandMask24 0 11 2 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_3 : component q_0 0 11 1 bandMask24 0 11 3 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_4 : component q_0 0 11 1 bandMask24 0 11 4 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_5 : component q_0 0 11 1 bandMask24 0 11 5 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_6 : component q_0 0 11 1 bandMask24 0 11 6 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_7 : component q_0 0 11 1 bandMask24 0 11 7 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_8 : component q_0 0 11 1 bandMask24 0 11 8 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_9 : component q_0 0 11 1 bandMask24 0 11 9 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_10 : component q_0 0 11 1 bandMask24 0 11 10 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2 : chk [] q_0 0 11 1 bandMask24 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_2_0
  · exact chk_0_1_2_1
  · exact chk_0_1_2_2
  · exact chk_0_1_2_3
  · exact chk_0_1_2_4
  · exact chk_0_1_2_5
  · exact chk_0_1_2_6
  · exact chk_0_1_2_7
  · exact chk_0_1_2_8
  · exact chk_0_1_2_9
  · exact chk_0_1_2_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_0 : component q_0 0 11 1 16384 0 11 0 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_1 : component q_0 0 11 1 16384 0 11 1 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_2 : component q_0 0 11 1 16384 0 11 2 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_3 : component q_0 0 11 1 16384 0 11 3 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_4 : component q_0 0 11 1 16384 0 11 4 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_5 : component q_0 0 11 1 16384 0 11 5 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_6 : component q_0 0 11 1 16384 0 11 6 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_7 : component q_0 0 11 1 16384 0 11 7 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_8 : component q_0 0 11 1 16384 0 11 8 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_9 : component q_0 0 11 1 16384 0 11 9 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_10 : component q_0 0 11 1 16384 0 11 10 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3 : chk [] q_0 0 11 1 16384 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_3_0
  · exact chk_0_1_3_1
  · exact chk_0_1_3_2
  · exact chk_0_1_3_3
  · exact chk_0_1_3_4
  · exact chk_0_1_3_5
  · exact chk_0_1_3_6
  · exact chk_0_1_3_7
  · exact chk_0_1_3_8
  · exact chk_0_1_3_9
  · exact chk_0_1_3_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_0 : component q_0 0 11 1 bandMask2 0 11 0 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_1 : component q_0 0 11 1 bandMask2 0 11 1 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_2 : component q_0 0 11 1 bandMask2 0 11 2 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_3 : component q_0 0 11 1 bandMask2 0 11 3 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_4 : component q_0 0 11 1 bandMask2 0 11 4 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_5 : component q_0 0 11 1 bandMask2 0 11 5 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_6 : component q_0 0 11 1 bandMask2 0 11 6 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_7 : component q_0 0 11 1 bandMask2 0 11 7 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_8 : component q_0 0 11 1 bandMask2 0 11 8 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_9 : component q_0 0 11 1 bandMask2 0 11 9 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_10 : component q_0 0 11 1 bandMask2 0 11 10 = false := usePart_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4 : chk [] q_0 0 11 1 bandMask2 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_4_0
  · exact chk_0_1_4_1
  · exact chk_0_1_4_2
  · exact chk_0_1_4_3
  · exact chk_0_1_4_4
  · exact chk_0_1_4_5
  · exact chk_0_1_4_6
  · exact chk_0_1_4_7
  · exact chk_0_1_4_8
  · exact chk_0_1_4_9
  · exact chk_0_1_4_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5 : chk [] q_0 0 11 1 6427752177035961102167848369364650410088811975131171341205504 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6 : chk [] q_0 0 11 1 4194304 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_7 : chk [] q_0 0 11 1 332306998946228968225951765070086144 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_8 : chk [] q_0 0 11 1 4951760157141521099596496896 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_9 : chk [] q_0 0 11 1 309485009821345068724781056 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_10 : chk [] q_0 0 11 1 18889465931478580854784 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_11 : chk [] q_0 0 11 1 20769187434139310514121985316880384 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_12 : chk [] q_0 0 11 1 5070602400912917605986812821504 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_13 : chk [] q_0 0 11 1 bandMask3 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_14 : chk [] q_0 0 11 1 4503599627370496 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_15 : chk [] q_0 0 11 1 bandMask9 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_16 : chk [] q_0 0 11 1 356811923176489970264571492362373784095686656 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_17 : chk [] q_0 0 11 1 16 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_18 : chk [] q_0 0 11 1 bandMask7 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_19 : chk [] q_0 0 11 1 11783356950980404778017208963775031846250834034688 1 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_20 : chk [] q_0 0 11 1 45671948284944566054865280873323182335698403328 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_21 : chk [] q_0 0 11 1 766996264794925601131516672602685077016685627345733632 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_22 : chk [] q_0 0 11 1 51422017416382686423774740162471180287341472581421093609275392 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_23 : chk [] q_0 0 11 1 13164036460102143878105653377994725034619575521815685873480499201 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_24 : chk [] q_0 0 11 1 11972621413058312859275693815304908721029753407012872 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_25 : chk [] q_0 0 11 1 25108454832763148233781960608896032979521016059080214577664 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_26 : chk [] q_0 0 11 1 401734511064747568885511790733223209898424853433538339405824 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_27 : chk [] q_0 0 11 1 25711119071768029580440954408928933694772605832497252171513856 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_28 : chk [] q_0 0 11 1 2788954279324637124815046606992154000621696 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_29 : chk [] q_0 0 11 1 24519928655281469426439595980422190783603724309272461312 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_30 : chk [] q_0 0 11 1 6277206495824044642956967571551894954803099647811029827584 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_31 : chk [] q_0 0 11 1 51786090813517792928489856174333375169145909103933997973504 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_32 : chk [] q_0 0 11 1 218543574019222677473883791472273751680577804006812287412216064 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_33 : chk [] q_0 0 11 1 822752278852164963864126660161734056883371302873784280258969600 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_34 : chk [] q_0 0 11 1 213421459003147145970416840389070561667794368159473924603906 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_35 : chk [] q_0 0 11 1 49696765356919810512531500376777477237611627020288 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_36 : chk [] q_0 0 11 1 49039857310652228945959241143170828210554425190134054912 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_37 : chk [] q_0 0 11 1 784637716924093320864075927015255650375171710171813511168 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_38 : chk [] q_0 0 11 1 6582021373965674025423814762163775216761496255648762162313166848 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_39 : chk [] q_0 0 11 1 196159429230833773869871015623746254309583313546965549056 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_40 : chk [] q_0 0 11 1 3291812583664728651657287701734401662927738368701862730960732164 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_41 : chk [] q_0 0 11 1 1606938044258990275542047162933209749788125897599774754340864 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_42 : chk [] q_0 0 11 1 414590018483833956847801231652343781154786563340440013463879680 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_43 : chk [] q_0 0 11 1 102944468460341564538057321798327032364678252679892609762590784 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_44 : chk [] q_0 0 11 1 1645504557321206053578525910504662209234407550797720636973191200 0 = false := useBand_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_45 : chk [] q_0 0 11 1 10799977466410248228941523939441509376 0 = false := useBand_0_1 (by decide +kernel)
def m_0_1 : List (ℕ × ℕ) := [(bandMask23, 0), (18014398509481984, 0), (bandMask24, 0), (16384, 0), (bandMask2, 0), (6427752177035961102167848369364650410088811975131171341205504, 0), (4194304, 0), (332306998946228968225951765070086144, 0), (4951760157141521099596496896, 0), (309485009821345068724781056, 0), (18889465931478580854784, 0), (20769187434139310514121985316880384, 0), (5070602400912917605986812821504, 0), (bandMask3, 0), (4503599627370496, 0), (bandMask9, 0), (356811923176489970264571492362373784095686656, 0), (16, 0), (bandMask7, 0), (11783356950980404778017208963775031846250834034688, 1), (45671948284944566054865280873323182335698403328, 0), (766996264794925601131516672602685077016685627345733632, 0), (51422017416382686423774740162471180287341472581421093609275392, 0), (13164036460102143878105653377994725034619575521815685873480499201, 0), (11972621413058312859275693815304908721029753407012872, 0), (25108454832763148233781960608896032979521016059080214577664, 0), (401734511064747568885511790733223209898424853433538339405824, 0), (25711119071768029580440954408928933694772605832497252171513856, 0), (2788954279324637124815046606992154000621696, 0), (24519928655281469426439595980422190783603724309272461312, 0), (6277206495824044642956967571551894954803099647811029827584, 0), (51786090813517792928489856174333375169145909103933997973504, 0), (218543574019222677473883791472273751680577804006812287412216064, 0), (822752278852164963864126660161734056883371302873784280258969600, 0), (213421459003147145970416840389070561667794368159473924603906, 0), (49696765356919810512531500376777477237611627020288, 0), (49039857310652228945959241143170828210554425190134054912, 0), (784637716924093320864075927015255650375171710171813511168, 0), (6582021373965674025423814762163775216761496255648762162313166848, 0), (196159429230833773869871015623746254309583313546965549056, 0), (3291812583664728651657287701734401662927738368701862730960732164, 0), (1606938044258990275542047162933209749788125897599774754340864, 0), (414590018483833956847801231652343781154786563340440013463879680, 0), (102944468460341564538057321798327032364678252679892609762590784, 0), (1645504557321206053578525910504662209234407550797720636973191200, 0), (10799977466410248228941523939441509376, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 1 p.1 p.2 = false := by
  refine ⟨m_0_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk_0_1_0
  · exact chk_0_1_1
  · exact chk_0_1_2
  · exact chk_0_1_3
  · exact chk_0_1_4
  · exact chk_0_1_5
  · exact chk_0_1_6
  · exact chk_0_1_7
  · exact chk_0_1_8
  · exact chk_0_1_9
  · exact chk_0_1_10
  · exact chk_0_1_11
  · exact chk_0_1_12
  · exact chk_0_1_13
  · exact chk_0_1_14
  · exact chk_0_1_15
  · exact chk_0_1_16
  · exact chk_0_1_17
  · exact chk_0_1_18
  · exact chk_0_1_19
  · exact chk_0_1_20
  · exact chk_0_1_21
  · exact chk_0_1_22
  · exact chk_0_1_23
  · exact chk_0_1_24
  · exact chk_0_1_25
  · exact chk_0_1_26
  · exact chk_0_1_27
  · exact chk_0_1_28
  · exact chk_0_1_29
  · exact chk_0_1_30
  · exact chk_0_1_31
  · exact chk_0_1_32
  · exact chk_0_1_33
  · exact chk_0_1_34
  · exact chk_0_1_35
  · exact chk_0_1_36
  · exact chk_0_1_37
  · exact chk_0_1_38
  · exact chk_0_1_39
  · exact chk_0_1_40
  · exact chk_0_1_41
  · exact chk_0_1_42
  · exact chk_0_1_43
  · exact chk_0_1_44
  · exact chk_0_1_45
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_0 : component q_0 0 11 2 bandMask23 0 11 0 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_1 : component q_0 0 11 2 bandMask23 0 11 1 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_2 : component q_0 0 11 2 bandMask23 0 11 2 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_3 : component q_0 0 11 2 bandMask23 0 11 3 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_4 : component q_0 0 11 2 bandMask23 0 11 4 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_5 : component q_0 0 11 2 bandMask23 0 11 5 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_6 : component q_0 0 11 2 bandMask23 0 11 6 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_7 : component q_0 0 11 2 bandMask23 0 11 7 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_8 : component q_0 0 11 2 bandMask23 0 11 8 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_9 : component q_0 0 11 2 bandMask23 0 11 9 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_10 : component q_0 0 11 2 bandMask23 0 11 10 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0 : chk [] q_0 0 11 2 bandMask23 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_2_0_0
  · exact chk_0_2_0_1
  · exact chk_0_2_0_2
  · exact chk_0_2_0_3
  · exact chk_0_2_0_4
  · exact chk_0_2_0_5
  · exact chk_0_2_0_6
  · exact chk_0_2_0_7
  · exact chk_0_2_0_8
  · exact chk_0_2_0_9
  · exact chk_0_2_0_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_0 : component q_0 0 11 2 18014398509481984 0 11 0 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_1 : component q_0 0 11 2 18014398509481984 0 11 1 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_2 : component q_0 0 11 2 18014398509481984 0 11 2 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_3 : component q_0 0 11 2 18014398509481984 0 11 3 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_4 : component q_0 0 11 2 18014398509481984 0 11 4 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_5 : component q_0 0 11 2 18014398509481984 0 11 5 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_6 : component q_0 0 11 2 18014398509481984 0 11 6 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_7 : component q_0 0 11 2 18014398509481984 0 11 7 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_8 : component q_0 0 11 2 18014398509481984 0 11 8 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_9 : component q_0 0 11 2 18014398509481984 0 11 9 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_10 : component q_0 0 11 2 18014398509481984 0 11 10 = false := usePart_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1 : chk [] q_0 0 11 2 18014398509481984 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_2_1_0
  · exact chk_0_2_1_1
  · exact chk_0_2_1_2
  · exact chk_0_2_1_3
  · exact chk_0_2_1_4
  · exact chk_0_2_1_5
  · exact chk_0_2_1_6
  · exact chk_0_2_1_7
  · exact chk_0_2_1_8
  · exact chk_0_2_1_9
  · exact chk_0_2_1_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_2 : chk [] q_0 0 11 2 16384 0 = false := useBand_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_3 : chk [] q_0 0 11 2 bandMask24 0 = false := useBand_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_4 : chk [] q_0 0 11 2 20159291989628070349586354932445016700954718589835171282235466787 0 = false := useBand_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_5 : chk [] q_0 0 11 2 4142688746186747426390047096275652025462569898553955257013043216 1 = false := useBand_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_6 : chk [] q_0 0 11 2 803469022503745173256963400476592710855912369765610757820420 0 = false := useBand_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_7 : chk [] q_0 0 11 2 1761719064181432975472497408828438134634422213018508174081788608 0 = false := useBand_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_8 : chk [] q_0 0 11 2 356811923197259157698710802876495769416761344 0 = false := useBand_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_9 : chk [] q_0 0 11 2 263569255418559830616518642444339760995768131163467262015308040 0 = false := useBand_0_2 (by decide +kernel)
def m_0_2 : List (ℕ × ℕ) := [(bandMask23, 0), (18014398509481984, 0), (16384, 0), (bandMask24, 0), (20159291989628070349586354932445016700954718589835171282235466787, 0), (4142688746186747426390047096275652025462569898553955257013043216, 1), (803469022503745173256963400476592710855912369765610757820420, 0), (1761719064181432975472497408828438134634422213018508174081788608, 0), (356811923197259157698710802876495769416761344, 0), (263569255418559830616518642444339760995768131163467262015308040, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 2 p.1 p.2 = false := by
  refine ⟨m_0_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk_0_2_0
  · exact chk_0_2_1
  · exact chk_0_2_2
  · exact chk_0_2_3
  · exact chk_0_2_4
  · exact chk_0_2_5
  · exact chk_0_2_6
  · exact chk_0_2_7
  · exact chk_0_2_8
  · exact chk_0_2_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_0 : chk [] q_0 0 11 3 3311162369899449219618731685667601479588857511190790740241259292 0 = false := useBand_0_3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_1 : chk [] q_0 0 11 3 23016910547239847454860775235250006600134916338946487073336485091 1 = false := useBand_0_3 (by decide +kernel)
def m_0_3 : List (ℕ × ℕ) := [(3311162369899449219618731685667601479588857511190790740241259292, 0), (23016910547239847454860775235250006600134916338946487073336485091, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 3 p.1 p.2 = false := by
  refine ⟨m_0_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_0_3_0
  · exact chk_0_3_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_4_0 : chk [] q_0 0 11 4 bandMask0 1 = false := (fast_0 4 bandMask0 1).trans (by decide +kernel)
def m_0_4 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 4 p.1 p.2 = false := by
  refine ⟨m_0_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_0_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_5_0 : chk [] q_0 0 11 5 bandMask0 1 = false := (fast_0 5 bandMask0 1).trans (by decide +kernel)
def m_0_5 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 5 p.1 p.2 = false := by
  refine ⟨m_0_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_0_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_6_0 : chk [] q_0 0 11 6 bandMask0 1 = false := (fast_0 6 bandMask0 1).trans (by decide +kernel)
def m_0_6 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 6 p.1 p.2 = false := by
  refine ⟨m_0_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_0_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_7_0 : chk [] q_0 0 11 7 bandMask0 1 = false := (fast_0 7 bandMask0 1).trans (by decide +kernel)
def m_0_7 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 7 p.1 p.2 = false := by
  refine ⟨m_0_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_0_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_8_0 : chk [] q_0 0 11 8 bandMask0 1 = false := (fast_0 8 bandMask0 1).trans (by decide +kernel)
def m_0_8 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 8 p.1 p.2 = false := by
  refine ⟨m_0_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_0_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_9_0 : chk [] q_0 0 11 9 bandMask0 1 = false := (fast_0 9 bandMask0 1).trans (by decide +kernel)
def m_0_9 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_9 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 9 p.1 p.2 = false := by
  refine ⟨m_0_9, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_0_9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_10_0 : chk [] q_0 0 11 10 bandMask0 1 = false := (fast_0 10 bandMask0 1).trans (by decide +kernel)
def m_0_10 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_10 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 10 p.1 p.2 = false := by
  refine ⟨m_0_10, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_0_10_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_11_0 : chk [] q_0 0 11 11 bandMask0 1 = false := (fast_0 11 bandMask0 1).trans (by decide +kernel)
def m_0_11 : List (ℕ × ℕ) := [(bandMask0, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_11 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 11 p.1 p.2 = false := by
  refine ⟨m_0_11, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_0_11_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_0 : Imp [] 0 12 := by
  apply imp_of (Q := q_0) (Or.inl rfl) (by decide +kernel) (by decide) (by exact extendCuts rect_256 (extendCuts rect_1 (extendCuts rect_2 (extendCuts rect_4 (extendCuts rect_8 (extendCuts rect_16 (extendCuts rect_64 (extendCuts rect_128 (extendCuts rect_48 (extendCuts rect_68 (extendCuts rect_72 (extendCuts rect_257 (extendCuts rect_258 (extendCuts rect_260 (extendCuts rect_264 (extendCuts rect_272 (extendCuts rect_6 (extendCuts rect_9 (extendCuts rect_20 (extendCuts rect_33 (extendCuts rect_36 (extendCuts rect_80 (extendCuts rect_96 (extendCuts rect_129 (extendCuts rect_132 (extendCuts rect_144 (extendCuts rect_384 (extendCuts rect_516 (extendCuts rect_768 (extendCuts rect_304 (extendCuts rect_130 (extendCuts rect_320 (extendCuts rect_37 (extendCuts rect_38 (extendCuts rect_52 (extendCuts rect_69 (extendCuts rect_70 (extendCuts rect_73 (extendCuts rect_74 (extendCuts rect_76 (extendCuts rect_84 (extendCuts rect_88 (extendCuts rect_100 (extendCuts rect_104 (extendCuts rect_112 (extendCuts rect_145 (extendCuts rect_164 (extendCuts rect_176 (extendCuts rect_196 (extendCuts rect_200 (extendCuts rect_259 (extendCuts rect_262 (extendCuts rect_265 (extendCuts rect_266 (extendCuts rect_268 (extendCuts rect_273 (extendCuts rect_274 (extendCuts rect_276 (extendCuts rect_280 (extendCuts rect_289 (extendCuts rect_290 (extendCuts rect_292 (extendCuts rect_296 (extendCuts rect_385 (extendCuts rect_388 (extendCuts rect_392 (extendCuts rect_518 (extendCuts rect_769 (extendCuts rect_770 (extendCuts rect_772 (extendCuts rect_134 (extendCuts rect_148 (extendCuts rect_336 (extendCuts rect_352 (extendCuts rect_386 (extendCuts rect_580 (extendCuts rect_584 (extendCuts rect_776 (extendCuts rect_101 (extendCuts rect_105 (extendCuts rect_116 (extendCuts rect_120 (extendCuts rect_165 (extendCuts rect_177 (extendCuts rect_197 (extendCuts rect_201 (extendCuts rect_204 (extendCuts rect_293 (extendCuts rect_294 (extendCuts rect_297 (extendCuts rect_305 (extendCuts rect_306 (extendCuts rect_308 (extendCuts rect_312 (extendCuts rect_325 (extendCuts rect_326 (extendCuts rect_329 (extendCuts rect_330 (extendCuts rect_393 (extendCuts rect_396 (extendCuts rect_771 (extendCuts rect_774 (extendCuts rect_131 (extendCuts rect_146 (extendCuts rect_400 (extendCuts rect_532 (extendCuts rect_644 (extendCuts rect_784 (extendCuts rect_45 (extendCuts rect_53 (extendCuts rect_77 (extendCuts rect_85 (extendCuts rect_89 (extendCuts rect_102 (extendCuts rect_106 (extendCuts rect_153 (extendCuts rect_180 (extendCuts rect_198 (extendCuts rect_202 (extendCuts rect_209 (emptyCuts)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  right
  intro t ht
  interval_cases t
  · exact grade_0_0
  · exact grade_0_1
  · exact grade_0_2
  · exact grade_0_3
  · exact grade_0_4
  · exact grade_0_5
  · exact grade_0_6
  · exact grade_0_7
  · exact grade_0_8
  · exact grade_0_9
  · exact grade_0_10
  · exact grade_0_11

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.or, [0, 18]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [16, 20]⟩], 21⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612005 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma lower (D : PEqualNP.CircuitLowerBounds.Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo D) (right : PEqualNP.Represents.Represents answer D) : 12 ≤ D.size := by
  by_contra! h
  exact rect_0 D.size h (onRows D fan right)
end PEqualNP.Outside.V_meta_123930__k12_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.V_meta_123930__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612005 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612005 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_123930__k12_aux.upper, fun C hF _ h => PEqualNP.Outside.V_meta_123930__k12_aux.lower C hF h⟩
