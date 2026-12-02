import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123999__k12_aux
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
def NN : Nat := 334
def AA : Nat := 0x1ffdffdffdffdffdffdffdffdffdffdffdffdffdffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffe
def HX : Nat := 0x200040008001000200040008001000200040008000
def HY : Nat := 0x200200200200200200200200200200200200200200000000000000000000000000000000000000000000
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
def segsX : List (ℕ × ℕ) := [(0, 15), (15, 30), (30, 45), (45, 60), (60, 75), (75, 90), (90, 105), (105, 120), (120, 135), (135, 150), (150, 165)]
def segsY : List (ℕ × ℕ) := [(165, 177), (177, 189), (189, 201), (201, 213), (213, 225), (225, 237), (237, 249), (249, 261), (261, 273), (273, 285), (285, 297), (297, 309), (309, 321), (321, 333)]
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
  have : Std.Symm (fun a c : V_meta_123999__k12_aux.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
    {go : (V_meta_123999__k12_aux.X → V_meta_123999__k12_aux.X → Bool) → List V_meta_123999__k12_aux.X → Bool}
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
    {go : (V_meta_123999__k12_aux.X → V_meta_123999__k12_aux.X → Bool) → List V_meta_123999__k12_aux.X → Bool}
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
        have : a.s = c.s := congrArg V_meta_123999__k12_aux.X.s e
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
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (V_meta_123999__k12_aux.X → V_meta_123999__k12_aux.X → Bool) → List V_meta_123999__k12_aux.X → Bool,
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
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg V_meta_123999__k12_aux.X.s e))
end sound
def rawP : List ℕ := [0x7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff0007ffcfff9fff3ffe7ffcfff9fff3ffe7ffcfff9fff1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fffbfff7ffefffdfffbfff7ffe000000000000000, 0x7ff7ff7ff7ff7ff7ff7ff7ff7ff0000000000007ff7fc2ff85ff0bfe17fc2ff85ff0bfe17fc2ff85ff09fbdfbdfbdfbdfbdfbdfbdfbdfbdfbdfbdfbdfbdfbdfffbfff7ffefffdfffbfff0000fffdfffbfff7ffe, 0x7ff7ff7ff7ff7ff7ff0000000007ff7ff7ff7ff7ff7e3efc7df8fbf1f7e3efc7df8fbf1f7e3efc7df8f9e7de7de7de7de7de7de7de7de7de7de7de7de7de7dfffbfff7ffefffc00000007ffefffdfffbfff7ffe, 0x7ff7ff7ff0000000007ff7ff7ff7ff7ff7ff7ff7ff71fee3fdc7fb8ff71fee3fdc7fb8ff71fee3fdc7f99fd9fd9fd9fd9fd9fd9fd9fd9fd9fd9fd9fd9fd9fdfffbfff00000001fffbfff7ffefffdfffbfff7ffe, 0x7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff0ffe1ffc3ff87ff0ffe1ffc3ff87ff0ffe1ffc3ff87fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc00000007ffefffdfffbfff7ffefffdfffbfff7ffe, 0x7ff7ff7ff7ff7ff0007ff7ff0007ff7ff7ff0000007db8fb71f6e3edc7db8fb71f6e3edc7db8fb71f6e17fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fdfff80007ffefffdfffbfff7ffefffdfffbfff7ffe, 0x7ff7ff0007ff7ff7ff7ff0007ff7ff7ff0007ff7ff6f76deedbddb7bb6f76deedbddb7bb6f76deedbdd9df9df9df9df9df9df9df9df9df9df9df9df9df9df9fffbfff7ffe0001fffbfff7ffefffdfffbfff0000, 0x7ff0007ff7ff0007ff7ff7ff7ff7ff0007ff7ff7ff5beeb7dd6fbadf75beeb7dd6fbadf75beeb7dd6fb9f75f75f75f75f75f75f75f75f75f75f75f75f75f75fffbfff7ffefffdfff80007ffefffdfff80007ffe, 0x7ff7ff7ff7ff7ff7ff7ff7ff7ff0007ff7ff7ff7ff7fdeffbdff7bfef7fdeffbdff7bfef7fdeffbdff78aecaecaecaecaecaecaecaecaecaecaecaecaecaec0003fff0000fffc0003fff7ffefffc0003fff7ffe, 0x7ff7ff0007ff7ff0007ff7ff7ff7ff7ff7ff7ff36fe6dfcdbf9b7f36fe6dfcdbf9b7f36fe6dfcdbf9f9df9df9df9df9df9df9df9df9df9df9df9df9df9dfffbfff7ffefffdfffbfff00000001fffbfff7ffe]
def origP : List ℕ := [0x7ff00020004000800100020004000800100020004000803c03c03c03c03c03c03c03c03c03c03c03c03c03c00000000000000000000000000fffdfffbfff7ffe, 0x7ff7ff7ff7ff000003c007800f001e003c007800f001e003c007800f004004004004004004004004004004004004004004000000000000000000000007ffe000000000000000, 0x7ff7ff7ff00000000000000001c0038007000e001c0038007000e001c003800700180180180180180180180180180180180180180180000000000000001fffbfff0000000000000000000, 0x7ff7ff7ff0000000000000000000000000e001c0038007000e001c0038007000e001c00380060060060060060060060060060060060060060060000000007ffefffc00000000000000000000000000, 0x7ff7ff7ff0000000000000000000000000000000007000e001c0038007000e001c0038007000e001c001801801801801801801801801801801801801801801fffbfff0000000000000000000000000000000000, 0x7ff0000007ff0000000007ff7ff0246048c09181230246048c09181230246048c09188008008008008008008008008008008008008008000003fff0000000000000000000000000000000000, 0x7ff0000000000007ff0000000007ff00000010882110422084410882110422084410882110422020420420420420420420420420420420420420420400000000000fffc00000000000000000000007ffe, 0x7ff0000007ff0000000000000007ff0000000002410482090412082410482090412082410482090400880880880880880880880880880880880880880880000000000000000003fff000000000003fff0000, 0x7ff000000000000002000400080010002000400080010002000400081511511511511511511511511511511511511511511fff80007ffe0001fff800000000001fff80000000, 0x7ff0000007ff0000007ff00000000000000000000049009201240248049009201240248049009201240006006006006006006006006006006006006006006000000000000000000000007ffefffc00000000000]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 0
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := AA
def kz (Z : ℕ) : ℕ := (List.range 10).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (origP.getD i 0) (Nat.shiftRight (origP.getD i 0) NN)) FULL) else x) 0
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
    have : Std.Symm (fun a b : V_meta_123999__k12_aux.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg V_meta_123999__k12_aux.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
def supportSignal (i : ℕ) : ℕ := ([0x7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff0007ffcfff9fff3ffe7ffcfff9fff3ffe7ffcfff9fff1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fc1fffbfff7ffefffdfffbfff7ffe000000000000000, 0x7ff7ff7ff7ff7ff7ff7ff7ff7ff0000000000007ff7fc2ff85ff0bfe17fc2ff85ff0bfe17fc2ff85ff09fbdfbdfbdfbdfbdfbdfbdfbdfbdfbdfbdfbdfbdfbdfffbfff7ffefffdfffbfff0000fffdfffbfff7ffe, 0x7ff7ff7ff7ff7ff7ff0000000007ff7ff7ff7ff7ff7e3efc7df8fbf1f7e3efc7df8fbf1f7e3efc7df8f9e7de7de7de7de7de7de7de7de7de7de7de7de7de7dfffbfff7ffefffc00000007ffefffdfffbfff7ffe, 0x7ff7ff7ff0000000007ff7ff7ff7ff7ff7ff7ff7ff71fee3fdc7fb8ff71fee3fdc7fb8ff71fee3fdc7f99fd9fd9fd9fd9fd9fd9fd9fd9fd9fd9fd9fd9fd9fdfffbfff00000001fffbfff7ffefffdfffbfff7ffe, 0x7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff0ffe1ffc3ff87ff0ffe1ffc3ff87ff0ffe1ffc3ff87fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc00000007ffefffdfffbfff7ffefffdfffbfff7ffe, 0x7ff7ff7ff7ff7ff0007ff7ff0007ff7ff7ff0000007db8fb71f6e3edc7db8fb71f6e3edc7db8fb71f6e17fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fdfff80007ffefffdfffbfff7ffefffdfffbfff7ffe, 0x7ff7ff0007ff7ff7ff7ff0007ff7ff7ff0007ff7ff6f76deedbddb7bb6f76deedbddb7bb6f76deedbdd9df9df9df9df9df9df9df9df9df9df9df9df9df9df9fffbfff7ffe0001fffbfff7ffefffdfffbfff0000, 0x7ff0007ff7ff0007ff7ff7ff7ff7ff0007ff7ff7ff5beeb7dd6fbadf75beeb7dd6fbadf75beeb7dd6fb9f75f75f75f75f75f75f75f75f75f75f75f75f75f75fffbfff7ffefffdfff80007ffefffdfff80007ffe, 0x7ff7ff7ff7ff7ff7ff7ff7ff7ff0007ff7ff7ff7ff7fdeffbdff7bfef7fdeffbdff7bfef7fdeffbdff78aecaecaecaecaecaecaecaecaecaecaecaecaecaec0003fff0000fffc0003fff7ffefffc0003fff7ffe, 0x7ff7ff0007ff7ff0007ff7ff7ff7ff7ff7ff7ff36fe6dfcdbf9b7f36fe6dfcdbf9b7f36fe6dfcdbf9f9df9df9df9df9df9df9df9df9df9df9df9df9df9dfffbfff7ffefffdfffbfff00000001fffbfff7ffe] : List ℕ).getD i 0
def supportWeights : List (ℕ × ℕ) := [(0, 1), (1, 512), (2, 256), (3, 2), (4, 4), (5, 8), (6, 128), (7, 64), (8, 32), (9, 16)]
def perm_1 : List ℕ := [0, 1, 3, 2, 4, 5, 7, 6, 8, 9]
def perm_2 : List ℕ := [8, 5, 6, 7, 9, 1, 2, 3, 0, 4]
def perm_3 : List ℕ := [8, 5, 7, 6, 9, 1, 3, 2, 0, 4]
def supportPerms : List (List ℕ) := [perm_1, perm_2, perm_3]
def partScore (v : ℕ → Bool) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (j,w) :: xs => (if v j then w else 0) + partScore v xs

lemma partScore_le {f g : ℕ → Bool} (xs : List (ℕ × ℕ))
    (h : ∀ a ∈ xs, f a.1 = true → g a.1 = true) : partScore f xs ≤ partScore g xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    obtain ⟨j,w⟩ := a
    have h1 := h (j,w) List.mem_cons_self
    have h2 := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [partScore]
    apply Nat.add_le_add _ h2
    cases hf : f j <;> cases hg : g j <;> simp_all

def rawScore (p : List ℕ) (S : Finset ℕ) : ℕ :=
  partScore (fun i => decide (supportSignal (p.getD i i) ∈ S)) supportWeights

def wireScore (p : List ℕ) (v : List W) : ℕ :=
  partScore (fun i => v.any (fun w => w.s == supportSignal (p.getD i i))) supportWeights

def canonW (Z t : ℕ) (v : List W) : Bool :=
  (Z != 0 || (t != 1 && t != 2) || v.length < 8) || supportPerms.all (fun p => decide (wireScore [] v ≤ wireScore p v))

def canonS (Z : ℕ) (S : Finset ℕ) : Prop :=
  Z ≠ 0 ∨ ∀ p ∈ supportPerms, rawScore [] S ≤ rawScore p S

lemma wireScore_eq {v : List W} {S : Finset ℕ} (rep : Rep v S) (p : List ℕ) :
    wireScore p v = rawScore p S := by
  unfold wireScore rawScore
  congr 1
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq, rep.mem]

lemma canonW_ok {v : List W} {S : Finset ℕ} {Z t : ℕ} (rep : Rep v S) (h : canonS Z S) : canonW Z t v = true := by
  rcases h with hn | hp
  · simp [canonW,hn]
  · simp only [canonW, Bool.or_eq_true]
    right
    apply List.all_eq_true.2
    intro p h
    simpa only [wireScore_eq rep, decide_eq_true_eq] using hp p h

def canonicalTable : ℕ := 0xbf0f3f0f230303033b033303020000000b000300020000003f0b3f0303020300ff0fbf0f330323033f033b03030002000f000b00030002003f0f3f0b03030302bf0fbf0f230323033b033b03020002000b000b00020002003f0b3f0b03020302ff0fff0f330333033f033f03030003000f000f00030003003f0f3f0f03030303
def packFlags : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (packFlags n (fun j => f (j+1)))

lemma packFlags_bit (n : ℕ) (f : ℕ → Bool) (i : ℕ) (hi : i < n) :
    (packFlags n f).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [packFlags, Nat.testBit_bit_zero]
    | succ i =>
      rw [packFlags, Nat.testBit_bit_succ]
      exact ih _ i (by omega)

lemma packFlags_lt (n : ℕ) (f : ℕ → Bool) : packFlags n f < 2 ^ n := by
  induction n generalizing f with
  | zero => simp [packFlags]
  | succ n ih =>
    have h := ih (fun i => f (i+1))
    rw [packFlags, pow_succ]
    cases e : f 0 <;> simp [Nat.bit] <;> omega

def hasSignal (v : List W) (i : ℕ) : Bool := v.any (fun w => w.s == supportSignal i)
def bitsScore (p : List ℕ) (m : ℕ) : ℕ :=
  partScore (fun i => m.testBit (p.getD i i)) supportWeights

lemma partScore_ext {f g : ℕ → Bool} (xs : List (ℕ × ℕ))
    (h : ∀ a ∈ xs, f a.1 = g a.1) : partScore f xs = partScore g xs :=
  le_antisymm (partScore_le xs (fun a ha => (h a ha).symm ▸ id))
    (partScore_le xs (fun a ha => (h a ha) ▸ id))

lemma bitsScore_eq {p : List ℕ} (h : p ∈ [] :: supportPerms) (v : List W) :
    bitsScore p (packFlags 10 (hasSignal v)) = wireScore p v := by
  have ha : ([] :: supportPerms).all (fun r => supportWeights.all (fun e => decide (r.getD e.1 e.1 < 10))) = true := by decide +kernel
  apply partScore_ext
  intro a hw
  exact packFlags_bit 10 _ _ (of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 ha p h) a hw))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma canonicalTable_ok : (List.range 1024).all (fun m => decide (
    canonicalTable.testBit m = supportPerms.all (fun p => decide (bitsScore [] m ≤ bitsScore p m)))) = true := by decide +kernel

def canonFast (Z t : ℕ) (v : List W) : Bool :=
  (Z != 0 || (t != 1 && t != 2) || v.length < 8) || canonicalTable.testBit (packFlags 10 (hasSignal v))

lemma canonFast_ok {v : List W} {S : Finset ℕ} {Z t : ℕ} (rep : Rep v S) (h : canonS Z S) : canonFast Z t v = true := by
  rcases h with hn | hp
  · simp [canonFast,hn]
  · simp only [canonFast, Bool.or_eq_true]
    right
    have hl := packFlags_lt 10 (hasSignal v)
    rw [of_decide_eq_true (List.all_eq_true.1 canonicalTable_ok _ (List.mem_range.mpr hl))]
    apply List.all_eq_true.2
    intro p h
    simpa only [bitsScore_eq List.mem_cons_self, bitsScore_eq (List.mem_cons_of_mem _ h), wireScore_eq rep, decide_eq_true_eq] using hp p h

noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => canonFast Z t r && startv l m g B K t p H ph r)))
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
def pullBits : List ℕ → ℕ → ℕ
  | [], _ => 0
  | j :: js, n => Nat.bit (n.testBit j) (pullBits js n)

lemma pullZero (p : List ℕ) : pullBits p 0 = 0 := by
  induction p with
  | nil => rfl
  | cons i p ih => simp [pullBits, ih, Nat.bit]

lemma pullAnd (p : List ℕ) (a b : ℕ) :
    pullBits p (a &&& b) = pullBits p a &&& pullBits p b := by
  induction p with
  | nil => simp [pullBits]
  | cons i p ih =>
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero => simp only [pullBits, Nat.testBit_bit_zero, Nat.testBit_and]
    | succ k => simp only [pullBits, Nat.testBit_bit_succ, Nat.testBit_and, ih]

lemma pullOr (p : List ℕ) (a b : ℕ) :
    pullBits p (a ||| b) = pullBits p a ||| pullBits p b := by
  induction p with
  | nil => simp [pullBits]
  | cons i p ih =>
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero => simp only [pullBits, Nat.testBit_bit_zero, Nat.testBit_or]
    | succ k => simp only [pullBits, Nat.testBit_bit_succ, Nat.testBit_or, ih]

lemma pullXor (p : List ℕ) (a b : ℕ) :
    pullBits p (a ^^^ b) = pullBits p a ^^^ pullBits p b := by
  induction p with
  | nil => simp [pullBits]
  | cons i p ih =>
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero => simp only [pullBits, Nat.testBit_bit_zero, Nat.testBit_xor]
    | succ k => simp only [pullBits, Nat.testBit_bit_succ, Nat.testBit_xor, ih]

lemma pullOp (p : List ℕ) (d : Bool) (a b : ℕ) :
    pullBits p (op d a b) = op d (pullBits p a) (pullBits p b) := by
  cases d
  · exact pullAnd p a b
  · exact pullOr p a b

lemma transportSolution (p : List ℕ) {m T q : ℕ} {S : Set ℕ} (h : Sol Z0 m T q S) :
    ∀ {V : Set ℕ}, (∀ a ∈ S, pullBits p a ∈ V) → Sol Z0 (pullBits p m) (pullBits p T) q V := by
  induction h with
  | done ht => exact fun hh => .done (hh _ ht)
  | un ha _ ih =>
    intro V hh
    apply Sol.un (hh _ ha)
    apply ih
    intro w hw
    rcases hw with rfl | hw
    · rw [pullXor]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hh _ hw)
  | @bi q S d a b ha hb hd _ ih =>
    intro V hh
    apply Sol.bi (hh _ ha) (hh _ hb) (al0 d _ _)
    apply ih
    intro w hw
    rcases hw with rfl | hw
    · rw [pullOp]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hh _ hw)

lemma transportCut (p : List ℕ) {a b k : ℕ}
    (hr : ∀ w ∈ rawP, pullBits p w ∈ rawP) (hm : pullBits p (mz a) = mz b)
    (ht : pullBits p (tz a) = tz b) (h : Imp [] b k) : Imp [] a k := by
  intro q hq hs
  apply h q hq
  have hh : ∀ v ∈ C (mz a) (WZ [] a), pullBits p v ∈ C (mz b) (WZ [] b) := by
    intro v hv
    rcases hv with ⟨w, hw, rfl⟩ | hw
    · rw [pullAnd, hm]
      exact Or.inl ⟨pullBits p w, by simpa [rawL] using hr w (by simpa [rawL] using hw), rfl⟩
    · rcases hw with h0 | h1
      · rw [h0, pullZero]
        exact Or.inr (Set.mem_insert _ _)
      · have hv : v = mz a := h1
        rw [hv, hm]
        exact Or.inr (Set.mem_insert_of_mem _ rfl)
  simpa only [hm, ht] using transportSolution p hs hh
def allowedW : List ℕ := (rawP.map (fun w => w &&& mz 0)) ++ [0, mz 0]

lemma in_allowed {a : ℕ} : a ∈ allowedW ↔ a ∈ C (mz 0) (WZ [] 0) := by
  simp [allowedW, C, WZ, rawL, eq_comm]
  constructor
  · rintro (hw | h0 | hm)
    · exact Or.inr (Or.inr hw)
    · exact Or.inl h0
    · exact Or.inr (Or.inl hm)
  · rintro (h0 | hm | hw)
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr hm)
    · exact Or.inl hw

def AutoSupport (s p : List ℕ) : Prop := pullBits s (mz 0) = mz 0 ∧ pullBits s (tz 0) = tz 0 ∧
  allowedW.all (fun a => decide (pullBits s a ∈ allowedW) &&
    supportWeights.all (fun e => decide (pullBits s a ≠ supportSignal e.1 ∨ a = supportSignal (p.getD e.1 e.1)))) = true

lemma transportSupport {s p : List ℕ} {q t : ℕ} {S : Finset ℕ} (auto : AutoSupport s p)
    (hw : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0)) (hl : Live Z0 (mz 0) (tz 0) q t S) :
    ∃ k ≤ q, ∃ t', ∃ S' : Finset ℕ, (S' : Set ℕ) ⊆ C (mz 0) (WZ [] 0) ∧
      Live Z0 (mz 0) (tz 0) k t' S' ∧ rawScore [] S' ≤ rawScore p S := by
  obtain ⟨hm,ht,hall⟩ := auto
  let V : Set ℕ := (pullBits s) '' (S : Set ℕ)
  have into : ∀ a ∈ S, pullBits s a ∈ V := fun a ha => ⟨a,ha,rfl⟩
  have sol : Sol Z0 (mz 0) (tz 0) q V := by
    simpa only [hm,ht] using transportSolution s hl.sol into
  obtain ⟨k,hk,t',S',hs',hl'⟩ := sol.live
  refine ⟨k,hk,t',S',?_,hl',?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := hs' ha
    exact in_allowed.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.1 hall x (in_allowed.mpr (hw hx)))).1)
  · apply partScore_le
    intro e he hf
    have hx' : supportSignal e.1 ∈ S' := by simpa using hf
    obtain ⟨x,hx,eq⟩ := hs' hx'
    have h := ((Bool.and_eq_true _ _).mp (List.all_eq_true.1 hall x (in_allowed.mpr (hw hx)))).2
    have hchoice := of_decide_eq_true (List.all_eq_true.1 h e he)
    exact decide_eq_true (hchoice.resolve_left (fun hn => hn eq) ▸ hx)
def sigma_1 : List ℕ := [0, 16, 17, 19, 18, 20, 24, 25, 26, 21, 22, 23, 28, 27, 29, 15, 1, 2, 4, 3, 5, 9, 10, 11, 6, 7, 8, 13, 12, 14, 30, 31, 32, 34, 33, 35, 39, 40, 41, 36, 37, 38, 43, 42, 44, 45, 46, 47, 49, 48, 50, 54, 55, 56, 51, 52, 53, 58, 57, 59, 60, 61, 62, 64, 63, 65, 69, 70, 71, 66, 67, 68, 73, 72, 74, 75, 106, 107, 109, 108, 110, 114, 115, 116, 111, 112, 113, 118, 117, 119, 90, 121, 122, 124, 123, 125, 129, 130, 131, 126, 127, 128, 133, 132, 134, 105, 76, 77, 79, 78, 80, 84, 85, 86, 81, 82, 83, 88, 87, 89, 120, 91, 92, 94, 93, 95, 99, 100, 101, 96, 97, 98, 103, 102, 104, 135, 136, 137, 139, 138, 140, 144, 145, 146, 141, 142, 143, 148, 147, 149, 150, 151, 152, 154, 153, 155, 159, 160, 161, 156, 157, 158, 163, 162, 164, 165, 167, 166, 168, 169, 170, 173, 174, 171, 172, 175, 176, 177, 179, 178, 180, 181, 182, 185, 186, 183, 184, 187, 188, 189, 203, 202, 204, 205, 206, 209, 210, 207, 208, 211, 212, 201, 191, 190, 192, 193, 194, 197, 198, 195, 196, 199, 200, 213, 215, 214, 216, 217, 218, 221, 222, 219, 220, 223, 224, 225, 263, 262, 264, 265, 266, 269, 270, 267, 268, 271, 272, 237, 275, 274, 276, 277, 278, 281, 282, 279, 280, 283, 284, 249, 287, 286, 288, 289, 290, 293, 294, 291, 292, 295, 296, 261, 227, 226, 228, 229, 230, 233, 234, 231, 232, 235, 236, 273, 239, 238, 240, 241, 242, 245, 246, 243, 244, 247, 248, 285, 251, 250, 252, 253, 254, 257, 258, 255, 256, 259, 260, 297, 311, 310, 312, 313, 314, 317, 318, 315, 316, 319, 320, 309, 299, 298, 300, 301, 302, 305, 306, 303, 304, 307, 308, 321, 323, 322, 324, 325, 326, 329, 330, 327, 328, 331, 332, 333, 334, 350, 351, 353, 352, 354, 358, 359, 360, 355, 356, 357, 362, 361, 363, 349, 335, 336, 338, 337, 339, 343, 344, 345, 340, 341, 342, 347, 346, 348, 364, 365, 366, 368, 367, 369, 373, 374, 375, 370, 371, 372, 377, 376, 378, 379, 380, 381, 383, 382, 384, 388, 389, 390, 385, 386, 387, 392, 391, 393, 394, 395, 396, 398, 397, 399, 403, 404, 405, 400, 401, 402, 407, 406, 408, 409, 440, 441, 443, 442, 444, 448, 449, 450, 445, 446, 447, 452, 451, 453, 424, 455, 456, 458, 457, 459, 463, 464, 465, 460, 461, 462, 467, 466, 468, 439, 410, 411, 413, 412, 414, 418, 419, 420, 415, 416, 417, 422, 421, 423, 454, 425, 426, 428, 427, 429, 433, 434, 435, 430, 431, 432, 437, 436, 438, 469, 470, 471, 473, 472, 474, 478, 479, 480, 475, 476, 477, 482, 481, 483, 484, 485, 486, 488, 487, 489, 493, 494, 495, 490, 491, 492, 497, 496, 498, 499, 501, 500, 502, 503, 504, 507, 508, 505, 506, 509, 510, 511, 513, 512, 514, 515, 516, 519, 520, 517, 518, 521, 522, 523, 537, 536, 538, 539, 540, 543, 544, 541, 542, 545, 546, 535, 525, 524, 526, 527, 528, 531, 532, 529, 530, 533, 534, 547, 549, 548, 550, 551, 552, 555, 556, 553, 554, 557, 558, 559, 597, 596, 598, 599, 600, 603, 604, 601, 602, 605, 606, 571, 609, 608, 610, 611, 612, 615, 616, 613, 614, 617, 618, 583, 621, 620, 622, 623, 624, 627, 628, 625, 626, 629, 630, 595, 561, 560, 562, 563, 564, 567, 568, 565, 566, 569, 570, 607, 573, 572, 574, 575, 576, 579, 580, 577, 578, 581, 582, 619, 585, 584, 586, 587, 588, 591, 592, 589, 590, 593, 594, 631, 645, 644, 646, 647, 648, 651, 652, 649, 650, 653, 654, 643, 633, 632, 634, 635, 636, 639, 640, 637, 638, 641, 642, 655, 657, 656, 658, 659, 660, 663, 664, 661, 662, 665, 666, 667]
def sigma_2 : List ℕ := [0, 95, 92, 96, 99, 91, 93, 97, 102, 94, 100, 103, 98, 101, 104, 15, 125, 122, 126, 129, 121, 123, 127, 132, 124, 130, 133, 128, 131, 134, 30, 35, 32, 36, 39, 31, 33, 37, 42, 34, 40, 43, 38, 41, 44, 45, 155, 152, 156, 159, 151, 153, 157, 162, 154, 160, 163, 158, 161, 164, 60, 140, 137, 141, 144, 136, 138, 142, 147, 139, 145, 148, 143, 146, 149, 75, 110, 107, 111, 114, 106, 108, 112, 117, 109, 115, 118, 113, 116, 119, 90, 5, 2, 6, 9, 1, 3, 7, 12, 4, 10, 13, 8, 11, 14, 105, 80, 77, 81, 84, 76, 78, 82, 87, 79, 85, 88, 83, 86, 89, 120, 20, 17, 21, 24, 16, 18, 22, 27, 19, 25, 28, 23, 26, 29, 135, 65, 62, 66, 69, 61, 63, 67, 72, 64, 70, 73, 68, 71, 74, 150, 50, 47, 51, 54, 46, 48, 52, 57, 49, 55, 58, 53, 56, 59, 165, 220, 222, 216, 224, 223, 221, 214, 219, 215, 218, 217, 177, 184, 186, 180, 188, 187, 185, 178, 183, 179, 182, 181, 189, 232, 234, 228, 236, 235, 233, 226, 231, 227, 230, 229, 201, 268, 270, 264, 272, 271, 269, 262, 267, 263, 266, 265, 213, 172, 174, 168, 176, 175, 173, 166, 171, 167, 170, 169, 225, 196, 198, 192, 200, 199, 197, 190, 195, 191, 194, 193, 237, 244, 246, 240, 248, 247, 245, 238, 243, 239, 242, 241, 249, 304, 306, 300, 308, 307, 305, 298, 303, 299, 302, 301, 261, 208, 210, 204, 212, 211, 209, 202, 207, 203, 206, 205, 273, 280, 282, 276, 284, 283, 281, 274, 279, 275, 278, 277, 285, 316, 318, 312, 320, 319, 317, 310, 315, 311, 314, 313, 297, 256, 258, 252, 260, 259, 257, 250, 255, 251, 254, 253, 309, 292, 294, 288, 296, 295, 293, 286, 291, 287, 290, 289, 321, 328, 330, 324, 332, 331, 329, 322, 327, 323, 326, 325, 333, 334, 429, 426, 430, 433, 425, 427, 431, 436, 428, 434, 437, 432, 435, 438, 349, 459, 456, 460, 463, 455, 457, 461, 466, 458, 464, 467, 462, 465, 468, 364, 369, 366, 370, 373, 365, 367, 371, 376, 368, 374, 377, 372, 375, 378, 379, 489, 486, 490, 493, 485, 487, 491, 496, 488, 494, 497, 492, 495, 498, 394, 474, 471, 475, 478, 470, 472, 476, 481, 473, 479, 482, 477, 480, 483, 409, 444, 441, 445, 448, 440, 442, 446, 451, 443, 449, 452, 447, 450, 453, 424, 339, 336, 340, 343, 335, 337, 341, 346, 338, 344, 347, 342, 345, 348, 439, 414, 411, 415, 418, 410, 412, 416, 421, 413, 419, 422, 417, 420, 423, 454, 354, 351, 355, 358, 350, 352, 356, 361, 353, 359, 362, 357, 360, 363, 469, 399, 396, 400, 403, 395, 397, 401, 406, 398, 404, 407, 402, 405, 408, 484, 384, 381, 385, 388, 380, 382, 386, 391, 383, 389, 392, 387, 390, 393, 499, 554, 556, 550, 558, 557, 555, 548, 553, 549, 552, 551, 511, 518, 520, 514, 522, 521, 519, 512, 517, 513, 516, 515, 523, 566, 568, 562, 570, 569, 567, 560, 565, 561, 564, 563, 535, 602, 604, 598, 606, 605, 603, 596, 601, 597, 600, 599, 547, 506, 508, 502, 510, 509, 507, 500, 505, 501, 504, 503, 559, 530, 532, 526, 534, 533, 531, 524, 529, 525, 528, 527, 571, 578, 580, 574, 582, 581, 579, 572, 577, 573, 576, 575, 583, 638, 640, 634, 642, 641, 639, 632, 637, 633, 636, 635, 595, 542, 544, 538, 546, 545, 543, 536, 541, 537, 540, 539, 607, 614, 616, 610, 618, 617, 615, 608, 613, 609, 612, 611, 619, 650, 652, 646, 654, 653, 651, 644, 649, 645, 648, 647, 631, 590, 592, 586, 594, 593, 591, 584, 589, 585, 588, 587, 643, 626, 628, 622, 630, 629, 627, 620, 625, 621, 624, 623, 655, 662, 664, 658, 666, 665, 663, 656, 661, 657, 660, 659, 667]
def sigma_3 : List ℕ := [0, 125, 122, 129, 126, 121, 124, 130, 133, 123, 127, 132, 131, 128, 134, 15, 95, 92, 99, 96, 91, 94, 100, 103, 93, 97, 102, 101, 98, 104, 30, 35, 32, 39, 36, 31, 34, 40, 43, 33, 37, 42, 41, 38, 44, 45, 155, 152, 159, 156, 151, 154, 160, 163, 153, 157, 162, 161, 158, 164, 60, 140, 137, 144, 141, 136, 139, 145, 148, 138, 142, 147, 146, 143, 149, 75, 80, 77, 84, 81, 76, 79, 85, 88, 78, 82, 87, 86, 83, 89, 90, 20, 17, 24, 21, 16, 19, 25, 28, 18, 22, 27, 26, 23, 29, 105, 110, 107, 114, 111, 106, 109, 115, 118, 108, 112, 117, 116, 113, 119, 120, 5, 2, 9, 6, 1, 4, 10, 13, 3, 7, 12, 11, 8, 14, 135, 65, 62, 69, 66, 61, 64, 70, 73, 63, 67, 72, 71, 68, 74, 150, 50, 47, 54, 51, 46, 49, 55, 58, 48, 52, 57, 56, 53, 59, 165, 222, 220, 216, 224, 223, 219, 215, 221, 214, 218, 217, 177, 186, 184, 180, 188, 187, 183, 179, 185, 178, 182, 181, 189, 270, 268, 264, 272, 271, 267, 263, 269, 262, 266, 265, 201, 234, 232, 228, 236, 235, 231, 227, 233, 226, 230, 229, 213, 174, 172, 168, 176, 175, 171, 167, 173, 166, 170, 169, 225, 210, 208, 204, 212, 211, 207, 203, 209, 202, 206, 205, 237, 282, 280, 276, 284, 283, 279, 275, 281, 274, 278, 277, 249, 318, 316, 312, 320, 319, 315, 311, 317, 310, 314, 313, 261, 198, 196, 192, 200, 199, 195, 191, 197, 190, 194, 193, 273, 246, 244, 240, 248, 247, 243, 239, 245, 238, 242, 241, 285, 306, 304, 300, 308, 307, 303, 299, 305, 298, 302, 301, 297, 294, 292, 288, 296, 295, 291, 287, 293, 286, 290, 289, 309, 258, 256, 252, 260, 259, 255, 251, 257, 250, 254, 253, 321, 330, 328, 324, 332, 331, 327, 323, 329, 322, 326, 325, 333, 334, 459, 456, 463, 460, 455, 458, 464, 467, 457, 461, 466, 465, 462, 468, 349, 429, 426, 433, 430, 425, 428, 434, 437, 427, 431, 436, 435, 432, 438, 364, 369, 366, 373, 370, 365, 368, 374, 377, 367, 371, 376, 375, 372, 378, 379, 489, 486, 493, 490, 485, 488, 494, 497, 487, 491, 496, 495, 492, 498, 394, 474, 471, 478, 475, 470, 473, 479, 482, 472, 476, 481, 480, 477, 483, 409, 414, 411, 418, 415, 410, 413, 419, 422, 412, 416, 421, 420, 417, 423, 424, 354, 351, 358, 355, 350, 353, 359, 362, 352, 356, 361, 360, 357, 363, 439, 444, 441, 448, 445, 440, 443, 449, 452, 442, 446, 451, 450, 447, 453, 454, 339, 336, 343, 340, 335, 338, 344, 347, 337, 341, 346, 345, 342, 348, 469, 399, 396, 403, 400, 395, 398, 404, 407, 397, 401, 406, 405, 402, 408, 484, 384, 381, 388, 385, 380, 383, 389, 392, 382, 386, 391, 390, 387, 393, 499, 556, 554, 550, 558, 557, 553, 549, 555, 548, 552, 551, 511, 520, 518, 514, 522, 521, 517, 513, 519, 512, 516, 515, 523, 604, 602, 598, 606, 605, 601, 597, 603, 596, 600, 599, 535, 568, 566, 562, 570, 569, 565, 561, 567, 560, 564, 563, 547, 508, 506, 502, 510, 509, 505, 501, 507, 500, 504, 503, 559, 544, 542, 538, 546, 545, 541, 537, 543, 536, 540, 539, 571, 616, 614, 610, 618, 617, 613, 609, 615, 608, 612, 611, 583, 652, 650, 646, 654, 653, 649, 645, 651, 644, 648, 647, 595, 532, 530, 526, 534, 533, 529, 525, 531, 524, 528, 527, 607, 580, 578, 574, 582, 581, 577, 573, 579, 572, 576, 575, 619, 640, 638, 634, 642, 641, 637, 633, 639, 632, 636, 635, 631, 628, 626, 622, 630, 629, 625, 621, 627, 620, 624, 623, 643, 592, 590, 586, 594, 593, 589, 585, 591, 584, 588, 587, 655, 664, 662, 658, 666, 665, 661, 657, 663, 656, 660, 659, 667]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma supportPerms_sound : ∀ p ∈ supportPerms, ∃ s, AutoSupport s p := by
  intro p h
  simp only [supportPerms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨sigma_1, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨sigma_2, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨sigma_3, by decide +kernel, by decide +kernel, by decide +kernel⟩
lemma canonicalLive {E : List (ℕ × ℕ)} {Z q : ℕ} (hE : E = [])
    (hs : Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))) :
    ∃ k ≤ q, ∃ t, ∃ S : Finset ℕ, (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) ∧ Live Z0 (mz Z) (tz Z) k t S ∧ canonS Z S := by
  classical
  subst E
  obtain ⟨k,hk,t,S,hw,hl⟩ := hs.live
  by_cases hz : Z = 0
  · subst Z
    let P (n : ℕ) := ∃ k ≤ q, ∃ t, ∃ S : Finset ℕ, (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0) ∧ Live Z0 (mz 0) (tz 0) k t S ∧ rawScore [] S = n
    have ex : ∃ n, P n := ⟨_,k,hk,t,S,hw,hl,rfl⟩
    obtain ⟨l,hq,t',T,hs',hl',hc⟩ := Nat.find_spec ex
    refine ⟨l,hq,t',T,hs',hl',Or.inr ?_⟩
    intro p hp
    obtain ⟨s,ha⟩ := supportPerms_sound p hp
    obtain ⟨l',he,t'',T',hw',hT',hsum⟩ := transportSupport ha hs' hl'
    have hmin : Nat.find ex ≤ rawScore [] T' := Nat.find_min' ex ⟨l',le_trans he hq,t'',T',hw',hT',rfl⟩
    rw [hc]
    exact le_trans hmin hsum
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
    simp only [canonFast_ok hrep hCan, Bool.true_and, startv, bR, hhas, hble, Bool.cond_true] at h3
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


def flipWord (m w : ℕ) : ℕ := m ^^^ (w &&& m)
lemma flipUnary (m a : ℕ) : flipWord m (a ^^^ m) = flipWord m a ^^^ m := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [flipWord, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases m.testBit i <;> rfl
lemma flipBinary (d : Bool) (m a b : ℕ) : flipWord m (op d a b) = op (!d) (flipWord m a) (flipWord m b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [flipWord, Nat.testBit_xor, Nat.testBit_and, op_bit]
  cases d <;> cases a.testBit i <;> cases b.testBit i <;> cases m.testBit i <;> rfl
lemma dualSolution {m T q : ℕ} {S : Set ℕ} (h : Sol Z0 m T q S) :
    ∀ {V : Set ℕ}, (∀ a ∈ S, flipWord m a ∈ V) → Sol Z0 m (flipWord m T) q V := by
  induction h with
  | done h => exact fun hh => .done (hh _ h)
  | un ha _ ih =>
    intro V hh
    apply Sol.un (hh _ ha)
    apply ih
    intro w hw
    rcases hw with rfl | hw
    · rw [flipUnary]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hh _ hw)
  | @bi q S d a b ha hb hd _ ih =>
    intro V hh
    apply Sol.bi (hh _ ha) (hh _ hb) (al0 (!d) _ _)
    apply ih
    intro w hw
    rcases hw with rfl | hw
    · rw [flipBinary]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hh _ hw)

def origT : ℕ := mz 0 ^^^ tz 0

def inputs : List ℕ := origP.map (· &&& mz 0)
def question (i : Fin 5) (j : Fin 5) : List Bool := PEqualNP.Represents.oneEach i j
def answer (i : Fin 5) (j : Fin 5) : Bool := (23776737 : ℕ).testBit (5 * i.val + j.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows : ∀ k : Fin 668, (mz 0).testBit k.val = true →
    ∃ (i : Fin 5) (j : Fin 5), inputs.map (fun x => x.testBit k.val) = question i j ∧
      answer i j = origT.testBit k.val := by decide +kernel

lemma originalRows (D : Circuit) (fan : FanInTwo D)
    (right : ∀ (i : Fin 5) (j : Fin 5), D.eval (question i j) = answer i j) :
    Sol Z0 (mz 0) origT D.size (C (mz 0) {w | w ∈ inputs}) := by
  obtain ⟨gs, out⟩ := D
  have sub : ∀ x ∈ inputs, x &&& mz 0 = x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [Nat.and_assoc, Nat.and_self]
  have initial : ∀ x ∈ inputs, x ∈ C (mz 0) {w | w ∈ inputs} := fun _ h => Or.inl h
  refine ex_sol (mz 0) gs inputs _ initial (Or.inr (Set.mem_insert _ _))
    (Or.inr (Set.mem_insert_of_mem _ rfl)) fan ⟨out, ?_⟩
  have outSub := getD_mem (S := {x | x &&& mz 0 = x}) (ex_sub (mz 0) sub (gs := gs))
    (by simp) out
  have targetSub : origT &&& mz 0 = origT := by decide +kernel
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases active : (mz 0).testBit k = true
  · have within : k < 668 := by
      by_contra! large
      have small : mz 0 < 2 ^ 668 := by decide +kernel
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



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma containsDual : inputs.all (fun w => rawP.contains (flipWord (mz 0) w)) = true := by decide +kernel
lemma flip_zero (m : ℕ) : flipWord m 0 = m := by simp [flipWord]
lemma flip_self (m : ℕ) : flipWord m m = 0 := by simp [flipWord]
lemma flip_mask (m a : ℕ) : flipWord m a = flipWord m a &&& m := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [flipWord, Nat.testBit_and, Nat.testBit_xor]
  cases m.testBit i <;> cases a.testBit i <;> rfl
lemma liftC {m : ℕ} {S V : Set ℕ} (h : ∀ w ∈ S, flipWord m w ∈ V) :
    ∀ w ∈ C m S, flipWord m w ∈ C m V := by
  intro w hw
  rcases hw with hw | hz | hm
  · exact Or.inl (h w hw)
  · change w = 0 at hz
    subst w
    rw [flip_zero]
    exact Or.inr (Or.inr rfl)
  · change w = m at hm
    subst w
    rw [flip_self]
    exact Or.inr (Or.inl rfl)
lemma dualInput {w : ℕ} (hi : w ∈ inputs) : flipWord (mz 0) w ∈ WZ [] 0 := by
  have hh := List.all_eq_true.1 containsDual w hi
  have mem : flipWord (mz 0) w ∈ rawP := List.contains_iff_mem.1 hh
  refine ⟨flipWord (mz 0) w, ?_, flip_mask _ _⟩
  apply List.mem_append_left
  exact mem
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma target_flip : flipWord (mz 0) origT = tz 0 := by decide +kernel
lemma onRows (D : Circuit) (fan : FanInTwo D)
    (right : ∀ (i : Fin 5) (j : Fin 5), D.eval (question i j) = answer i j) :
    Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)) := by
  exact (congrArg (fun T => Sol Z0 (mz 0) T D.size (C (mz 0) (WZ [] 0))) target_flip).mp
    (dualSolution (originalRows D fan right) (liftC (fun _ hw => dualInput hw)))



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
  canonFast Z t v && startv (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (pL (Q.map fun e => 16 + (K - e.2)))
    K t (pwr [] Z) H ph v

def sector (v : List W) (n : ℕ) : ℕ := (v.foldl (fun h w => h * 97 + w.r) 0) % n

noncomputable def component (Q : List (ℕ × ℕ)) (Z K t H ph n i : ℕ) : Bool :=
  (fun l m P g B p =>
    frc (avl P m (rawL [])) (fun v =>
      st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
        anySub (pos t) l v 0 (fun r =>
          Nat.beq (sector r n) i && (canonFast Z t r && startv l m g B K t p H ph r))))
    (lz Z) (mz Z) (PZ Q) (pL (Q.map fun _ => 16))
    (pL (Q.map fun e => 16 + (K - e.2))) (pwr [] Z)

lemma component_at (Q : List (ℕ × ℕ)) (Z K t H ph n i : ℕ) :
    component Q Z K t H ph n i =
    anySub (pos t) (lz Z) (avl (PZ Q) (mz Z) (rawL [])) 0
      (fun r => Nat.beq (sector r n) i && launch Q Z K t H ph r) := by
  simp only [component, frc_eq, st_eq, launch] <;> rfl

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
    have test : component Q Z K t H ph n (sector r n) = true := by
      rw [component_at]
      exact all _ (by simp [yes])
    rw [eq] at test
    contradiction

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma sigma_1_inputs : ∀ w ∈ rawP, pullBits sigma_1 w ∈ rawP := by
  have all : rawP.all (fun w => decide (pullBits sigma_1 w ∈ rawP)) = true := by decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.1 all x hx)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma sigma_2_inputs : ∀ w ∈ rawP, pullBits sigma_2 w ∈ rawP := by
  have all : rawP.all (fun w => decide (pullBits sigma_2 w ∈ rawP)) = true := by decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.1 all x hx)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma sigma_3_inputs : ∀ w ∈ rawP, pullBits sigma_3 w ∈ rawP := by
  have all : rawP.all (fun w => decide (pullBits sigma_3 w ∈ rawP)) = true := by decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.1 all x hx)
def q_105 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_105 : Imp [] 105 6 :=
  imp_okE (e := (105,6)) (E := []) (Q := q_105) (Or.inl rfl) (by decide +kernel) (by simp [q_105])
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_165 : Imp [] 165 6 := transportCut sigma_1 (a := 165) (b := 105) (k := 6) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_105
def q_53 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_53 : Imp [] 53 5 :=
  imp_okE (e := (53,5)) (E := []) (Q := q_53) (Or.inl rfl) (by decide +kernel) (by simp [q_53])
def q_101 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_101 : Imp [] 101 5 :=
  imp_okE (e := (101,5)) (E := []) (Q := q_101) (Or.inl rfl) (by decide +kernel) (by simp [q_101])
def q_109 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_109 : Imp [] 109 4 :=
  imp_okE (e := (109,4)) (E := []) (Q := q_109) (Or.inl rfl) (by decide +kernel) (by simp [q_109])
def q_37 : List (ℕ × ℕ) := [(165, 6), (53, 5), (101, 5), (109, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_37 : Imp [] 37 7 :=
  imp_okE (e := (37,7)) (E := []) (Q := q_37) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_37, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_165
    · exact rect_53
    · exact rect_101
    · exact rect_109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_41 : Imp [] 41 7 := transportCut sigma_1 (a := 41) (b := 37) (k := 7) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_37
def q_113 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_113 : Imp [] 113 6 :=
  imp_okE (e := (113,6)) (E := []) (Q := q_113) (Or.inl rfl) (by decide +kernel) (by simp [q_113])
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_177 : Imp [] 177 6 := transportCut sigma_1 (a := 177) (b := 113) (k := 6) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_113
def q_305 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_305 : Imp [] 305 6 :=
  imp_okE (e := (305,6)) (E := []) (Q := q_305) (Or.inl rfl) (by decide +kernel) (by simp [q_305])
def q_49 : List (ℕ × ℕ) := [(113, 6), (177, 6), (305, 6), (53, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_49 : Imp [] 49 7 :=
  imp_okE (e := (49,7)) (E := []) (Q := q_49) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_49, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_113
    · exact rect_177
    · exact rect_305
    · exact rect_53)
def q_274 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_274 : Imp [] 274 6 :=
  imp_okE (e := (274,6)) (E := []) (Q := q_274) (Or.inl rfl) (by decide +kernel) (by simp [q_274])
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_545 : Imp [] 545 6 := transportCut sigma_2 (a := 545) (b := 274) (k := 6) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_274
def q_57 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_57 : Imp [] 57 5 :=
  imp_okE (e := (57,5)) (E := []) (Q := q_57) (Or.inl rfl) (by decide +kernel) (by simp [q_57])
def q_169 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_169 : Imp [] 169 5 :=
  imp_okE (e := (169,5)) (E := []) (Q := q_169) (Or.inl rfl) (by decide +kernel) (by simp [q_169])
def q_547 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_547 : Imp [] 547 5 :=
  imp_okE (e := (547,5)) (E := []) (Q := q_547) (Or.inl rfl) (by decide +kernel) (by simp [q_547])
def q_117 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_117 : Imp [] 117 4 :=
  imp_okE (e := (117,4)) (E := []) (Q := q_117) (Or.inl rfl) (by decide +kernel) (by simp [q_117])
def q_121 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_121 : Imp [] 121 4 :=
  imp_okE (e := (121,4)) (E := []) (Q := q_121) (Or.inl rfl) (by decide +kernel) (by simp [q_121])
def q_33 : List (ℕ × ℕ) := [(37, 7), (41, 7), (49, 7), (545, 6), (105, 6), (113, 6), (165, 6), (177, 6), (305, 6), (53, 5), (57, 5), (101, 5), (169, 5), (547, 5), (109, 4), (117, 4), (121, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_0_0 : chk [] q_33 33 8 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_33_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_33_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_33 33 8 0 p.1 p.2 = false := by
  refine ⟨m_33_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_33_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_33_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_0_0 : component q_33 33 8 1 67108864 0 5 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_0_1 : component q_33 33 8 1 67108864 0 5 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_0_2 : component q_33 33 8 1 67108864 0 5 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_0_3 : component q_33 33 8 1 67108864 0 5 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_0_4 : component q_33 33 8 1 67108864 0 5 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_0 : chk [] q_33 33 8 1 67108864 0 = false := by
  apply components (n := 5) (by decide)
  intro i hi
  interval_cases i
  · exact chk_33_1_0_0
  · exact chk_33_1_0_1
  · exact chk_33_1_0_2
  · exact chk_33_1_0_3
  · exact chk_33_1_0_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_1_0 : component q_33 33 8 1 4294967296 0 5 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_1_1 : component q_33 33 8 1 4294967296 0 5 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_1_2 : component q_33 33 8 1 4294967296 0 5 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_1_3 : component q_33 33 8 1 4294967296 0 5 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_1_4 : component q_33 33 8 1 4294967296 0 5 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_1 : chk [] q_33 33 8 1 4294967296 0 = false := by
  apply components (n := 5) (by decide)
  intro i hi
  interval_cases i
  · exact chk_33_1_1_0
  · exact chk_33_1_1_1
  · exact chk_33_1_1_2
  · exact chk_33_1_1_3
  · exact chk_33_1_1_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_2 : chk [] q_33 33 8 1 2159781243789648830703646961486504920402998421895649999324188680 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_3 : chk [] q_33 33 8 1 2009113970962164895368496116314851449336311730458326638602276 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_4 : chk [] q_33 33 8 1 23088624113113145882902798408140116770658886466335347826529699330 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_5 : chk [] q_33 33 8 1 206697236753869371975691944163194246355582883654596240746742016 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_1_6 : chk [] q_33 33 8 1 870961209511670424002001111011477290856969766521225415976435921 0 = false := by decide +kernel
def m_33_1 : List (ℕ × ℕ) := [(67108864, 0), (4294967296, 0), (2159781243789648830703646961486504920402998421895649999324188680, 1), (2009113970962164895368496116314851449336311730458326638602276, 0), (23088624113113145882902798408140116770658886466335347826529699330, 0), (206697236753869371975691944163194246355582883654596240746742016, 0), (870961209511670424002001111011477290856969766521225415976435921, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_33_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_33 33 8 1 p.1 p.2 = false := by
  refine ⟨m_33_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_33_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk_33_1_0
  · exact chk_33_1_1
  · exact chk_33_1_2
  · exact chk_33_1_3
  · exact chk_33_1_4
  · exact chk_33_1_5
  · exact chk_33_1_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_2_0_0 : component q_33 33 8 2 25341574410220172035649125398642070572886320173892060081042248324 1 5 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_2_0_1 : component q_33 33 8 2 25341574410220172035649125398642070572886320173892060081042248324 1 5 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_2_0_2 : component q_33 33 8 2 25341574410220172035649125398642070572886320173892060081042248324 1 5 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_2_0_3 : component q_33 33 8 2 25341574410220172035649125398642070572886320173892060081042248324 1 5 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_2_0_4 : component q_33 33 8 2 25341574410220172035649125398642070572886320173892060081042248324 1 5 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_2_0 : chk [] q_33 33 8 2 25341574410220172035649125398642070572886320173892060081042248324 1 = false := by
  apply components (n := 5) (by decide)
  intro i hi
  interval_cases i
  · exact chk_33_2_0_0
  · exact chk_33_2_0_1
  · exact chk_33_2_0_2
  · exact chk_33_2_0_3
  · exact chk_33_2_0_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_2_1_0 : component q_33 33 8 2 986498506919124638830381522275537506837453676245217732535496059 0 5 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_2_1_1 : component q_33 33 8 2 986498506919124638830381522275537506837453676245217732535496059 0 5 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_2_1_2 : component q_33 33 8 2 986498506919124638830381522275537506837453676245217732535496059 0 5 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_2_1_3 : component q_33 33 8 2 986498506919124638830381522275537506837453676245217732535496059 0 5 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_2_1_4 : component q_33 33 8 2 986498506919124638830381522275537506837453676245217732535496059 0 5 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_2_1 : chk [] q_33 33 8 2 986498506919124638830381522275537506837453676245217732535496059 0 = false := by
  apply components (n := 5) (by decide)
  intro i hi
  interval_cases i
  · exact chk_33_2_1_0
  · exact chk_33_2_1_1
  · exact chk_33_2_1_2
  · exact chk_33_2_1_3
  · exact chk_33_2_1_4
def m_33_2 : List (ℕ × ℕ) := [(25341574410220172035649125398642070572886320173892060081042248324, 1), (986498506919124638830381522275537506837453676245217732535496059, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_33_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_33 33 8 2 p.1 p.2 = false := by
  refine ⟨m_33_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_33_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_33_2_0
  · exact chk_33_2_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_3_0 : chk [] q_33 33 8 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_33_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_33_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_33 33 8 3 p.1 p.2 = false := by
  refine ⟨m_33_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_33_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_33_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_4_0 : chk [] q_33 33 8 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_33_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_33_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_33 33 8 4 p.1 p.2 = false := by
  refine ⟨m_33_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_33_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_33_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_5_0 : chk [] q_33 33 8 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_33_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_33_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_33 33 8 5 p.1 p.2 = false := by
  refine ⟨m_33_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_33_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_33_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_6_0 : chk [] q_33 33 8 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_33_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_33_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_33 33 8 6 p.1 p.2 = false := by
  refine ⟨m_33_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_33_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_33_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_7_0 : chk [] q_33 33 8 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_33_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_33_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_33 33 8 7 p.1 p.2 = false := by
  refine ⟨m_33_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_33_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_33_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_33_8_0 : chk [] q_33 33 8 8 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_33_8 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_33_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_33 33 8 8 p.1 p.2 = false := by
  refine ⟨m_33_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_33_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_33_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_33 : Imp [] 33 9 := by
  apply imp_of (Q := q_33) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_33, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_37
    · exact rect_41
    · exact rect_49
    · exact rect_545
    · exact rect_105
    · exact rect_113
    · exact rect_165
    · exact rect_177
    · exact rect_305
    · exact rect_53
    · exact rect_57
    · exact rect_101
    · exact rect_169
    · exact rect_547
    · exact rect_109
    · exact rect_117
    · exact rect_121)
  right
  intro t ht
  interval_cases t
  · exact grade_33_0
  · exact grade_33_1
  · exact grade_33_2
  · exact grade_33_3
  · exact grade_33_4
  · exact grade_33_5
  · exact grade_33_6
  · exact grade_33_7
  · exact grade_33_8
def q_205 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_205 : Imp [] 205 4 :=
  imp_okE (e := (205,4)) (E := []) (Q := q_205) (Or.inl rfl) (by decide +kernel) (by simp [q_205])
def q_213 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_213 : Imp [] 213 4 :=
  imp_okE (e := (213,4)) (E := []) (Q := q_213) (Or.inl rfl) (by decide +kernel) (by simp [q_213])
def q_229 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_229 : Imp [] 229 4 :=
  imp_okE (e := (229,4)) (E := []) (Q := q_229) (Or.inl rfl) (by decide +kernel) (by simp [q_229])
def q_453 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_453 : Imp [] 453 4 :=
  imp_okE (e := (453,4)) (E := []) (Q := q_453) (Or.inl rfl) (by decide +kernel) (by simp [q_453])
def q_197 : List (ℕ × ℕ) := [(205, 4), (213, 4), (229, 4), (453, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_197 : Imp [] 197 6 :=
  imp_okE (e := (197,6)) (E := []) (Q := q_197) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_197, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_205
    · exact rect_213
    · exact rect_229
    · exact rect_453)
def q_77 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_77 : Imp [] 77 5 :=
  imp_okE (e := (77,5)) (E := []) (Q := q_77) (Or.inl rfl) (by decide +kernel) (by simp [q_77])
def q_69 : List (ℕ × ℕ) := [(197, 6), (77, 5), (101, 5), (109, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_69 : Imp [] 69 7 :=
  imp_okE (e := (69,7)) (E := []) (Q := q_69) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_69, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_197
    · exact rect_77
    · exact rect_101
    · exact rect_109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_201 : Imp [] 201 6 := transportCut sigma_1 (a := 201) (b := 197) (k := 6) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_197
def q_329 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_329 : Imp [] 329 6 :=
  imp_okE (e := (329,6)) (E := []) (Q := q_329) (Or.inl rfl) (by decide +kernel) (by simp [q_329])
def q_73 : List (ℕ × ℕ) := [(105, 6), (201, 6), (329, 6), (77, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_73 : Imp [] 73 7 :=
  imp_okE (e := (73,7)) (E := []) (Q := q_73) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_73, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_105
    · exact rect_201
    · exact rect_329
    · exact rect_77)
def q_89 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_89 : Imp [] 89 5 :=
  imp_okE (e := (89,5)) (E := []) (Q := q_89) (Or.inl rfl) (by decide +kernel) (by simp [q_89])
def q_209 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_209 : Imp [] 209 5 :=
  imp_okE (e := (209,5)) (E := []) (Q := q_209) (Or.inl rfl) (by decide +kernel) (by simp [q_209])
def q_81 : List (ℕ × ℕ) := [(113, 6), (89, 5), (209, 5), (117, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_81 : Imp [] 81 7 :=
  imp_okE (e := (81,7)) (E := []) (Q := q_81) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_81, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_113
    · exact rect_89
    · exact rect_209
    · exact rect_117)
def q_276 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_276 : Imp [] 276 6 :=
  imp_okE (e := (276,6)) (E := []) (Q := q_276) (Or.inl rfl) (by decide +kernel) (by simp [q_276])
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_577 : Imp [] 577 6 := transportCut sigma_2 (a := 577) (b := 276) (k := 6) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_276
def q_579 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_579 : Imp [] 579 5 :=
  imp_okE (e := (579,5)) (E := []) (Q := q_579) (Or.inl rfl) (by decide +kernel) (by simp [q_579])
def q_217 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_217 : Imp [] 217 4 :=
  imp_okE (e := (217,4)) (E := []) (Q := q_217) (Or.inl rfl) (by decide +kernel) (by simp [q_217])
def q_233 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_233 : Imp [] 233 4 :=
  imp_okE (e := (233,4)) (E := []) (Q := q_233) (Or.inl rfl) (by decide +kernel) (by simp [q_233])
def q_241 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_241 : Imp [] 241 4 :=
  imp_okE (e := (241,4)) (E := []) (Q := q_241) (Or.inl rfl) (by decide +kernel) (by simp [q_241])
def q_331 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_331 : Imp [] 331 4 :=
  imp_okE (e := (331,4)) (E := []) (Q := q_331) (Or.inl rfl) (by decide +kernel) (by simp [q_331])
def q_333 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_333 : Imp [] 333 4 :=
  imp_okE (e := (333,4)) (E := []) (Q := q_333) (Or.inl rfl) (by decide +kernel) (by simp [q_333])
def q_345 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_345 : Imp [] 345 4 :=
  imp_okE (e := (345,4)) (E := []) (Q := q_345) (Or.inl rfl) (by decide +kernel) (by simp [q_345])
def q_361 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_361 : Imp [] 361 4 :=
  imp_okE (e := (361,4)) (E := []) (Q := q_361) (Or.inl rfl) (by decide +kernel) (by simp [q_361])
def q_369 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_369 : Imp [] 369 4 :=
  imp_okE (e := (369,4)) (E := []) (Q := q_369) (Or.inl rfl) (by decide +kernel) (by simp [q_369])
def q_457 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_457 : Imp [] 457 4 :=
  imp_okE (e := (457,4)) (E := []) (Q := q_457) (Or.inl rfl) (by decide +kernel) (by simp [q_457])
def q_835 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_835 : Imp [] 835 4 :=
  imp_okE (e := (835,4)) (E := []) (Q := q_835) (Or.inl rfl) (by decide +kernel) (by simp [q_835])
def q_841 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_841 : Imp [] 841 4 :=
  imp_okE (e := (841,4)) (E := []) (Q := q_841) (Or.inl rfl) (by decide +kernel) (by simp [q_841])
def q_71 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_71 : Imp [] 71 3 :=
  imp_okE (e := (71,3)) (E := []) (Q := q_71) (Or.inl rfl) (by decide +kernel) (by simp [q_71])
def q_83 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_83 : Imp [] 83 3 :=
  imp_okE (e := (83,3)) (E := []) (Q := q_83) (Or.inl rfl) (by decide +kernel) (by simp [q_83])
def q_99 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_99 : Imp [] 99 3 :=
  imp_okE (e := (99,3)) (E := []) (Q := q_99) (Or.inl rfl) (by decide +kernel) (by simp [q_99])
def q_195 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_195 : Imp [] 195 3 :=
  imp_okE (e := (195,3)) (E := []) (Q := q_195) (Or.inl rfl) (by decide +kernel) (by simp [q_195])
def q_581 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_581 : Imp [] 581 3 :=
  imp_okE (e := (581,3)) (E := []) (Q := q_581) (Or.inl rfl) (by decide +kernel) (by simp [q_581])
def q_593 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_593 : Imp [] 593 3 :=
  imp_okE (e := (593,3)) (E := []) (Q := q_593) (Or.inl rfl) (by decide +kernel) (by simp [q_593])
def q_609 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_609 : Imp [] 609 3 :=
  imp_okE (e := (609,3)) (E := []) (Q := q_609) (Or.inl rfl) (by decide +kernel) (by simp [q_609])
def q_705 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_705 : Imp [] 705 3 :=
  imp_okE (e := (705,3)) (E := []) (Q := q_705) (Or.inl rfl) (by decide +kernel) (by simp [q_705])
def q_65 : List (ℕ × ℕ) := [(69, 7), (73, 7), (81, 7), (577, 6), (105, 6), (113, 6), (197, 6), (201, 6), (329, 6), (77, 5), (89, 5), (101, 5), (209, 5), (579, 5), (109, 4), (117, 4), (121, 4), (205, 4), (213, 4), (217, 4), (229, 4), (233, 4), (241, 4), (331, 4), (333, 4), (345, 4), (361, 4), (369, 4), (453, 4), (457, 4), (835, 4), (841, 4), (71, 3), (83, 3), (99, 3), (195, 3), (581, 3), (593, 3), (609, 3), (705, 3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_0_0 : chk [] q_65 65 8 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_65_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_65_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_65 65 8 0 p.1 p.2 = false := by
  refine ⟨m_65_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_65_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_65_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_1_0_0 : component q_65 65 8 1 1073741824 0 5 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_1_0_1 : component q_65 65 8 1 1073741824 0 5 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_1_0_2 : component q_65 65 8 1 1073741824 0 5 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_1_0_3 : component q_65 65 8 1 1073741824 0 5 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_1_0_4 : component q_65 65 8 1 1073741824 0 5 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_1_0 : chk [] q_65 65 8 1 1073741824 0 = false := by
  apply components (n := 5) (by decide)
  intro i hi
  interval_cases i
  · exact chk_65_1_0_0
  · exact chk_65_1_0_1
  · exact chk_65_1_0_2
  · exact chk_65_1_0_3
  · exact chk_65_1_0_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_1_1 : chk [] q_65 65 8 1 649037420474098158885442286526756 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_1_2 : chk [] q_65 65 8 1 1041603726441177311196137825036007158602433754783985857840023618 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_1_3 : chk [] q_65 65 8 1 51875967134265475726637750136628343283831349313853841673289864 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_1_4 : chk [] q_65 65 8 1 4965441753594289870543650567322694888067773505837621316192076817 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_1_5 : chk [] q_65 65 8 1 20269151469969564017013080778421628652349261142042931354512085504 0 = false := by decide +kernel
def m_65_1 : List (ℕ × ℕ) := [(1073741824, 0), (649037420474098158885442286526756, 0), (1041603726441177311196137825036007158602433754783985857840023618, 1), (51875967134265475726637750136628343283831349313853841673289864, 0), (4965441753594289870543650567322694888067773505837621316192076817, 0), (20269151469969564017013080778421628652349261142042931354512085504, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_65_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_65 65 8 1 p.1 p.2 = false := by
  refine ⟨m_65_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_65_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk_65_1_0
  · exact chk_65_1_1
  · exact chk_65_1_2
  · exact chk_65_1_3
  · exact chk_65_1_4
  · exact chk_65_1_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_2_0_0 : component q_65 65 8 2 19423517003164324961913948356143123569243512064819578383472684960 1 5 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_2_0_1 : component q_65 65 8 2 19423517003164324961913948356143123569243512064819578383472684960 1 5 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_2_0_2 : component q_65 65 8 2 19423517003164324961913948356143123569243512064819578383472684960 1 5 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_2_0_3 : component q_65 65 8 2 19423517003164324961913948356143123569243512064819578383472684960 1 5 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_2_0_4 : component q_65 65 8 2 19423517003164324961913948356143123569243512064819578383472684960 1 5 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_2_0 : chk [] q_65 65 8 2 19423517003164324961913948356143123569243512064819578383472684960 1 = false := by
  apply components (n := 5) (by decide)
  intro i hi
  interval_cases i
  · exact chk_65_2_0_0
  · exact chk_65_2_0_1
  · exact chk_65_2_0_2
  · exact chk_65_2_0_3
  · exact chk_65_2_0_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_2_1_0 : component q_65 65 8 2 6904555913974971712565558564774484510480261785317699430105059423 0 5 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_2_1_1 : component q_65 65 8 2 6904555913974971712565558564774484510480261785317699430105059423 0 5 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_2_1_2 : component q_65 65 8 2 6904555913974971712565558564774484510480261785317699430105059423 0 5 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_2_1_3 : component q_65 65 8 2 6904555913974971712565558564774484510480261785317699430105059423 0 5 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_2_1_4 : component q_65 65 8 2 6904555913974971712565558564774484510480261785317699430105059423 0 5 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_2_1 : chk [] q_65 65 8 2 6904555913974971712565558564774484510480261785317699430105059423 0 = false := by
  apply components (n := 5) (by decide)
  intro i hi
  interval_cases i
  · exact chk_65_2_1_0
  · exact chk_65_2_1_1
  · exact chk_65_2_1_2
  · exact chk_65_2_1_3
  · exact chk_65_2_1_4
def m_65_2 : List (ℕ × ℕ) := [(19423517003164324961913948356143123569243512064819578383472684960, 1), (6904555913974971712565558564774484510480261785317699430105059423, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_65_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_65 65 8 2 p.1 p.2 = false := by
  refine ⟨m_65_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_65_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_65_2_0
  · exact chk_65_2_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_3_0 : chk [] q_65 65 8 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_65_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_65_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_65 65 8 3 p.1 p.2 = false := by
  refine ⟨m_65_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_65_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_65_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_4_0 : chk [] q_65 65 8 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_65_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_65_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_65 65 8 4 p.1 p.2 = false := by
  refine ⟨m_65_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_65_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_65_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_5_0 : chk [] q_65 65 8 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_65_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_65_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_65 65 8 5 p.1 p.2 = false := by
  refine ⟨m_65_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_65_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_65_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_6_0 : chk [] q_65 65 8 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_65_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_65_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_65 65 8 6 p.1 p.2 = false := by
  refine ⟨m_65_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_65_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_65_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_7_0 : chk [] q_65 65 8 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_65_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_65_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_65 65 8 7 p.1 p.2 = false := by
  refine ⟨m_65_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_65_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_65_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_65_8_0 : chk [] q_65 65 8 8 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_65_8 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_65_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_65 65 8 8 p.1 p.2 = false := by
  refine ⟨m_65_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_65_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_65_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_65 : Imp [] 65 9 := by
  apply imp_of (Q := q_65) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_65, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_69
    · exact rect_73
    · exact rect_81
    · exact rect_577
    · exact rect_105
    · exact rect_113
    · exact rect_197
    · exact rect_201
    · exact rect_329
    · exact rect_77
    · exact rect_89
    · exact rect_101
    · exact rect_209
    · exact rect_579
    · exact rect_109
    · exact rect_117
    · exact rect_121
    · exact rect_205
    · exact rect_213
    · exact rect_217
    · exact rect_229
    · exact rect_233
    · exact rect_241
    · exact rect_331
    · exact rect_333
    · exact rect_345
    · exact rect_361
    · exact rect_369
    · exact rect_453
    · exact rect_457
    · exact rect_835
    · exact rect_841
    · exact rect_71
    · exact rect_83
    · exact rect_99
    · exact rect_195
    · exact rect_581
    · exact rect_593
    · exact rect_609
    · exact rect_705)
  right
  intro t ht
  interval_cases t
  · exact grade_65_0
  · exact grade_65_1
  · exact grade_65_2
  · exact grade_65_3
  · exact grade_65_4
  · exact grade_65_5
  · exact grade_65_6
  · exact grade_65_7
  · exact grade_65_8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_129 : Imp [] 129 9 := transportCut sigma_1 (a := 129) (b := 65) (k := 9) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_65
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_133 : Imp [] 133 7 := transportCut sigma_1 (a := 133) (b := 73) (k := 7) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_73
def q_5 : List (ℕ × ℕ) := [(37, 7), (69, 7), (133, 7), (165, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_5 : Imp [] 5 8 :=
  imp_okE (e := (5,8)) (E := []) (Q := q_5) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_5, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_37
    · exact rect_69
    · exact rect_133
    · exact rect_165)
def q_1 : List (ℕ × ℕ) := [(33, 9), (65, 9), (129, 9), (5, 8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_1 : Imp [] 1 10 :=
  imp_okE (e := (1,10)) (E := []) (Q := q_1) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_1, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_33
    · exact rect_65
    · exact rect_129
    · exact rect_5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_258 : Imp [] 258 9 := transportCut sigma_2 (a := 258) (b := 33) (k := 9) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_33
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_330 : Imp [] 330 6 := transportCut sigma_3 (a := 330) (b := 105) (k := 6) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_105
def q_202 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_202 : Imp [] 202 5 :=
  imp_okE (e := (202,5)) (E := []) (Q := q_202) (Or.inl rfl) (by decide +kernel) (by simp [q_202])
def q_106 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_106 : Imp [] 106 4 :=
  imp_okE (e := (106,4)) (E := []) (Q := q_106) (Or.inl rfl) (by decide +kernel) (by simp [q_106])
def q_74 : List (ℕ × ℕ) := [(330, 6), (202, 5), (106, 4), (331, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_74 : Imp [] 74 7 :=
  imp_okE (e := (74,7)) (E := []) (Q := q_74) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_74, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_330
    · exact rect_202
    · exact rect_106
    · exact rect_331)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_164 : Imp [] 164 7 := transportCut sigma_2 (a := 164) (b := 74) (k := 7) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_74
def q_70 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_70 : Imp [] 70 6 :=
  imp_okE (e := (70,6)) (E := []) (Q := q_70) (Or.inl rfl) (by decide +kernel) (by simp [q_70])
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_100 : Imp [] 100 6 := transportCut sigma_2 (a := 100) (b := 70) (k := 6) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_70
def q_36 : List (ℕ × ℕ) := [(37, 7), (164, 7), (100, 6), (165, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_36 : Imp [] 36 8 :=
  imp_okE (e := (36,8)) (E := []) (Q := q_36) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_36, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_37
    · exact rect_164
    · exact rect_100
    · exact rect_165)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_66 : Imp [] 66 8 := transportCut sigma_2 (a := 66) (b := 36) (k := 8) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_36
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_130 : Imp [] 130 8 := transportCut sigma_3 (a := 130) (b := 36) (k := 8) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_36
def q_116 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_116 : Imp [] 116 5 :=
  imp_okE (e := (116,5)) (E := []) (Q := q_116) (Or.inl rfl) (by decide +kernel) (by simp [q_116])
def q_114 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_114 : Imp [] 114 4 :=
  imp_okE (e := (114,4)) (E := []) (Q := q_114) (Or.inl rfl) (by decide +kernel) (by simp [q_114])
def q_112 : List (ℕ × ℕ) := [(113, 6), (116, 5), (114, 4), (117, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_112 : Imp [] 112 7 :=
  imp_okE (e := (112,7)) (E := []) (Q := q_112) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_112, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_113
    · exact rect_116
    · exact rect_114
    · exact rect_117)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_176 : Imp [] 176 7 := transportCut sigma_1 (a := 176) (b := 112) (k := 7) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_112
def q_306 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_306 : Imp [] 306 5 :=
  imp_okE (e := (306,5)) (E := []) (Q := q_306) (Or.inl rfl) (by decide +kernel) (by simp [q_306])
def q_308 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_308 : Imp [] 308 5 :=
  imp_okE (e := (308,5)) (E := []) (Q := q_308) (Or.inl rfl) (by decide +kernel) (by simp [q_308])
def q_312 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_312 : Imp [] 312 5 :=
  imp_okE (e := (312,5)) (E := []) (Q := q_312) (Or.inl rfl) (by decide +kernel) (by simp [q_312])
def q_304 : List (ℕ × ℕ) := [(305, 6), (306, 5), (308, 5), (312, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_304 : Imp [] 304 7 :=
  imp_okE (e := (304,7)) (E := []) (Q := q_304) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_304, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_305
    · exact rect_306
    · exact rect_308
    · exact rect_312)
def q_48 : List (ℕ × ℕ) := [(49, 7), (112, 7), (176, 7), (304, 7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_48 : Imp [] 48 8 :=
  imp_okE (e := (48,8)) (E := []) (Q := q_48) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_48, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_49
    · exact rect_112
    · exact rect_176
    · exact rect_304)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_514 : Imp [] 514 8 := transportCut sigma_2 (a := 514) (b := 48) (k := 8) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_48
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_134 : Imp [] 134 7 := transportCut sigma_1 (a := 134) (b := 74) (k := 7) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_74
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_322 : Imp [] 322 7 := transportCut sigma_2 (a := 322) (b := 37) (k := 7) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_37
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_386 : Imp [] 386 7 := transportCut sigma_3 (a := 386) (b := 37) (k := 7) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_37
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_515 : Imp [] 515 7 := transportCut sigma_2 (a := 515) (b := 304) (k := 7) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_304
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_518 : Imp [] 518 7 := transportCut sigma_2 (a := 518) (b := 112) (k := 7) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_112
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_522 : Imp [] 522 7 := transportCut sigma_3 (a := 522) (b := 112) (k := 7) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_112
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_770 : Imp [] 770 7 := transportCut sigma_2 (a := 770) (b := 49) (k := 7) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_49
def q_34 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_34 : Imp [] 34 6 :=
  imp_okE (e := (34,6)) (E := []) (Q := q_34) (Or.inl rfl) (by decide +kernel) (by simp [q_34])
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_138 : Imp [] 138 6 := transportCut sigma_1 (a := 138) (b := 70) (k := 6) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_70
def q_2 : List (ℕ × ℕ) := [(258, 9), (66, 8), (130, 8), (514, 8), (74, 7), (134, 7), (322, 7), (386, 7), (515, 7), (518, 7), (522, 7), (770, 7), (34, 6), (70, 6), (138, 6), (274, 6), (330, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_0_0 : chk [] q_2 2 9 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_2_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_2_1_0 : chk [] q_2 2 9 1 6612600871245216598991367581031138149533309890447684437492642854 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_1 : chk [] q_2 2 9 1 15942165662815986143304233694110646833247875062532097110926640009 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_1_2 : chk [] q_2 2 9 1 3773306383078093932183905645775823096942588897157496265158461520 0 = false := by decide +kernel
def m_2_1 : List (ℕ × ℕ) := [(6612600871245216598991367581031138149533309890447684437492642854, 1), (15942165662815986143304233694110646833247875062532097110926640009, 0), (3773306383078093932183905645775823096942588897157496265158461520, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_2_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_2 2 9 1 p.1 p.2 = false := by
  refine ⟨m_2_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_2_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact chk_2_1_0
  · exact chk_2_1_1
  · exact chk_2_1_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_2_0 : chk [] q_2 2 9 2 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_2_2 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_2_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_2 2 9 2 p.1 p.2 = false := by
  refine ⟨m_2_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_2_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_2_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_2_3_0 : chk [] q_2 2 9 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_2_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_2_4_0 : chk [] q_2 2 9 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_2_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_2_5_0 : chk [] q_2 2 9 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_2_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_2_6_0 : chk [] q_2 2 9 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_2_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_2_7_0 : chk [] q_2 2 9 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_2_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_2_8_0 : chk [] q_2 2 9 8 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_2_8 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_2_9_0 : chk [] q_2 2 9 9 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_2_9 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
  apply imp_of (Q := q_2) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_2, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_258
    · exact rect_66
    · exact rect_130
    · exact rect_514
    · exact rect_74
    · exact rect_134
    · exact rect_322
    · exact rect_386
    · exact rect_515
    · exact rect_518
    · exact rect_522
    · exact rect_770
    · exact rect_34
    · exact rect_70
    · exact rect_138
    · exact rect_274
    · exact rect_330)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_260 : Imp [] 260 9 := transportCut sigma_2 (a := 260) (b := 65) (k := 9) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_65
def q_204 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_204 : Imp [] 204 6 :=
  imp_okE (e := (204,6)) (E := []) (Q := q_204) (Or.inl rfl) (by decide +kernel) (by simp [q_204])
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_332 : Imp [] 332 6 := transportCut sigma_2 (a := 332) (b := 197) (k := 6) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_197
def q_108 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_108 : Imp [] 108 5 :=
  imp_okE (e := (108,5)) (E := []) (Q := q_108) (Or.inl rfl) (by decide +kernel) (by simp [q_108])
def q_76 : List (ℕ × ℕ) := [(204, 6), (332, 6), (77, 5), (108, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_76 : Imp [] 76 7 :=
  imp_okE (e := (76,7)) (E := []) (Q := q_76) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_76, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_204
    · exact rect_332
    · exact rect_77
    · exact rect_108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_196 : Imp [] 196 7 := transportCut sigma_2 (a := 196) (b := 76) (k := 7) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_76
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_324 : Imp [] 324 7 := transportCut sigma_2 (a := 324) (b := 69) (k := 7) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_69
def q_68 : List (ℕ × ℕ) := [(69, 7), (76, 7), (196, 7), (324, 7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_68 : Imp [] 68 8 :=
  imp_okE (e := (68,8)) (E := []) (Q := q_68) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_68, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_69
    · exact rect_76
    · exact rect_196
    · exact rect_324)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_104 : Imp [] 104 7 := transportCut sigma_3 (a := 104) (b := 74) (k := 7) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_74
def q_72 : List (ℕ × ℕ) := [(73, 7), (74, 7), (76, 7), (104, 7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_72 : Imp [] 72 8 :=
  imp_okE (e := (72,8)) (E := []) (Q := q_72) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_72, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_73
    · exact rect_74
    · exact rect_76
    · exact rect_104)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_132 : Imp [] 132 8 := transportCut sigma_1 (a := 132) (b := 72) (k := 8) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_72
def q_84 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_84 : Imp [] 84 6 :=
  imp_okE (e := (84,6)) (E := []) (Q := q_84) (Or.inl rfl) (by decide +kernel) (by simp [q_84])
def q_80 : List (ℕ × ℕ) := [(81, 7), (112, 7), (84, 6), (113, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_80 : Imp [] 80 8 :=
  imp_okE (e := (80,8)) (E := []) (Q := q_80) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_80, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_81
    · exact rect_112
    · exact rect_84
    · exact rect_113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_516 : Imp [] 516 8 := transportCut sigma_2 (a := 516) (b := 80) (k := 8) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_80
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_140 : Imp [] 140 7 := transportCut sigma_1 (a := 140) (b := 76) (k := 7) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_76
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_388 : Imp [] 388 7 := transportCut sigma_2 (a := 388) (b := 73) (k := 7) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_73
def q_4 : List (ℕ × ℕ) := [(260, 9), (5, 8), (36, 8), (68, 8), (132, 8), (516, 8), (37, 7), (69, 7), (76, 7), (133, 7), (134, 7), (140, 7), (164, 7), (196, 7), (324, 7), (388, 7), (518, 7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_4_0_0 : chk [] q_4 4 9 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_4_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_4_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_4 4 9 0 p.1 p.2 = false := by
  refine ⟨m_4_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_4_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_4_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_4_1_0 : chk [] q_4 4 9 1 12252468318339048045397548970332344858428411999893827969175845696 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_4_1_1 : chk [] q_4 4 9 1 14075604598800248629081957950585263221295361850243449844401898687 0 = false := by decide +kernel
def m_4_1 : List (ℕ × ℕ) := [(12252468318339048045397548970332344858428411999893827969175845696, 1), (14075604598800248629081957950585263221295361850243449844401898687, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_4_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_4 4 9 1 p.1 p.2 = false := by
  refine ⟨m_4_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_4_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_4_1_0
  · exact chk_4_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_4_2_0 : chk [] q_4 4 9 2 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_4_2 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_4_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_4 4 9 2 p.1 p.2 = false := by
  refine ⟨m_4_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_4_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_4_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_4_3_0 : chk [] q_4 4 9 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_4_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_4_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_4 4 9 3 p.1 p.2 = false := by
  refine ⟨m_4_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_4_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_4_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_4_4_0 : chk [] q_4 4 9 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_4_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_4_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_4 4 9 4 p.1 p.2 = false := by
  refine ⟨m_4_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_4_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_4_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_4_5_0 : chk [] q_4 4 9 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_4_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_4_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_4 4 9 5 p.1 p.2 = false := by
  refine ⟨m_4_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_4_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_4_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_4_6_0 : chk [] q_4 4 9 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_4_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_4_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_4 4 9 6 p.1 p.2 = false := by
  refine ⟨m_4_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_4_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_4_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_4_7_0 : chk [] q_4 4 9 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_4_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_4_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_4 4 9 7 p.1 p.2 = false := by
  refine ⟨m_4_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_4_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_4_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_4_8_0 : chk [] q_4 4 9 8 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_4_8 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_4_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_4 4 9 8 p.1 p.2 = false := by
  refine ⟨m_4_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_4_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_4_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_4_9_0 : chk [] q_4 4 9 9 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_4_9 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_4_9 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_4 4 9 9 p.1 p.2 = false := by
  refine ⟨m_4_9, by decide +kernel, ?_⟩
  intro p h
  simp only [m_4_9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_4_9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_4 : Imp [] 4 10 := by
  apply imp_of (Q := q_4) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_4, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_260
    · exact rect_5
    · exact rect_36
    · exact rect_68
    · exact rect_132
    · exact rect_516
    · exact rect_37
    · exact rect_69
    · exact rect_76
    · exact rect_133
    · exact rect_134
    · exact rect_140
    · exact rect_164
    · exact rect_196
    · exact rect_324
    · exact rect_388
    · exact rect_518)
  right
  intro t ht
  interval_cases t
  · exact grade_4_0
  · exact grade_4_1
  · exact grade_4_2
  · exact grade_4_3
  · exact grade_4_4
  · exact grade_4_5
  · exact grade_4_6
  · exact grade_4_7
  · exact grade_4_8
  · exact grade_4_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_8 : Imp [] 8 10 := transportCut sigma_1 (a := 8) (b := 4) (k := 10) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_32 : Imp [] 32 10 := transportCut sigma_2 (a := 32) (b := 2) (k := 10) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_64 : Imp [] 64 10 := transportCut sigma_2 (a := 64) (b := 4) (k := 10) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_128 : Imp [] 128 10 := transportCut sigma_3 (a := 128) (b := 4) (k := 10) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_256 : Imp [] 256 10 := transportCut sigma_2 (a := 256) (b := 1) (k := 10) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_145 : Imp [] 145 7 := transportCut sigma_1 (a := 145) (b := 81) (k := 7) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_81
def q_17 : List (ℕ × ℕ) := [(49, 7), (81, 7), (145, 7), (113, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_17 : Imp [] 17 8 :=
  imp_okE (e := (17,8)) (E := []) (Q := q_17) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_17, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_49
    · exact rect_81
    · exact rect_145
    · exact rect_113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_144 : Imp [] 144 8 := transportCut sigma_1 (a := 144) (b := 80) (k := 8) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_80
def q_16 : List (ℕ × ℕ) := [(17, 8), (48, 8), (80, 8), (144, 8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_16 : Imp [] 16 9 :=
  imp_okE (e := (16,9)) (E := []) (Q := q_16) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_16, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_17
    · exact rect_48
    · exact rect_80
    · exact rect_144)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_512 : Imp [] 512 9 := transportCut sigma_2 (a := 512) (b := 16) (k := 9) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_264 : Imp [] 264 9 := transportCut sigma_3 (a := 264) (b := 65) (k := 9) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_65
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_9 : Imp [] 9 8 := transportCut sigma_1 (a := 9) (b := 5) (k := 8) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_40 : Imp [] 40 8 := transportCut sigma_1 (a := 40) (b := 36) (k := 8) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_36
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_136 : Imp [] 136 8 := transportCut sigma_1 (a := 136) (b := 68) (k := 8) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_68
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_389 : Imp [] 389 6 := transportCut sigma_1 (a := 389) (b := 329) (k := 6) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_329
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_771 : Imp [] 771 6 := transportCut sigma_2 (a := 771) (b := 305) (k := 6) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_305
def q_257 : List (ℕ × ℕ) := [(305, 6), (329, 6), (389, 6), (771, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_257 : Imp [] 257 8 :=
  imp_okE (e := (257,8)) (E := []) (Q := q_257) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_257, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_305
    · exact rect_329
    · exact rect_389
    · exact rect_771)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_280 : Imp [] 280 6 := transportCut sigma_1 (a := 280) (b := 276) (k := 6) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_276
def q_272 : List (ℕ × ℕ) := [(304, 7), (274, 6), (276, 6), (280, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_272 : Imp [] 272 8 :=
  imp_okE (e := (272,8)) (E := []) (Q := q_272) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_272, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact rect_304
    · exact rect_274
    · exact rect_276
    · exact rect_280)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_320 : Imp [] 320 8 := transportCut sigma_2 (a := 320) (b := 5) (k := 8) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_384 : Imp [] 384 8 := transportCut sigma_3 (a := 384) (b := 5) (k := 8) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_513 : Imp [] 513 8 := transportCut sigma_2 (a := 513) (b := 272) (k := 8) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_272
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_520 : Imp [] 520 8 := transportCut sigma_3 (a := 520) (b := 80) (k := 8) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_80
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_768 : Imp [] 768 8 := transportCut sigma_2 (a := 768) (b := 17) (k := 8) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_17
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_137 : Imp [] 137 7 := transportCut sigma_1 (a := 137) (b := 69) (k := 7) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_69
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_200 : Imp [] 200 7 := transportCut sigma_3 (a := 200) (b := 76) (k := 7) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_76
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_328 : Imp [] 328 7 := transportCut sigma_3 (a := 328) (b := 73) (k := 7) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_73
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_392 : Imp [] 392 7 := transportCut sigma_3 (a := 392) (b := 69) (k := 7) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_69
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_772 : Imp [] 772 7 := transportCut sigma_2 (a := 772) (b := 81) (k := 7) sigma_2_inputs (by decide +kernel) (by decide +kernel) rect_81
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_776 : Imp [] 776 7 := transportCut sigma_3 (a := 776) (b := 81) (k := 7) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_81
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_152 : Imp [] 152 6 := transportCut sigma_1 (a := 152) (b := 84) (k := 6) sigma_1_inputs (by decide +kernel) (by decide +kernel) rect_84
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_168 : Imp [] 168 6 := transportCut sigma_3 (a := 168) (b := 70) (k := 6) sigma_3_inputs (by decide +kernel) (by decide +kernel) rect_70
def q_0 : List (ℕ × ℕ) := [(1, 10), (2, 10), (4, 10), (8, 10), (32, 10), (64, 10), (128, 10), (256, 10), (16, 9), (512, 9), (33, 9), (65, 9), (129, 9), (258, 9), (260, 9), (264, 9), (5, 8), (9, 8), (17, 8), (36, 8), (40, 8), (48, 8), (66, 8), (68, 8), (72, 8), (80, 8), (130, 8), (132, 8), (136, 8), (144, 8), (257, 8), (272, 8), (320, 8), (384, 8), (513, 8), (514, 8), (516, 8), (520, 8), (768, 8), (37, 7), (41, 7), (49, 7), (69, 7), (73, 7), (74, 7), (76, 7), (81, 7), (104, 7), (112, 7), (133, 7), (134, 7), (137, 7), (140, 7), (145, 7), (164, 7), (176, 7), (196, 7), (200, 7), (304, 7), (322, 7), (324, 7), (328, 7), (386, 7), (388, 7), (392, 7), (515, 7), (518, 7), (522, 7), (770, 7), (772, 7), (776, 7), (34, 6), (70, 6), (84, 6), (100, 6), (138, 6), (152, 6), (168, 6), (274, 6), (276, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_0_0 : chk [] q_0 0 11 0 8965469807049911340518822901521553988738393159688348232557170247 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_0_1 : chk [] q_0 0 11 0 17362603110089385333960684019396054090985380690448929581020574136 1 = false := by decide +kernel
def m_0_0 : List (ℕ × ℕ) := [(8965469807049911340518822901521553988738393159688348232557170247, 0), (17362603110089385333960684019396054090985380690448929581020574136, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 0 p.1 p.2 = false := by
  refine ⟨m_0_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_0_0_0
  · exact chk_0_0_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_0 : component q_0 0 11 1 332306998946228968225951765070086144 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_1 : component q_0 0 11 1 332306998946228968225951765070086144 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_2 : component q_0 0 11 1 332306998946228968225951765070086144 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_3 : component q_0 0 11 1 332306998946228968225951765070086144 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_4 : component q_0 0 11 1 332306998946228968225951765070086144 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_5 : component q_0 0 11 1 332306998946228968225951765070086144 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_6 : component q_0 0 11 1 332306998946228968225951765070086144 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_7 : component q_0 0 11 1 332306998946228968225951765070086144 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0 : chk [] q_0 0 11 1 332306998946228968225951765070086144 0 = false := by
  apply components (n := 8) (by decide)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_0 : component q_0 0 11 1 4611686018427387904 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_1 : component q_0 0 11 1 4611686018427387904 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_2 : component q_0 0 11 1 4611686018427387904 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_3 : component q_0 0 11 1 4611686018427387904 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_4 : component q_0 0 11 1 4611686018427387904 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_5 : component q_0 0 11 1 4611686018427387904 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_6 : component q_0 0 11 1 4611686018427387904 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_7 : component q_0 0 11 1 4611686018427387904 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1 : chk [] q_0 0 11 1 4611686018427387904 0 = false := by
  apply components (n := 8) (by decide)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_0 : component q_0 0 11 1 256 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_1 : component q_0 0 11 1 256 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_2 : component q_0 0 11 1 256 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_3 : component q_0 0 11 1 256 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_4 : component q_0 0 11 1 256 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_5 : component q_0 0 11 1 256 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_6 : component q_0 0 11 1 256 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_7 : component q_0 0 11 1 256 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2 : chk [] q_0 0 11 1 256 0 = false := by
  apply components (n := 8) (by decide)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_0 : component q_0 0 11 1 6129982163463555433433388108601236734474956488734408704 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_1 : component q_0 0 11 1 6129982163463555433433388108601236734474956488734408704 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_2 : component q_0 0 11 1 6129982163463555433433388108601236734474956488734408704 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_3 : component q_0 0 11 1 6129982163463555433433388108601236734474956488734408704 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_4 : component q_0 0 11 1 6129982163463555433433388108601236734474956488734408704 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_5 : component q_0 0 11 1 6129982163463555433433388108601236734474956488734408704 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_6 : component q_0 0 11 1 6129982163463555433433388108601236734474956488734408704 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_7 : component q_0 0 11 1 6129982163463555433433388108601236734474956488734408704 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3 : chk [] q_0 0 11 1 6129982163463555433433388108601236734474956488734408704 0 = false := by
  apply components (n := 8) (by decide)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_0 : component q_0 0 11 1 75557863725914323419136 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_1 : component q_0 0 11 1 75557863725914323419136 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_2 : component q_0 0 11 1 75557863725914323419136 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_3 : component q_0 0 11 1 75557863725914323419136 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_4 : component q_0 0 11 1 75557863725914323419136 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_5 : component q_0 0 11 1 75557863725914323419136 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_6 : component q_0 0 11 1 75557863725914323419136 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_7 : component q_0 0 11 1 75557863725914323419136 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4 : chk [] q_0 0 11 1 75557863725914323419136 0 = false := by
  apply components (n := 8) (by decide)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_0 : component q_0 0 11 1 1048576 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_1 : component q_0 0 11 1 1048576 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_2 : component q_0 0 11 1 1048576 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_3 : component q_0 0 11 1 1048576 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_4 : component q_0 0 11 1 1048576 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_5 : component q_0 0 11 1 1048576 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_6 : component q_0 0 11 1 1048576 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_7 : component q_0 0 11 1 1048576 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5 : chk [] q_0 0 11 1 1048576 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_5_0
  · exact chk_0_1_5_1
  · exact chk_0_1_5_2
  · exact chk_0_1_5_3
  · exact chk_0_1_5_4
  · exact chk_0_1_5_5
  · exact chk_0_1_5_6
  · exact chk_0_1_5_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_0 : component q_0 0 11 1 411376139330301510538742295639337626245683966408394965837152256 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_1 : component q_0 0 11 1 411376139330301510538742295639337626245683966408394965837152256 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_2 : component q_0 0 11 1 411376139330301510538742295639337626245683966408394965837152256 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_3 : component q_0 0 11 1 411376139330301510538742295639337626245683966408394965837152256 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_4 : component q_0 0 11 1 411376139330301510538742295639337626245683966408394965837152256 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_5 : component q_0 0 11 1 411376139330301510538742295639337626245683966408394965837152256 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_6 : component q_0 0 11 1 411376139330301510538742295639337626245683966408394965837152256 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_7 : component q_0 0 11 1 411376139330301510538742295639337626245683966408394965837152256 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6 : chk [] q_0 0 11 1 411376139330301510538742295639337626245683966408394965837152256 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_6_0
  · exact chk_0_1_6_1
  · exact chk_0_1_6_2
  · exact chk_0_1_6_3
  · exact chk_0_1_6_4
  · exact chk_0_1_6_5
  · exact chk_0_1_6_6
  · exact chk_0_1_6_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_7_0 : component q_0 0 11 1 5316911983139663491615228241121378304 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_7_1 : component q_0 0 11 1 5316911983139663491615228241121378304 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_7_2 : component q_0 0 11 1 5316911983139663491615228241121378304 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_7_3 : component q_0 0 11 1 5316911983139663491615228241121378304 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_7_4 : component q_0 0 11 1 5316911983139663491615228241121378304 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_7_5 : component q_0 0 11 1 5316911983139663491615228241121378304 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_7_6 : component q_0 0 11 1 5316911983139663491615228241121378304 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_7_7 : component q_0 0 11 1 5316911983139663491615228241121378304 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_7 : chk [] q_0 0 11 1 5316911983139663491615228241121378304 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_7_0
  · exact chk_0_1_7_1
  · exact chk_0_1_7_2
  · exact chk_0_1_7_3
  · exact chk_0_1_7_4
  · exact chk_0_1_7_5
  · exact chk_0_1_7_6
  · exact chk_0_1_7_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_8_0 : component q_0 0 11 1 1496577676626844588240573268701473812127674924007424 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_8_1 : component q_0 0 11 1 1496577676626844588240573268701473812127674924007424 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_8_2 : component q_0 0 11 1 1496577676626844588240573268701473812127674924007424 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_8_3 : component q_0 0 11 1 1496577676626844588240573268701473812127674924007424 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_8_4 : component q_0 0 11 1 1496577676626844588240573268701473812127674924007424 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_8_5 : component q_0 0 11 1 1496577676626844588240573268701473812127674924007424 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_8_6 : component q_0 0 11 1 1496577676626844588240573268701473812127674924007424 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_8_7 : component q_0 0 11 1 1496577676626844588240573268701473812127674924007424 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_8 : chk [] q_0 0 11 1 1496577676626844588240573268701473812127674924007424 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_8_0
  · exact chk_0_1_8_1
  · exact chk_0_1_8_2
  · exact chk_0_1_8_3
  · exact chk_0_1_8_4
  · exact chk_0_1_8_5
  · exact chk_0_1_8_6
  · exact chk_0_1_8_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_9_0 : component q_0 0 11 1 383123885216472214589586756787577295904684780545900544 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_9_1 : component q_0 0 11 1 383123885216472214589586756787577295904684780545900544 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_9_2 : component q_0 0 11 1 383123885216472214589586756787577295904684780545900544 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_9_3 : component q_0 0 11 1 383123885216472214589586756787577295904684780545900544 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_9_4 : component q_0 0 11 1 383123885216472214589586756787577295904684780545900544 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_9_5 : component q_0 0 11 1 383123885216472214589586756787577295904684780545900544 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_9_6 : component q_0 0 11 1 383123885216472214589586756787577295904684780545900544 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_9_7 : component q_0 0 11 1 383123885216472214589586756787577295904684780545900544 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_9 : chk [] q_0 0 11 1 383123885216472214589586756787577295904684780545900544 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_9_0
  · exact chk_0_1_9_1
  · exact chk_0_1_9_2
  · exact chk_0_1_9_3
  · exact chk_0_1_9_4
  · exact chk_0_1_9_5
  · exact chk_0_1_9_6
  · exact chk_0_1_9_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_10_0 : component q_0 0 11 1 65536 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_10_1 : component q_0 0 11 1 65536 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_10_2 : component q_0 0 11 1 65536 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_10_3 : component q_0 0 11 1 65536 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_10_4 : component q_0 0 11 1 65536 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_10_5 : component q_0 0 11 1 65536 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_10_6 : component q_0 0 11 1 65536 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_10_7 : component q_0 0 11 1 65536 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_10 : chk [] q_0 0 11 1 65536 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_10_0
  · exact chk_0_1_10_1
  · exact chk_0_1_10_2
  · exact chk_0_1_10_3
  · exact chk_0_1_10_4
  · exact chk_0_1_10_5
  · exact chk_0_1_10_6
  · exact chk_0_1_10_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_11_0 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_11_1 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_11_2 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_11_3 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_11_4 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_11_5 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_11_6 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_11_7 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_11 : chk [] q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_11_0
  · exact chk_0_1_11_1
  · exact chk_0_1_11_2
  · exact chk_0_1_11_3
  · exact chk_0_1_11_4
  · exact chk_0_1_11_5
  · exact chk_0_1_11_6
  · exact chk_0_1_11_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_12_0 : component q_0 0 11 1 1329227995784915872903807060280344576 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_12_1 : component q_0 0 11 1 1329227995784915872903807060280344576 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_12_2 : component q_0 0 11 1 1329227995784915872903807060280344576 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_12_3 : component q_0 0 11 1 1329227995784915872903807060280344576 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_12_4 : component q_0 0 11 1 1329227995784915872903807060280344576 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_12_5 : component q_0 0 11 1 1329227995784915872903807060280344576 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_12_6 : component q_0 0 11 1 1329227995784915872903807060280344576 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_12_7 : component q_0 0 11 1 1329227995784915872903807060280344576 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_12 : chk [] q_0 0 11 1 1329227995784915872903807060280344576 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_12_0
  · exact chk_0_1_12_1
  · exact chk_0_1_12_2
  · exact chk_0_1_12_3
  · exact chk_0_1_12_4
  · exact chk_0_1_12_5
  · exact chk_0_1_12_6
  · exact chk_0_1_12_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_13_0 : component q_0 0 11 1 316912650057057350374175801344 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_13_1 : component q_0 0 11 1 316912650057057350374175801344 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_13_2 : component q_0 0 11 1 316912650057057350374175801344 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_13_3 : component q_0 0 11 1 316912650057057350374175801344 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_13_4 : component q_0 0 11 1 316912650057057350374175801344 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_13_5 : component q_0 0 11 1 316912650057057350374175801344 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_13_6 : component q_0 0 11 1 316912650057057350374175801344 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_13_7 : component q_0 0 11 1 316912650057057350374175801344 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_13 : chk [] q_0 0 11 1 316912650057057350374175801344 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_13_0
  · exact chk_0_1_13_1
  · exact chk_0_1_13_2
  · exact chk_0_1_13_3
  · exact chk_0_1_13_4
  · exact chk_0_1_13_5
  · exact chk_0_1_13_6
  · exact chk_0_1_13_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_14_0 : component q_0 0 11 1 6582018229284824168619876730229402019930943462534319453394436096 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_14_1 : component q_0 0 11 1 6582018229284824168619876730229402019930943462534319453394436096 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_14_2 : component q_0 0 11 1 6582018229284824168619876730229402019930943462534319453394436096 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_14_3 : component q_0 0 11 1 6582018229284824168619876730229402019930943462534319453394436096 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_14_4 : component q_0 0 11 1 6582018229284824168619876730229402019930943462534319453394436096 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_14_5 : component q_0 0 11 1 6582018229284824168619876730229402019930943462534319453394436096 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_14_6 : component q_0 0 11 1 6582018229284824168619876730229402019930943462534319453394436096 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_14_7 : component q_0 0 11 1 6582018229284824168619876730229402019930943462534319453394436096 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_14 : chk [] q_0 0 11 1 6582018229284824168619876730229402019930943462534319453394436096 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_14_0
  · exact chk_0_1_14_1
  · exact chk_0_1_14_2
  · exact chk_0_1_14_3
  · exact chk_0_1_14_4
  · exact chk_0_1_14_5
  · exact chk_0_1_14_6
  · exact chk_0_1_14_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_15_0 : component q_0 0 11 1 1152921504606846976 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_15_1 : component q_0 0 11 1 1152921504606846976 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_15_2 : component q_0 0 11 1 1152921504606846976 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_15_3 : component q_0 0 11 1 1152921504606846976 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_15_4 : component q_0 0 11 1 1152921504606846976 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_15_5 : component q_0 0 11 1 1152921504606846976 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_15_6 : component q_0 0 11 1 1152921504606846976 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_15_7 : component q_0 0 11 1 1152921504606846976 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_15 : chk [] q_0 0 11 1 1152921504606846976 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_15_0
  · exact chk_0_1_15_1
  · exact chk_0_1_15_2
  · exact chk_0_1_15_3
  · exact chk_0_1_15_4
  · exact chk_0_1_15_5
  · exact chk_0_1_15_6
  · exact chk_0_1_15_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_16_0 : component q_0 0 11 1 19807040628566084398385987584 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_16_1 : component q_0 0 11 1 19807040628566084398385987584 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_16_2 : component q_0 0 11 1 19807040628566084398385987584 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_16_3 : component q_0 0 11 1 19807040628566084398385987584 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_16_4 : component q_0 0 11 1 19807040628566084398385987584 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_16_5 : component q_0 0 11 1 19807040628566084398385987584 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_16_6 : component q_0 0 11 1 19807040628566084398385987584 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_16_7 : component q_0 0 11 1 19807040628566084398385987584 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_16 : chk [] q_0 0 11 1 19807040628566084398385987584 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_16_0
  · exact chk_0_1_16_1
  · exact chk_0_1_16_2
  · exact chk_0_1_16_3
  · exact chk_0_1_16_4
  · exact chk_0_1_16_5
  · exact chk_0_1_16_6
  · exact chk_0_1_16_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_17_0 : component q_0 0 11 1 1180591620717411303424 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_17_1 : component q_0 0 11 1 1180591620717411303424 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_17_2 : component q_0 0 11 1 1180591620717411303424 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_17_3 : component q_0 0 11 1 1180591620717411303424 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_17_4 : component q_0 0 11 1 1180591620717411303424 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_17_5 : component q_0 0 11 1 1180591620717411303424 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_17_6 : component q_0 0 11 1 1180591620717411303424 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_17_7 : component q_0 0 11 1 1180591620717411303424 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_17 : chk [] q_0 0 11 1 1180591620717411303424 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_17_0
  · exact chk_0_1_17_1
  · exact chk_0_1_17_2
  · exact chk_0_1_17_3
  · exact chk_0_1_17_4
  · exact chk_0_1_17_5
  · exact chk_0_1_17_6
  · exact chk_0_1_17_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_18_0 : component q_0 0 11 1 1461501637330902918203684832716283019655932542976 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_18_1 : component q_0 0 11 1 1461501637330902918203684832716283019655932542976 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_18_2 : component q_0 0 11 1 1461501637330902918203684832716283019655932542976 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_18_3 : component q_0 0 11 1 1461501637330902918203684832716283019655932542976 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_18_4 : component q_0 0 11 1 1461501637330902918203684832716283019655932542976 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_18_5 : component q_0 0 11 1 1461501637330902918203684832716283019655932542976 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_18_6 : component q_0 0 11 1 1461501637330902918203684832716283019655932542976 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_18_7 : component q_0 0 11 1 1461501637330902918203684832716283019655932542976 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_18 : chk [] q_0 0 11 1 1461501637330902918203684832716283019655932542976 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_18_0
  · exact chk_0_1_18_1
  · exact chk_0_1_18_2
  · exact chk_0_1_18_3
  · exact chk_0_1_18_4
  · exact chk_0_1_18_5
  · exact chk_0_1_18_6
  · exact chk_0_1_18_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_19_0 : component q_0 0 11 1 401734511064747568885490523085290650630550748445698208825344 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_19_1 : component q_0 0 11 1 401734511064747568885490523085290650630550748445698208825344 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_19_2 : component q_0 0 11 1 401734511064747568885490523085290650630550748445698208825344 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_19_3 : component q_0 0 11 1 401734511064747568885490523085290650630550748445698208825344 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_19_4 : component q_0 0 11 1 401734511064747568885490523085290650630550748445698208825344 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_19_5 : component q_0 0 11 1 401734511064747568885490523085290650630550748445698208825344 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_19_6 : component q_0 0 11 1 401734511064747568885490523085290650630550748445698208825344 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_19_7 : component q_0 0 11 1 401734511064747568885490523085290650630550748445698208825344 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_19 : chk [] q_0 0 11 1 401734511064747568885490523085290650630550748445698208825344 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_1_19_0
  · exact chk_0_1_19_1
  · exact chk_0_1_19_2
  · exact chk_0_1_19_3
  · exact chk_0_1_19_4
  · exact chk_0_1_19_5
  · exact chk_0_1_19_6
  · exact chk_0_1_19_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_20 : chk [] q_0 0 11 1 68719476736 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_21 : chk [] q_0 0 11 1 18014398509481984 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_22 : chk [] q_0 0 11 1 1099511627776 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_23 : chk [] q_0 0 11 1 89202980794122492566142873090593446023921664 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_24 : chk [] q_0 0 11 1 102844034832575377634685573909834406561420991602098741459288064 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_25 : chk [] q_0 0 11 1 6277101735386680763835789423207666416102355444464034512896 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_26 : chk [] q_0 0 11 1 22835963083295358096932575511191922182123945984 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_27 : chk [] q_0 0 11 1 23384026197294446691258957323460528314494920687616 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_28 : chk [] q_0 0 11 1 4 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_29 : chk [] q_0 0 11 1 92398940706138357180706518141568661281111507326378996018618400 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_30 : chk [] q_0 0 11 1 13369742135316280739078101967273421484450358049260024307150229643 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_31 : chk [] q_0 0 11 1 5769285419517803649542059806970933405249019811016118104940891728 0 = false := by decide +kernel
def m_0_1 : List (ℕ × ℕ) := [(332306998946228968225951765070086144, 0), (4611686018427387904, 0), (256, 0), (6129982163463555433433388108601236734474956488734408704, 0), (75557863725914323419136, 0), (1048576, 0), (411376139330301510538742295639337626245683966408394965837152256, 0), (5316911983139663491615228241121378304, 0), (1496577676626844588240573268701473812127674924007424, 0), (383123885216472214589586756787577295904684780545900544, 0), (65536, 0), (23945242826029513411849172299223580994042798784118784, 0), (1329227995784915872903807060280344576, 0), (316912650057057350374175801344, 0), (6582018229284824168619876730229402019930943462534319453394436096, 0), (1152921504606846976, 0), (19807040628566084398385987584, 0), (1180591620717411303424, 0), (1461501637330902918203684832716283019655932542976, 0), (401734511064747568885490523085290650630550748445698208825344, 0), (68719476736, 0), (18014398509481984, 0), (1099511627776, 0), (89202980794122492566142873090593446023921664, 0), (102844034832575377634685573909834406561420991602098741459288064, 0), (6277101735386680763835789423207666416102355444464034512896, 0), (22835963083295358096932575511191922182123945984, 0), (23384026197294446691258957323460528314494920687616, 0), (4, 0), (92398940706138357180706518141568661281111507326378996018618400, 0), (13369742135316280739078101967273421484450358049260024307150229643, 1), (5769285419517803649542059806970933405249019811016118104940891728, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 1 p.1 p.2 = false := by
  refine ⟨m_0_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_0 : component q_0 0 11 2 4611686018427387904 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_1 : component q_0 0 11 2 4611686018427387904 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_2 : component q_0 0 11 2 4611686018427387904 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_3 : component q_0 0 11 2 4611686018427387904 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_4 : component q_0 0 11 2 4611686018427387904 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_5 : component q_0 0 11 2 4611686018427387904 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_6 : component q_0 0 11 2 4611686018427387904 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0_7 : component q_0 0 11 2 4611686018427387904 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0 : chk [] q_0 0 11 2 4611686018427387904 0 = false := by
  apply components (n := 8) (by decide)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_0 : component q_0 0 11 2 332306998946228968225951765070086144 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_1 : component q_0 0 11 2 332306998946228968225951765070086144 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_2 : component q_0 0 11 2 332306998946228968225951765070086144 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_3 : component q_0 0 11 2 332306998946228968225951765070086144 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_4 : component q_0 0 11 2 332306998946228968225951765070086144 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_5 : component q_0 0 11 2 332306998946228968225951765070086144 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_6 : component q_0 0 11 2 332306998946228968225951765070086144 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1_7 : component q_0 0 11 2 332306998946228968225951765070086144 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1 : chk [] q_0 0 11 2 332306998946228968225951765070086144 0 = false := by
  apply components (n := 8) (by decide)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_2_0 : component q_0 0 11 2 256 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_2_1 : component q_0 0 11 2 256 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_2_2 : component q_0 0 11 2 256 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_2_3 : component q_0 0 11 2 256 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_2_4 : component q_0 0 11 2 256 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_2_5 : component q_0 0 11 2 256 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_2_6 : component q_0 0 11 2 256 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_2_7 : component q_0 0 11 2 256 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_2 : chk [] q_0 0 11 2 256 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_2_2_0
  · exact chk_0_2_2_1
  · exact chk_0_2_2_2
  · exact chk_0_2_2_3
  · exact chk_0_2_2_4
  · exact chk_0_2_2_5
  · exact chk_0_2_2_6
  · exact chk_0_2_2_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_3_0 : component q_0 0 11 2 75557863725914323419136 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_3_1 : component q_0 0 11 2 75557863725914323419136 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_3_2 : component q_0 0 11 2 75557863725914323419136 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_3_3 : component q_0 0 11 2 75557863725914323419136 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_3_4 : component q_0 0 11 2 75557863725914323419136 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_3_5 : component q_0 0 11 2 75557863725914323419136 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_3_6 : component q_0 0 11 2 75557863725914323419136 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_3_7 : component q_0 0 11 2 75557863725914323419136 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_3 : chk [] q_0 0 11 2 75557863725914323419136 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_2_3_0
  · exact chk_0_2_3_1
  · exact chk_0_2_3_2
  · exact chk_0_2_3_3
  · exact chk_0_2_3_4
  · exact chk_0_2_3_5
  · exact chk_0_2_3_6
  · exact chk_0_2_3_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_4_0 : component q_0 0 11 2 411376139330301510538742295639337626245683966408394965837152256 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_4_1 : component q_0 0 11 2 411376139330301510538742295639337626245683966408394965837152256 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_4_2 : component q_0 0 11 2 411376139330301510538742295639337626245683966408394965837152256 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_4_3 : component q_0 0 11 2 411376139330301510538742295639337626245683966408394965837152256 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_4_4 : component q_0 0 11 2 411376139330301510538742295639337626245683966408394965837152256 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_4_5 : component q_0 0 11 2 411376139330301510538742295639337626245683966408394965837152256 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_4_6 : component q_0 0 11 2 411376139330301510538742295639337626245683966408394965837152256 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_4_7 : component q_0 0 11 2 411376139330301510538742295639337626245683966408394965837152256 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_4 : chk [] q_0 0 11 2 411376139330301510538742295639337626245683966408394965837152256 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_2_4_0
  · exact chk_0_2_4_1
  · exact chk_0_2_4_2
  · exact chk_0_2_4_3
  · exact chk_0_2_4_4
  · exact chk_0_2_4_5
  · exact chk_0_2_4_6
  · exact chk_0_2_4_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_5_0 : component q_0 0 11 2 6129982163463555433433388108601236734474956488734408704 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_5_1 : component q_0 0 11 2 6129982163463555433433388108601236734474956488734408704 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_5_2 : component q_0 0 11 2 6129982163463555433433388108601236734474956488734408704 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_5_3 : component q_0 0 11 2 6129982163463555433433388108601236734474956488734408704 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_5_4 : component q_0 0 11 2 6129982163463555433433388108601236734474956488734408704 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_5_5 : component q_0 0 11 2 6129982163463555433433388108601236734474956488734408704 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_5_6 : component q_0 0 11 2 6129982163463555433433388108601236734474956488734408704 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_5_7 : component q_0 0 11 2 6129982163463555433433388108601236734474956488734408704 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_5 : chk [] q_0 0 11 2 6129982163463555433433388108601236734474956488734408704 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_2_5_0
  · exact chk_0_2_5_1
  · exact chk_0_2_5_2
  · exact chk_0_2_5_3
  · exact chk_0_2_5_4
  · exact chk_0_2_5_5
  · exact chk_0_2_5_6
  · exact chk_0_2_5_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_6_0 : component q_0 0 11 2 1048576 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_6_1 : component q_0 0 11 2 1048576 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_6_2 : component q_0 0 11 2 1048576 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_6_3 : component q_0 0 11 2 1048576 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_6_4 : component q_0 0 11 2 1048576 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_6_5 : component q_0 0 11 2 1048576 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_6_6 : component q_0 0 11 2 1048576 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_6_7 : component q_0 0 11 2 1048576 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_6 : chk [] q_0 0 11 2 1048576 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_2_6_0
  · exact chk_0_2_6_1
  · exact chk_0_2_6_2
  · exact chk_0_2_6_3
  · exact chk_0_2_6_4
  · exact chk_0_2_6_5
  · exact chk_0_2_6_6
  · exact chk_0_2_6_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_7 : chk [] q_0 0 11 2 1496577676626844588240573268701473812127674924007424 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_8 : chk [] q_0 0 11 2 1461501637330902918203684832716283019655932542976 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_9 : chk [] q_0 0 11 2 316912650057057350374175801344 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_10 : chk [] q_0 0 11 2 1152921504606846976 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_11 : chk [] q_0 0 11 2 383123885216472214589586756787577295904684780545900544 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_12 : chk [] q_0 0 11 2 5316911983139663491615228241121378304 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_13 : chk [] q_0 0 11 2 6582018229284824168619876730229402019930943462534319453394436096 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_14 : chk [] q_0 0 11 2 19807040628566084398385987584 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_15 : chk [] q_0 0 11 2 365375409332725729550921208179070754913983135744 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_16 : chk [] q_0 0 11 2 65536 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_17 : chk [] q_0 0 11 2 23945242826029513411849172299223580994042798784118784 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_18 : chk [] q_0 0 11 2 730750818665451459101842416358141509827966271488 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_19 : chk [] q_0 0 11 2 401734511064747568885490523085290650630550748445698208825344 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_20 : chk [] q_0 0 11 2 1329227995784915872903807060280344576 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_21 : chk [] q_0 0 11 2 68719476736 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_22 : chk [] q_0 0 11 2 22835963083295358096932575511191922182123945984 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_23 : chk [] q_0 0 11 2 1099511627776 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_24 : chk [] q_0 0 11 2 18014398509481984 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_25 : chk [] q_0 0 11 2 182687704666362864775460604089535377456991567872 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_26 : chk [] q_0 0 11 2 102844034832575377634685573909834406561420991602098741459288064 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_27 : chk [] q_0 0 11 2 89202980794122492566142873090593446023921664 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_28 : chk [] q_0 0 11 2 1180591620717411303424 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_29 : chk [] q_0 0 11 2 6277101735386680763835789423207666416102355444464034512896 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_30 : chk [] q_0 0 11 2 7120443214928481091730 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_31 : chk [] q_0 0 11 2 205905428165131646607303835629309324186357683324995873292681224 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_32 : chk [] q_0 0 11 2 1664838423081307056128467614014515334033501423587871684160389188 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_33 : chk [] q_0 0 11 2 13241998308088889834386874143206522274870529412484871131543111712 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_34 : chk [] q_0 0 11 2 827673627572586566856449501098462063555670876276109746181805569 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_35 : chk [] q_0 0 11 2 3291010708632329747034037828343752385067517685266130340430372864 0 = false := by decide +kernel
def m_0_2 : List (ℕ × ℕ) := [(4611686018427387904, 0), (332306998946228968225951765070086144, 0), (256, 0), (75557863725914323419136, 0), (411376139330301510538742295639337626245683966408394965837152256, 0), (6129982163463555433433388108601236734474956488734408704, 0), (1048576, 0), (1496577676626844588240573268701473812127674924007424, 0), (1461501637330902918203684832716283019655932542976, 0), (316912650057057350374175801344, 0), (1152921504606846976, 0), (383123885216472214589586756787577295904684780545900544, 0), (5316911983139663491615228241121378304, 0), (6582018229284824168619876730229402019930943462534319453394436096, 0), (19807040628566084398385987584, 0), (365375409332725729550921208179070754913983135744, 0), (65536, 0), (23945242826029513411849172299223580994042798784118784, 0), (730750818665451459101842416358141509827966271488, 0), (401734511064747568885490523085290650630550748445698208825344, 0), (1329227995784915872903807060280344576, 0), (68719476736, 0), (22835963083295358096932575511191922182123945984, 0), (1099511627776, 0), (18014398509481984, 0), (182687704666362864775460604089535377456991567872, 0), (102844034832575377634685573909834406561420991602098741459288064, 0), (89202980794122492566142873090593446023921664, 0), (1180591620717411303424, 0), (6277101735386680763835789423207666416102355444464034512896, 0), (7120443214928481091730, 1), (205905428165131646607303835629309324186357683324995873292681224, 0), (1664838423081307056128467614014515334033501423587871684160389188, 0), (13241998308088889834386874143206522274870529412484871131543111712, 0), (827673627572586566856449501098462063555670876276109746181805569, 0), (3291010708632329747034037828343752385067517685266130340430372864, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 2 p.1 p.2 = false := by
  refine ⟨m_0_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact chk_0_2_10
  · exact chk_0_2_11
  · exact chk_0_2_12
  · exact chk_0_2_13
  · exact chk_0_2_14
  · exact chk_0_2_15
  · exact chk_0_2_16
  · exact chk_0_2_17
  · exact chk_0_2_18
  · exact chk_0_2_19
  · exact chk_0_2_20
  · exact chk_0_2_21
  · exact chk_0_2_22
  · exact chk_0_2_23
  · exact chk_0_2_24
  · exact chk_0_2_25
  · exact chk_0_2_26
  · exact chk_0_2_27
  · exact chk_0_2_28
  · exact chk_0_2_29
  · exact chk_0_2_30
  · exact chk_0_2_31
  · exact chk_0_2_32
  · exact chk_0_2_33
  · exact chk_0_2_34
  · exact chk_0_2_35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_0_0 : component q_0 0 11 3 4611686018427387904 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_0_1 : component q_0 0 11 3 4611686018427387904 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_0_2 : component q_0 0 11 3 4611686018427387904 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_0_3 : component q_0 0 11 3 4611686018427387904 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_0_4 : component q_0 0 11 3 4611686018427387904 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_0_5 : component q_0 0 11 3 4611686018427387904 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_0_6 : component q_0 0 11 3 4611686018427387904 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_0_7 : component q_0 0 11 3 4611686018427387904 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_0 : chk [] q_0 0 11 3 4611686018427387904 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_3_0_0
  · exact chk_0_3_0_1
  · exact chk_0_3_0_2
  · exact chk_0_3_0_3
  · exact chk_0_3_0_4
  · exact chk_0_3_0_5
  · exact chk_0_3_0_6
  · exact chk_0_3_0_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_1_0 : component q_0 0 11 3 332306998946228968225951765070086144 0 8 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_1_1 : component q_0 0 11 3 332306998946228968225951765070086144 0 8 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_1_2 : component q_0 0 11 3 332306998946228968225951765070086144 0 8 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_1_3 : component q_0 0 11 3 332306998946228968225951765070086144 0 8 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_1_4 : component q_0 0 11 3 332306998946228968225951765070086144 0 8 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_1_5 : component q_0 0 11 3 332306998946228968225951765070086144 0 8 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_1_6 : component q_0 0 11 3 332306998946228968225951765070086144 0 8 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_1_7 : component q_0 0 11 3 332306998946228968225951765070086144 0 8 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_1 : chk [] q_0 0 11 3 332306998946228968225951765070086144 0 = false := by
  apply components (n := 8) (by decide)
  intro i hi
  interval_cases i
  · exact chk_0_3_1_0
  · exact chk_0_3_1_1
  · exact chk_0_3_1_2
  · exact chk_0_3_1_3
  · exact chk_0_3_1_4
  · exact chk_0_3_1_5
  · exact chk_0_3_1_6
  · exact chk_0_3_1_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_2 : chk [] q_0 0 11 3 359963734109170110565635787754745323233437128594385466692769794 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_3 : chk [] q_0 0 11 3 25924479207846150254166057114344685329128597623701297896177952 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_4 : chk [] q_0 0 11 3 2478804340753222544489650842102388625862666830913183228936848384 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_5 : chk [] q_0 0 11 3 411777878438906648696897388513110889915437395208002169854754816 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_6 : chk [] q_0 0 11 3 6583650276508260248532965083975976658277881111099210745618899525 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_7 : chk [] q_0 0 11 3 16455046357888700056545935775974480724363332640351684126304239768 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_8 : chk [] q_0 0 11 3 12905850233190915394255985150254173795661173509472994776580096 0 = false := by decide +kernel
def m_0_3 : List (ℕ × ℕ) := [(4611686018427387904, 0), (332306998946228968225951765070086144, 0), (359963734109170110565635787754745323233437128594385466692769794, 0), (25924479207846150254166057114344685329128597623701297896177952, 0), (2478804340753222544489650842102388625862666830913183228936848384, 0), (411777878438906648696897388513110889915437395208002169854754816, 0), (6583650276508260248532965083975976658277881111099210745618899525, 1), (16455046357888700056545935775974480724363332640351684126304239768, 0), (12905850233190915394255985150254173795661173509472994776580096, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 3 p.1 p.2 = false := by
  refine ⟨m_0_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk_0_3_0
  · exact chk_0_3_1
  · exact chk_0_3_2
  · exact chk_0_3_3
  · exact chk_0_3_4
  · exact chk_0_3_5
  · exact chk_0_3_6
  · exact chk_0_3_7
  · exact chk_0_3_8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_4_0 : chk [] q_0 0 11 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_0_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_0_5_0 : chk [] q_0 0 11 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_0_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_0_6_0 : chk [] q_0 0 11 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_0_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_0_7_0 : chk [] q_0 0 11 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_0_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_0_8_0 : chk [] q_0 0 11 8 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_0_8 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_0_9_0 : chk [] q_0 0 11 9 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_0_9 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_0_10_0 : chk [] q_0 0 11 10 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_0_10 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
lemma chk_0_11_0 : chk [] q_0 0 11 11 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_0_11 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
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
  apply imp_of (Q := q_0) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_0, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_1
    · exact rect_2
    · exact rect_4
    · exact rect_8
    · exact rect_32
    · exact rect_64
    · exact rect_128
    · exact rect_256
    · exact rect_16
    · exact rect_512
    · exact rect_33
    · exact rect_65
    · exact rect_129
    · exact rect_258
    · exact rect_260
    · exact rect_264
    · exact rect_5
    · exact rect_9
    · exact rect_17
    · exact rect_36
    · exact rect_40
    · exact rect_48
    · exact rect_66
    · exact rect_68
    · exact rect_72
    · exact rect_80
    · exact rect_130
    · exact rect_132
    · exact rect_136
    · exact rect_144
    · exact rect_257
    · exact rect_272
    · exact rect_320
    · exact rect_384
    · exact rect_513
    · exact rect_514
    · exact rect_516
    · exact rect_520
    · exact rect_768
    · exact rect_37
    · exact rect_41
    · exact rect_49
    · exact rect_69
    · exact rect_73
    · exact rect_74
    · exact rect_76
    · exact rect_81
    · exact rect_104
    · exact rect_112
    · exact rect_133
    · exact rect_134
    · exact rect_137
    · exact rect_140
    · exact rect_145
    · exact rect_164
    · exact rect_176
    · exact rect_196
    · exact rect_200
    · exact rect_304
    · exact rect_322
    · exact rect_324
    · exact rect_328
    · exact rect_386
    · exact rect_388
    · exact rect_392
    · exact rect_515
    · exact rect_518
    · exact rect_522
    · exact rect_770
    · exact rect_772
    · exact rect_776
    · exact rect_34
    · exact rect_70
    · exact rect_84
    · exact rect_100
    · exact rect_138
    · exact rect_152
    · exact rect_168
    · exact rect_274
    · exact rect_276)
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
lemma upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776737 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [17]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [12, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
lemma lower (D : PEqualNP.CircuitLowerBounds.Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo D) (right : PEqualNP.Represents.Represents answer D) : 12 ≤ D.size := by
  by_contra! h
  exact rect_0 D.size h (onRows D fan right)
end PEqualNP.Outside.V_meta_123999__k12_aux

theorem PEqualNP.Outside.V_meta_123999__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776737 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776737 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_123999__k12_aux.upper, fun C hF _ h => PEqualNP.Outside.V_meta_123999__k12_aux.lower C hF h⟩
