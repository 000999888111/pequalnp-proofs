import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60029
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
lemma Live.toZ0 {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
inductive Canon (key : ℕ → ℕ) (m T : ℕ) : (ℕ → ℕ) → ℕ → ℕ → ℕ → Finset ℕ → Prop
  | stop {R : ℕ → ℕ} {ls k t : ℕ} {S : Finset ℕ} : S.card ≤ 1 → Live Z0 m T k t S → Canon key m T R ls k t S
  | bi {R : ℕ → ℕ} {ls k t : ℕ} {d : Bool} {a b : ℕ} {S S1 : Finset ℕ} :
      Bi R d a b S S1 → (ls = 0 ∨ key a = ls ∨ key b = ls ∨ ls < key (op d a b)) →
      Canon key m T R (key (op d a b)) k t S1 → Canon key m T R ls (k + 1) t S
  | un1 {R : ℕ → ℕ} {ls k t a c : ℕ} {d : Bool} {S S1 S2 : Finset ℕ} :
      Un m a S S1 → Bi R d (a ^^^ m) c S1 S2 →
      Canon key m T (if t = 0 then (fun x => if x ∈ S then 1 else 0) else R) 0 k t S2 →
      Canon key m T R ls (k + 2) (t + 1) S
  | un2 {R : ℕ → ℕ} {ls k t a a' : ℕ} {d : Bool} {S S1 S2 S3 : Finset ℕ} :
      Un m a S S1 → a' ≠ a ^^^ m → Un m a' S1 S2 → Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 →
      Canon key m T R 0 k t S3 → Canon key m T R ls (k + 3) (t + 2) S
lemma Canon.live {key : ℕ → ℕ} {m T : ℕ} {R : ℕ → ℕ} {ls k t : ℕ} {S : Finset ℕ} (hc : Canon key m T R ls k t S) :
    Live Z0 m T k t S := by
  induction hc with
  | stop _ hl => exact hl
  | bi hb _ _ ih =>
    obtain ⟨hab, U, rfl, rfl, _⟩ := hb
    exact .bi hab (al0 _ _ _) ih
  | un1 hu hb _ ih =>
    obtain ⟨U, rfl, rfl⟩ := hu
    obtain ⟨hab, U2, e1, rfl, _⟩ := hb
    exact .un (by rw [e1]; exact .bi hab (al0 _ _ _) ih)
  | un2 hu _ hu' hb _ ih =>
    obtain ⟨U, rfl, rfl⟩ := hu
    obtain ⟨U1, e1, rfl⟩ := hu'
    obtain ⟨hab, U2, e2, rfl, _⟩ := hb
    exact .un (by rw [e1]; exact .un (by rw [e2]; exact .bi hab (al0 _ _ _) ih))
lemma live_swap {R : ℕ → ℕ} {m T k t : ℕ} {d1 d2 : Bool} {a b c e : ℕ} {S S1 S2 : Finset ℕ}
    (hb1 : Bi R d1 a b S S1) (hb2 : Bi R d2 c e S1 S2) (hl : Live R m T k t S2)
    (hm : ∀ q < k + 2, ¬ Sol Z0 m T q (C m S))
    (hc : c ≠ op d1 a b) (he : e ≠ op d1 a b) :
    ∃ S1', Bi R d2 c e S S1' ∧ Bi R d1 a b S1' S2 := by
  obtain ⟨hab, U1, rfl, rfl, hal1⟩ := hb1
  obtain ⟨hce, U2, e1, rfl, hal2⟩ := hb2
  have hfr1 : op d1 a b ∉ insert a (insert b U1) := fun h =>
    (Bi.fresh (⟨hab, U1, rfl, rfl, hal1⟩ : Bi R d1 a b _ _) (Bi.live ⟨hce, U2, e1, rfl, hal2⟩ hl) hm) (sub_C _ _ (by simpa using h))
  have ho1U1 : op d1 a b ∉ U1 := fun h => hfr1 (by simp [h])
  have ho1S1 : op d1 a b ∈ insert c (insert e U2) := by rw [← e1]; simp
  have ho1U2 : op d1 a b ∈ U2 := by
    simp only [Finset.mem_insert] at ho1S1
    rcases ho1S1 with h | h | h
    · exact absurd h.symm hc
    · exact absurd h.symm he
    · exact h
  set U := U2.erase (op d1 a b) with hU
  have hU2 : U2 = insert (op d1 a b) U := (Finset.insert_erase ho1U2).symm
  have ho1U : op d1 a b ∉ U := Finset.notMem_erase _ _
  have hU1_eq : U1 = insert c (insert e U) := by
    have h1 : (insert (op d1 a b) U1).erase (op d1 a b) = (insert c (insert e U2)).erase (op d1 a b) := congrArg (·.erase (op d1 a b)) e1
    rw [Finset.erase_insert ho1U1, hU2] at h1
    rw [h1]; ext x; simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | hx⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
      · exact Or.inr (Or.inr hx)
    · rintro (rfl | rfl | hx)
      · exact ⟨hc, Or.inl rfl⟩
      · exact ⟨he, Or.inr (Or.inl rfl)⟩
      · exact ⟨fun h => ho1U (h ▸ hx), Or.inr (Or.inr (Or.inr hx))⟩
  refine ⟨insert (op d2 c e) (insert a (insert b U)), ⟨hce, insert a (insert b U), ?_, rfl, hal2⟩,
    ⟨hab, insert (op d2 c e) U, ?_, ?_, hal1⟩⟩
  · rw [hU1_eq]; ext x; simp only [Finset.mem_insert]; tauto
  · ext x; simp only [Finset.mem_insert]; tauto
  · rw [hU2]; ext x; simp only [Finset.mem_insert]; tauto
lemma live_skip_pre0 {R : ℕ → ℕ} (S0 : Finset ℕ) {m T : ℕ} :
    ∀ {k : ℕ} {U : Finset ℕ}, Live R m T k 0 U → (∀ q < k, ¬ Sol Z0 m T q (C m U)) →
    Live (fun x => if x ∈ S0 then 1 else 0) m T k 0 U ∨
    ∃ (d : Bool) (x y : ℕ), x ∈ S0 ∧ y ∈ S0 ∧ x ≠ y ∧ Al R d x y ∧
      ∃ k' < k, ∃ U' : Finset ℕ, U' ⊆ insert (op d x y) U ∧
        (k' + 1 = k → ∀ z ∈ U, z = x ∨ z = y ∨ z ∈ U') ∧ Live R m T k' 0 U' := by
  intro k U hl
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro _; exact Or.inl .stop
  | un => omega
  | @bi k t d0 a0 b0 U hab0 hal0 hl ih =>
    subst ht
    intro hm
    have hb0 : Bi R d0 a0 b0 (insert a0 (insert b0 U)) (insert (op d0 a0 b0) U) := ⟨hab0, U, rfl, rfl, hal0⟩
    have hf0 : op d0 a0 b0 ∉ U := fun h => hb0.fresh hl hm (sub_C _ _ (by simp [h]))
    by_cases hpre : a0 ∈ S0 ∧ b0 ∈ S0
    · right
      refine ⟨d0, a0, b0, hpre.1, hpre.2, hab0, hal0, k, by omega, insert (op d0 a0 b0) U, ?_, ?_, hl⟩
      · intro z hz; simp only [Finset.mem_insert] at hz ⊢
        rcases hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr hz))
      · intro _ z hz; simp only [Finset.mem_insert] at hz ⊢
        rcases hz with rfl | rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr hz))
    · have hal' : Al (fun x => if x ∈ S0 then 1 else 0) d0 a0 b0 := by
        unfold Al; by_cases ha : a0 ∈ S0
        · right; simp [show b0 ∉ S0 from fun hb => hpre ⟨ha, hb⟩]
        · left; simp [ha]
      rcases ih rfl (hb0.min hl hm).2 with h | ⟨d, x, y, hx, hy, hxy, hal, k', hk', U', hsub, hcov, hl'⟩
      · exact Or.inl (.bi hab0 hal' h)
      · right
        refine ⟨d, x, y, hx, hy, hxy, hal, ?_⟩
        by_cases hg : op d0 a0 b0 ∈ U'
        · refine ⟨k' + 1, by omega, insert a0 (insert b0 (U'.erase (op d0 a0 b0))), ?_, ?_, .bi hab0 hal0 (by rwa [Finset.insert_erase hg])⟩
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_erase] at hz ⊢
            rcases hz with rfl | rfl | ⟨hne, hz'⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · have := hsub hz'; simp only [Finset.mem_insert] at this
              rcases this with rfl | rfl | hz2
              · exact Or.inl rfl
              · exact absurd rfl hne
              · exact Or.inr (Or.inr (Or.inr hz2))
          · intro heq z hz
            simp only [Finset.mem_insert] at hz
            rcases hz with rfl | rfl | hz
            · exact Or.inr (Or.inr (by simp))
            · exact Or.inr (Or.inr (by simp))
            · rcases hcov (by omega) z (by simp [hz]) with rfl | rfl | hzu
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · have hne : z ≠ op d0 a0 b0 := fun e => hf0 (e ▸ hz)
                exact Or.inr (Or.inr (by simp [hne, hzu]))
        · refine ⟨k', by omega, U', ?_, fun heq => by omega, hl'⟩
          intro z hz
          have := hsub hz; simp only [Finset.mem_insert] at this ⊢
          rcases this with rfl | rfl | hz2
          · exact Or.inl rfl
          · exact absurd hz hg
          · exact Or.inr (Or.inr (Or.inr hz2))
lemma min_no_bi_post_not {R : ℕ → ℕ} {m T k0 a c : ℕ} {d : Bool} {S S1 S2 : Finset ℕ}
    (hm : ∀ q < k0 + 2, ¬ Sol Z0 m T q (C m S))
    (hnoBi : ∀ d' x y S1', Bi R d' x y S S1' → ¬ Live R m T (k0 + 1) 1 S1')
    (hu : Un m a S S1) (hb : Bi R d (a ^^^ m) c S1 S2) (hl : Live R m T k0 0 S2) :
    Live (fun x => if x ∈ S then 1 else 0) m T k0 0 S2 := by
  have hm1 := hu.min (hb.live hl) hm
  have hm2 := hb.min hl hm1.2
  rcases live_skip_pre0 S hl hm2.2 with hok | ⟨d2, x, y, hx, hy, hxy, hal2, k', hk', U', hsub, hcov, hl'⟩
  · exact hok
  · exfalso
    have hfrU : a ^^^ m ∉ S := fun h => hu.fresh (hb.live hl) hm (sub_C _ _ (by simpa using h))
    have hfrB : op d (a ^^^ m) c ∉ S1 := fun h => hb.fresh hl hm1.2 (sub_C _ _ (by simpa using h))
    obtain ⟨U0, rfl, rfl⟩ := hu
    obtain ⟨hab, U1, e1, rfl, hal1⟩ := hb
    have hfrU0 : a ^^^ m ∉ U0 := fun h => hfrU (by simp [h])
    have hfrB1 : op d (a ^^^ m) c ∉ U1 := fun h => hfrB (by rw [e1]; simp [h])
    have hstep1 : ∃ k1 ≤ k0, ∃ U1' : Finset ℕ, Live R m T k1 0 U1' ∧
        U1' ⊆ insert (op d2 x y) (insert (a ^^^ m) U0) ∧
        (k1 = k0 → ∀ z ∈ insert (a ^^^ m) U0, z = x ∨ z = y ∨ z ∈ U1') := by
      by_cases hg : op d (a ^^^ m) c ∈ U'
      · refine ⟨k' + 1, by omega, insert (a ^^^ m) (insert c (U'.erase (op d (a ^^^ m) c))),
          .bi hab hal1 (by rwa [Finset.insert_erase hg]), ?_, ?_⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_erase] at hz ⊢
          rcases hz with rfl | hzc | ⟨hne, hz'⟩
          · exact Or.inr (Or.inl rfl)
          · rw [hzc]; have hcS1 : c ∈ insert (a ^^^ m) U0 := by rw [e1]; simp
            simp only [Finset.mem_insert] at hcS1; exact Or.inr hcS1
          · have := hsub hz'; simp only [Finset.mem_insert] at this
            rcases this with rfl | rfl | hz2
            · exact Or.inl rfl
            · exact absurd rfl hne
            · have hzS1 : z ∈ insert (a ^^^ m) U0 := by rw [e1]; simp [hz2]
              simp only [Finset.mem_insert] at hzS1; exact Or.inr hzS1
        · intro heq z hz
          rw [e1] at hz; simp only [Finset.mem_insert] at hz
          rcases hz with rfl | rfl | hz
          · exact Or.inr (Or.inr (by simp))
          · exact Or.inr (Or.inr (by simp))
          · rcases hcov heq z (by simp [hz]) with rfl | rfl | hzu
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · have hne : z ≠ op d (a ^^^ m) c := fun e => hfrB1 (e ▸ hz)
              exact Or.inr (Or.inr (by simp [hne, hzu]))
      · refine ⟨k', by omega, U', hl', ?_, fun heq => by omega⟩
        intro z hz
        have := hsub hz; simp only [Finset.mem_insert] at this ⊢
        rcases this with rfl | rfl | hz2
        · exact Or.inl rfl
        · exact absurd hz hg
        · have hzS1 : z ∈ insert (a ^^^ m) U0 := by rw [e1]; simp [hz2]
          simp only [Finset.mem_insert] at hzS1; exact Or.inr hzS1
    obtain ⟨k1, hk1, U1', hl1, hsub1, hcov1⟩ := hstep1
    by_cases hg1 : a ^^^ m ∈ U1'
    · set U2' := insert a (U1'.erase (a ^^^ m))
      have hl2 : Live R m T (k1 + 1) 1 U2' := .un (by rwa [Finset.insert_erase hg1])
      have hsub2 : U2' ⊆ insert (op d2 x y) (insert a U0) := by
        intro z hz; simp only [U2', Finset.mem_insert, Finset.mem_erase] at hz ⊢
        rcases hz with rfl | ⟨hne, hz'⟩
        · exact Or.inr (Or.inl rfl)
        · have := hsub1 hz'; simp only [Finset.mem_insert] at this
          rcases this with rfl | rfl | hz2
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr (Or.inr hz2)
      by_cases hlt : k1 < k0
      · refine hm (k1 + 2) (by omega) (.bi (d := d2) (a := x) (b := y) (sub_C _ _ hx) (sub_C _ _ hy) (al0 _ _ _) (hl2.sol.mono le_rfl ?_))
        intro z hz; have := hsub2 hz; simp only [Finset.mem_insert] at this
        rcases this with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (Finset.mem_insert.2 hz'))
      · have heq : k1 = k0 := by omega
        by_cases hg2 : op d2 x y ∈ U2'
        · set W0 := U2'.erase (op d2 x y)
          have hno_in : op d2 x y ∉ insert a U0 := fun hmem =>
            hm (k1 + 1) (by omega) (hl2.sol.mono le_rfl fun w hw => by
              have := hsub2 hw; simp only [Finset.mem_insert] at this
              rcases this with rfl | hw'
              · exact sub_C _ _ hmem
              · exact sub_C _ _ (Finset.mem_insert.2 hw'))
          have hS_eq : insert a U0 = insert x (insert y W0) := by
            ext z; constructor
            · intro hz; simp only [Finset.mem_insert] at hz ⊢
              rcases hz with hza | hz0
              · rw [hza]; have hne : a ≠ op d2 x y := fun e => hno_in (e ▸ by simp)
                exact Or.inr (Or.inr (by simp [W0, U2', hne]))
              · rcases hcov1 heq z (by simp [hz0]) with rfl | rfl | hzu
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · have hne1 : z ≠ a ^^^ m := fun e => hfrU0 (e ▸ hz0)
                  have hne2 : z ≠ op d2 x y := fun e => hno_in (e ▸ by simp [hz0])
                  exact Or.inr (Or.inr (by simp [W0, U2', hne1, hne2, hzu]))
            · intro hz; simp only [Finset.mem_insert, W0, Finset.mem_erase] at hz
              rcases hz with rfl | rfl | ⟨hne, hzu⟩
              · exact hx
              · exact hy
              · have := hsub2 hzu; simp only [Finset.mem_insert] at this
                exact Finset.mem_insert.2 (this.resolve_left hne)
          have hbi : Bi R d2 x y (insert a U0) U2' := ⟨hxy, W0, hS_eq, (Finset.insert_erase hg2).symm, hal2⟩
          exact hnoBi d2 x y U2' hbi (by rwa [show k0 + 1 = k1 + 1 by omega])
        · refine hm (k1 + 1) (by omega) (hl2.sol.mono le_rfl ?_)
          intro z hz; have := hsub2 hz; simp only [Finset.mem_insert] at this
          exact sub_C _ _ (Finset.mem_insert.2 (this.resolve_left fun e => hg2 (e ▸ hz)))
    · refine hm (k1 + 1) (by omega) (.bi (d := d2) (a := x) (b := y) (sub_C _ _ hx) (sub_C _ _ hy) (al0 _ _ _) (hl1.sol.mono le_rfl ?_))
      intro z hz; have := hsub1 hz; simp only [Finset.mem_insert] at this
      rcases this with rfl | rfl | hz2
      · exact Or.inl rfl
      · exact absurd hz hg1
      · exact Or.inr (sub_C _ _ (by simp [hz2]))
def OK_ls (key : ℕ → ℕ) (R : ℕ → ℕ) (m T ls k t : ℕ) (S : Finset ℕ) : Prop :=
  ∀ k0 d a b S1, k = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → (ls = 0 ∨ key a = ls ∨ key b = ls ∨ ls < key (op d a b))
lemma ok_ls0 (key : ℕ → ℕ) (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : OK_ls key R m T 0 k t S :=
  fun _ _ _ _ _ _ _ _ => Or.inl rfl
lemma min_to_canon {key : ℕ → ℕ} {Clo : ℕ → Prop} {m T : ℕ}
    (hCloOp : ∀ d a b, Clo a → Clo b → Clo (op d a b))
    (hCloUn : ∀ a, Clo a → Clo (a ^^^ m))
    (hKeyInj : ∀ a b, Clo a → Clo b → key a = key b → a = b) :
    ∀ (k : ℕ) (R : ℕ → ℕ) (ls t : ℕ) (S : Finset ℕ),
    (∀ x ∈ S, Clo x) → Min R m T k t S → OK_ls key R m T ls k t S → Canon key m T R ls k t S := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro R ls t S hClo hm hok
    have hCloBi : ∀ {R' d a b S S1}, (∀ x ∈ S, Clo x) → Bi R' d a b S S1 → ∀ x ∈ S1, Clo x := by
      intro R' d a b S S1 hC hb x hx
      have hs := hb.sub.2.2 hx; simp only [Finset.mem_insert] at hs
      rcases hs with rfl | hx'
      · exact hCloOp d a b (hC a hb.sub.1) (hC b hb.sub.2.1)
      · exact hC x hx'
    have hCloU : ∀ {a S S1}, (∀ x ∈ S, Clo x) → Un m a S S1 → ∀ x ∈ S1, Clo x := by
      intro a S S1 hC hu x hx
      have hs := hu.sub.2 hx; simp only [Finset.mem_insert] at hs
      rcases hs with rfl | hx'
      · exact hCloUn a (hC a hu.sub.1)
      · exact hC x hx'
    by_cases hcard : 2 ≤ S.card
    · classical
      by_cases hEx : ∃ o, ∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1 ∧ key (op d a b) = o
      · obtain ⟨k0, d, a, b, S1, rfl, hb, hl1, ho0⟩ := Nat.find_spec hEx
        have hpor := hok k0 d a b S1 rfl hb hl1
        have hClo1 := hCloBi hClo hb
        have hok1 : OK_ls key R m T (key (op d a b)) k0 t S1 := by
          intro k1 d2 c e S2 hk0 hb2 hl2
          by_cases hc : c = op d a b
          · exact Or.inr (Or.inl (by rw [hc]))
          · by_cases he : e = op d a b
            · exact Or.inr (Or.inr (Or.inl (by rw [he])))
            · subst hk0
              obtain ⟨S1', hb2', hb1'⟩ := live_swap hb hb2 hl2 hm.2 hc he
              have hle : key (op d a b) ≤ key (op d2 c e) := by
                rw [ho0]
                exact Nat.find_min' hEx ⟨k1 + 1, d2, c, e, S1', rfl, hb2', hb1'.live hl2, rfl⟩
              have hne : key (op d2 c e) ≠ key (op d a b) := by
                intro heq
                have hce : op d2 c e = op d a b := hKeyInj _ _ (hCloOp d2 c e (hClo1 c hb2.sub.1) (hClo1 e hb2.sub.2.1))
                  (hCloOp d a b (hClo a hb.sub.1) (hClo b hb.sub.2.1)) heq
                have hmem : op d a b ∈ S1 := by obtain ⟨_, U, _, rfl, _⟩ := hb; simp
                exact hb2.fresh hl2 (hb.min (hb2.live hl2) hm.2).2 (hce ▸ sub_C _ _ hmem)
              exact Or.inr (Or.inr (Or.inr (by omega)))
        exact .bi hb hpor (ih k0 (by omega) R (key (op d a b)) t S1 hClo1 (hb.min hl1 hm.2) hok1)
      · have hnoBi : ∀ k0 d a b S1, k = k0 + 1 → Bi R d a b S S1 → ¬ Live R m T k0 t S1 :=
          fun k0 d a b S1 hk hb hl => hEx ⟨key (op d a b), k0, d, a, b, S1, hk, hb, hl, rfl⟩
        rcases first_move k t S hm hcard with
          ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
          ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
        · exact False.elim (hnoBi k0 d a b S1 rfl hb hl)
        · have hm1 := hu.min (hb.live hl) hm.2
          have hm2 := hb.min hl hm1.2
          have hClo2 := hCloBi (hCloU hClo hu) hb
          by_cases ht0 : t0 = 0
          · subst ht0
            have hl' := min_no_bi_post_not hm.2 (fun d' x y S1' hb' hl' => hnoBi (k0 + 1) d' x y S1' rfl hb' hl') hu hb hl
            exact .un1 hu hb (by simp only [↓reduceIte]; exact ih k0 (by omega) _ 0 0 S2 hClo2 ⟨hl', hm2.2⟩ (ok_ls0 _ _ _ _ _ _ _))
          · exact .un1 hu hb (by simp only [if_neg ht0]; exact ih k0 (by omega) R 0 t0 S2 hClo2 hm2 (ok_ls0 _ _ _ _ _ _ _))
        · have hm1 := hu.min (hu'.live (hb.live hl)) hm.2
          have hm2 := hu'.min (hb.live hl) hm1.2
          have hm3 := hb.min hl hm2.2
          have hClo3 := hCloBi (hCloU (hCloU hClo hu) hu') hb
          exact .un2 hu hne hu' hb (ih k0 (by omega) R 0 t0 S3 hClo3 hm3 (ok_ls0 _ _ _ _ _ _ _))
    · exact .stop (by omega) hm.1.toZ0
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

def NN : ℕ := 634
def AA : ℕ := 0x1fff7ffdfff7ffefffbfff7fff7ffdef7df77df7bbefbdf77bf7befefdfbfbeffbfbefdfbefdb6db6db6db6db6db6db0000000000000000000000000000000000000000000000000000000000000000
def AAS : ℕ := 0x1fff7ffdfff7ffefffbfff7fff7ffdef7df77df7bbefbdf77bf7befefdfbfbeffbfbefdfbefdb6db6db6db6db6db6db
def HX : ℕ := 0x40841010204041004041020410249249249249249249240000000000000000000000000000000000000000000000000000000000000000
def HY : ℕ := 0x200080020008001000400080008002108208820844104208800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def HX256 : ℕ := 0x4084101020404100404102041024924924924924924924
def HY256 : ℕ := 0x20008002000800100040008000800210820882084410420880000000000000000000000000000000000000000000000
def P32 : ℕ := 4294967291
def M32 : ℕ := 4294967295
def FPM : ℕ := 2 ^ 256 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := 0x1fff7ffdfff7ffefffbfff7fff7ffdef7df77df7bbefbdf77bf7befefdfbfbeffbfbefdfbefdb6db6db6db6db6db6dbfdffef7f7b7fdf7ff77fff7feffd7f7ffffeff77f7fdffffff7fff5fffffffbf
def rawP : List ℕ := [0x7ffc00000000000000000003c000007c0003e07c0000a0020300001804080030000060004004024020021920000000000000000000000000000000000000000000000000000000000000000000c0091df501100050089021100242f041005f0802f85f000078000fc0003e000000fc00001800300301b0180186d85555555555555555555555555555555555555555555555555555555555555555, 0x7ffc0000000000000000000000000001f00007c0ef8007c1e000000001000004042008221882180010c1601043003000000000000000000000000000000000000000000000000000000000000000001eab0124006022200a010204200048407c2001f03be001f1780000000000000003f8001fbe0186000c30d80c30c00c06666666666666666666666666666666666666666666666666666666666666666, 0x3ffe00000000000001f01df7c0003e0001e2000088800040000001800800300000b0c801860104860000000000000000000000000000000000000000000000000000000000000000003002080180444bec821008420090007c477df1000f8002780000fe000000000003e00000fc00006c36006180c36182d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d, 0x1fff001f001f0000f80f00000d4184000600000810000000000082802980084c00020000000000000000000000000000000000000000000000000000000000000000000c0044002108800300424108477e4817c807c1203e0bc1003f7be0001f80000000000000000061b01b60061b0000c0e31ce31ce31ce31ce31ce31ce31ce31ce31ce31ce31ce31ce31ce31ce31ce31c, 0x1fff7ffdfff800000000001fff000000000000000001c0498537120448511ebc402104004406c06100c00986900400000000000000000000000000000000000000000000000000000000000000003015f8d6be6f0e040884020085af8000801082408410027080000fe0000000ffbf800000001b01b01860300361b603e0fc1f03e0fc1f03e0fc1f03e0fc1f03e0fc1f03e0fc1f03e0fc1f03e0fc1f03, 0x1fff00000003ffefffc000000078000000000000000000f000183c201e0090201105c01200141a0020900080c04c000000000000000000000000000000000000000000000000000000000000000040277f00c03000d7f3f8741000301e2110010401082084013f00000fc03f8000000001f800000d86c00c360060301bb556aa554aa955aab556aa554aa955aab556aa554aa955aab556aa554aa955aa, 0x7ffc00000000000000fffdfffc0000000000001e00000000080080020789082e04083c6093c0930100034030020000800000000000000000000000000000000000000000000000000000000000000017fc180070040081802ff87e0f1c000420022087810410842000000001f8000ff8000fc000fc36c06000d80c00c00033998cc66733199ccc66733998cce66333998cc66733199ccc66733998cce6633, 0x1fff80000001fffc00000007c00000000000000000e200040e0e30080e2000e200c200040000201040000000000000000000000000000000000000000000000000000000000000000000180060018007ff0e0030007ff060010841f441002208210040003e000003fbe00003e0003e0030c00180000c061800094b5a52d296b4b5a52d296b4a5a52d696b4a5ad2d694b4a5ad2d694b5a5ad296]
def segsX : List (ℕ × ℕ) := [(255, 258), (258, 261), (261, 264), (264, 267), (267, 270), (270, 273), (273, 276), (276, 279), (279, 282), (282, 285), (285, 288), (288, 291), (291, 294), (294, 297), (297, 300), (300, 303), (303, 306), (306, 309), (309, 312), (312, 315), (315, 318), (318, 321), (321, 324), (324, 327), (327, 330), (330, 333), (333, 340), (340, 346), (346, 353), (353, 360), (360, 366), (366, 374), (374, 384), (384, 390), (390, 398), (398, 405), (405, 412), (412, 420), (420, 426), (426, 431), (431, 438)]
def segsY : List (ℕ × ℕ) := [(438, 443), (443, 447), (447, 453), (453, 458), (458, 464), (464, 470), (470, 474), (474, 479), (479, 485), (485, 491), (491, 495), (495, 501), (501, 507), (507, 512), (512, 517), (517, 531), (531, 547), (547, 562), (562, 576), (576, 591), (591, 605), (605, 619), (619, 633)]

def kz (Z : ℕ) : ℕ := (List.range 8).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)

def rowIndex (x : Fin 8 → Bool) : ℕ := ((1 * (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat + 16 * (x 4).toNat + 32 * (x 5).toNat + 64 * (x 6).toNat + 128 * (x 7).toNat + 171) * 181) % 256

lemma rawP_len : rawP.length = 8 := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_eq : AA = AAS <<< 256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_sh : HX = HX256 <<< 256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_sh : HY = HY256 <<< 256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NN_ge : 256 ≤ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rawP_rowIndex : ∀ (x : Fin 8 → Bool) (v : Fin 8), (rawP.getD v.val 0).testBit (rowIndex x) = x v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowIndex_lt : ∀ x : Fin 8 → Bool, rowIndex x < 256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rawP_hi_lo : ∀ (v : Fin 8), ((rawP.getD v.val 0) >>> NN) &&& FPM = 0 := by decide +kernel

lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma nsl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl

lemma AA_lo_zero {i : ℕ} (hi : i < 256) : AA.testBit i = false := by
  rw [AA_eq, Nat.testBit_shiftLeft]; simp [show ¬ 256 ≤ i by omega]
lemma lz_lo_zero (Z : ℕ) {i : ℕ} (hi : i < 256) : (lz Z).testBit i = false := by
  simp only [lz, nl, Nat.testBit_and, AA_lo_zero hi, Bool.false_and]
lemma lz_lt (Z : ℕ) : lz Z < 2 ^ NN := lt_of_le_of_lt Nat.and_le_left AA_lt
lemma lz_hi_zero (Z : ℕ) {i : ℕ} (hi : NN ≤ i) : (lz Z).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (lz_lt Z) (Nat.pow_le_pow_right (by omega) hi))
lemma fz_lt (Z : ℕ) : fz Z < 2 ^ 256 := by
  have h1 : fz Z ≤ FPM := Nat.and_le_left
  have h2 : FPM < 2 ^ 256 := by unfold FPM; omega
  omega
lemma fz_hi_zero (Z : ℕ) {i : ℕ} (hi : 256 ≤ i) : (fz Z).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (fz_lt Z) (Nat.pow_le_pow_right (by omega) hi))
lemma mz_testBit_lt (Z i : ℕ) (h : i < 256) : (mz Z).testBit i = (fz Z).testBit i := by
  simp only [mz, no, nsl, Nat.testBit_or, Nat.testBit_shiftLeft, lz_lo_zero Z h, Bool.false_or]
  have : ¬ NN ≤ i := by have := NN_ge; omega
  simp [this]
lemma mz_testBit_mid (Z i : ℕ) (h1 : 256 ≤ i) (h2 : i < NN) : (mz Z).testBit i = (lz Z).testBit i := by
  simp only [mz, no, nsl, Nat.testBit_or, Nat.testBit_shiftLeft, fz_hi_zero Z h1, Bool.or_false]
  have : ¬ NN ≤ i := by omega
  simp [this]
lemma mz_testBit_hi (Z i : ℕ) (h1 : NN ≤ i) : (mz Z).testBit i = (lz Z).testBit (i - NN) := by
  have h256 : 256 ≤ i := le_trans NN_ge h1
  simp only [mz, no, nsl, Nat.testBit_or, Nat.testBit_shiftLeft, lz_hi_zero Z h1, fz_hi_zero Z h256, Bool.false_or, h1, decide_true, Bool.true_and]

lemma kz_bit (Z k : ℕ) (hk : k < NN) :
    (kz Z).testBit k = true ↔ ∃ v : Fin 8, Z.testBit v.val = true ∧ ((rawP.getD v.val 0).testBit k = true ∨ (rawP.getD v.val 0).testBit (NN + k) = true) := by
  have hF : FULL.testBit k = true := by rw [FULL, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
  have aux : ∀ L : List ℕ, (L.foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0).testBit k = true ↔
      ∃ i ∈ L, Z.testBit i = true ∧ ((rawP.getD i 0).testBit k = true ∨ (rawP.getD i 0).testBit (NN + k) = true) := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.foldr_cons]
      cases hZa : Z.testBit a with
      | false =>
        simp only [Bool.cond_false, ih, List.mem_cons]
        constructor
        · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, Or.inr hi, h1, h2⟩
        · rintro ⟨i, rfl | hi, h1, h2⟩
          · rw [hZa] at h1; simp at h1
          · exact ⟨i, hi, h1, h2⟩
      | true =>
        change (Nat.lor (L.foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0) (Nat.land (Nat.lor (rawP.getD a 0) (Nat.shiftRight (rawP.getD a 0) NN)) FULL)).testBit k = true ↔ _
        rw [no, Nat.testBit_or, nl, Nat.testBit_and, no, Nat.testBit_or, nsr, Nat.testBit_shiftRight, hF, Bool.and_true, Bool.or_eq_true, Bool.or_eq_true, ih]
        simp only [List.mem_cons]
        constructor
        · rintro (⟨i, hi, h1, h2⟩ | h)
          · exact ⟨i, Or.inr hi, h1, h2⟩
          · exact ⟨a, Or.inl rfl, hZa, h⟩
        · rintro ⟨i, rfl | hi, h1, h2⟩
          · exact Or.inr h2
          · exact Or.inl ⟨i, hi, h1, h2⟩
  rw [kz, aux]
  constructor
  · rintro ⟨i, hi, h1, h2⟩; rw [List.mem_range] at hi; exact ⟨⟨i, hi⟩, h1, h2⟩
  · rintro ⟨v, h1, h2⟩; exact ⟨v.val, List.mem_range.2 v.isLt, h1, h2⟩

def Det (m w : ℕ) : Prop :=
  ∀ i j, m.testBit i = true → m.testBit j = true →
    (∀ v : Fin 8, (rawP.getD v.val 0).testBit i = (rawP.getD v.val 0).testBit j) → w.testBit i = w.testBit j
lemma Det_zero (m : ℕ) : Det m 0 := fun _ _ _ _ _ => by simp
lemma Det_mask (m : ℕ) : Det m m := fun _ _ hi hj _ => by rw [hi, hj]
lemma Det_raw (m : ℕ) {r : ℕ} (hr : r ∈ rawP) : Det m (r &&& m) := by
  intro i j hi hj h
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hr
  have hk8 : k < 8 := by simpa [rawP_len] using hk
  have hrk : rawP.getD k 0 = rawP[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  simp only [Nat.testBit_and, hi, hj, Bool.and_true]
  have hk' := h ⟨k, hk8⟩
  rwa [hrk] at hk'
lemma Det_op {m a b : ℕ} (d : Bool) (ha : Det m a) (hb : Det m b) : Det m (op d a b) := by
  intro i j hi hj h; rw [op_bit, op_bit, ha i j hi hj h, hb i j hi hj h]
lemma Det_xor {m a : ℕ} (ha : Det m a) : Det m (a ^^^ m) := by
  intro i j hi hj h; rw [Nat.testBit_xor, Nat.testBit_xor, hi, hj, ha i j hi hj h]

lemma det_src (Z i : ℕ) (hi : (mz Z).testBit i = true) :
    ∃ j < 256, (mz Z).testBit j = true ∧ ∀ v : Fin 8, (rawP.getD v.val 0).testBit i = (rawP.getD v.val 0).testBit j := by
  let x : Fin 8 → Bool := fun v => (rawP.getD v.val 0).testBit i
  let j := rowIndex x
  have hj256 : j < 256 := rowIndex_lt x
  have hmatch : ∀ v : Fin 8, (rawP.getD v.val 0).testBit i = (rawP.getD v.val 0).testBit j := fun v => (rawP_rowIndex x v).symm
  have hkz_false : (kz Z).testBit j = false := by
    by_contra hkz
    rw [Bool.not_eq_false] at hkz
    obtain ⟨v, hZv, hvj⟩ := (kz_bit Z j (lt_of_lt_of_le hj256 NN_ge)).1 hkz
    have hhi0 : (rawP.getD v.val 0).testBit (NN + j) = false := by
      have := congrArg (fun n => n.testBit j) (rawP_hi_lo v)
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, FPM, Nat.testBit_two_pow_sub_one, hj256, decide_true, Bool.and_true] at this
      exact this
    have hvj' : (rawP.getD v.val 0).testBit j = true := hvj.resolve_right (by rw [hhi0]; simp)
    have hvi : (rawP.getD v.val 0).testBit i = true := by rw [hmatch v]; exact hvj'
    by_cases hlt256 : i < 256
    · rw [mz_testBit_lt Z i hlt256] at hi
      simp only [fz, nl, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hi
      have hFi : FULL.testBit i = true := by rw [FULL, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (lt_of_lt_of_le hlt256 NN_ge)
      have hkzi : (kz Z).testBit i = true := (kz_bit Z i (lt_of_lt_of_le hlt256 NN_ge)).2 ⟨v, hZv, Or.inl hvi⟩
      rw [hkzi, hFi] at hi; simp at hi
    · by_cases hltNN : i < NN
      · rw [mz_testBit_mid Z i (by omega) hltNN] at hi
        simp only [lz, nl, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hi
        have hFi : FULL.testBit i = true := by rw [FULL, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hltNN
        have hkzi : (kz Z).testBit i = true := (kz_bit Z i hltNN).2 ⟨v, hZv, Or.inl hvi⟩
        rw [hkzi, hFi] at hi; simp at hi
      · rw [mz_testBit_hi Z i (by omega)] at hi
        have hiNN : i - NN < NN := by
          by_contra hc; rw [lz_hi_zero Z (by omega)] at hi; simp at hi
        simp only [lz, nl, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hi
        have hFi : FULL.testBit (i - NN) = true := by rw [FULL, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hiNN
        have hkzi : (kz Z).testBit (i - NN) = true := (kz_bit Z (i - NN) hiNN).2 ⟨v, hZv, Or.inr (by rw [show NN + (i - NN) = i by omega]; exact hvi)⟩
        rw [hkzi, hFi] at hi; simp at hi
  have hmzj : (mz Z).testBit j = true := by
    rw [mz_testBit_lt Z j hj256]
    have hFj : FULL.testBit j = true := by rw [FULL, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (lt_of_lt_of_le hj256 NN_ge)
    have hFpm : FPM.testBit j = true := by rw [FPM, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj256
    simp [fz, nl, nx, hFpm, hkz_false, hFj]
  exact ⟨j, hj256, hmzj, hmatch⟩

lemma det_inj {Z a b : ℕ} (ha : Det (mz Z) a) (hb : Det (mz Z) b)
    (ham : a &&& mz Z = a) (hbm : b &&& mz Z = b) (htt : a &&& FPM = b &&& FPM) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun n => n.testBit i) ham
  have eb := congrArg (fun n => n.testBit i) hbm
  simp only [Nat.testBit_and] at ea eb
  cases hm : (mz Z).testBit i with
  | false => rw [hm, Bool.and_false] at ea eb; rw [← ea, ← eb]
  | true =>
    obtain ⟨j, hj256, hmzj, hmatch⟩ := det_src Z i hm
    rw [ha i j hm hmzj hmatch, hb i j hm hmzj hmatch]
    have e := congrArg (fun n => n.testBit j) htt
    have hFpm : FPM.testBit j = true := by rw [FPM, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj256
    simpa only [Nat.testBit_and, hFpm, Bool.and_true] using e

lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Bool.or_eq_true]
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
lemma raw_good : rawP.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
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

def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))

lemma wire_good {w : ℕ} (hw : w ∈ rawP) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]

lemma op_good {l a b : ℕ} (d : Bool) (ha : Good l a) (hb : Good l b) : Good l (op d a b) :=
  ⟨fun i j h h1 h2 => by simp only [op_bit, ha.1 i j h h1 h2, hb.1 i j h h1 h2],
   fun i j h h1 h2 => by simp only [op_bit, ha.2 i j h h1 h2, hb.2 i j h h1 h2]⟩

structure W where
  tt : Nat
  p : Nat
  q : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  u : Nat
structure F2 where
  x : Nat
  y : Nat
structure Cm where
  a : List F2
  b : List F2

def W.s (w : W) : ℕ := w.tt ||| (w.p <<< 256) ||| (w.q <<< (NN + 256))

noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def spW (d : Bool) (w : W) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.xor w.p (Nat.land w.p w.q)) (Nat.xor w.p w.q) d
def covW (d : Bool) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (spW d w) ih) v
def twiceRec (d : Bool) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (spW d w) (covW d t)) ih) v
def wstW (d : Bool) (ls : Nat) (v : List W) : Nat := Nat.xor ls (twiceRec d v)
def tag32 (x : Nat) : Nat := Nat.add (Nat.shiftLeft x 32) (Nat.mod x P32)
def hit (f e : F2) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (Nat.ble (Nat.land f.y e.y) M32)) false (Nat.ble (Nat.land f.x e.x) M32)
def hits (f : F2) (m : List F2) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun e _ ih => Bool.rec (motive := fun _ => Bool) ih true (hit f e)) m
def withF2 (d : Bool) (o : Nat) (w : W) (skip : Bool) (k : F2 → Bool) : Bool :=
  st (Nat.add AAS (Nat.land (spW d w) o)) (fun fl =>
    st (tag32 (Nat.land fl HX256)) (fun tx =>
      Bool.rec (motive := fun _ => Bool)
        (st (tag32 (Nat.land fl HY256)) (fun ty =>
          Bool.rec (motive := fun _ => Bool) (k ⟨tx, ty⟩) skip (Nat.beq ty 0)))
        skip (Nat.beq tx 0)))
def rect (d : Bool) (o : Nat) (v : List W) : List F2 → Bool :=
  List.rec (motive := fun _ => List F2 → Bool) (fun _ => false)
    (fun w _ ih m => withF2 d o w (ih m) (fun f => Bool.rec (motive := fun _ => Bool) (ih (f :: m)) true (hits f m))) v
def app (x y : List F2) : List F2 := List.rec (motive := fun _ => List F2) y (fun e _ ih => e :: ih) x
def joinP (k : List Cm → Bool) (f : F2) (cs : List Cm) : List F2 → List F2 → List Cm → Bool :=
  List.rec (motive := fun _ => List F2 → List F2 → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) false (hits f c.b)) (hits f c.a)) cs
def le1 (xs : List F2) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun _ t _ => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) t) xs
def starCm (cs : List Cm) : Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun _ => true)
    (fun c _ ih seen =>
      List.rec (motive := fun _ => Bool) (ih seen)
        (fun _ t _ =>
          Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool)
              (List.rec (motive := fun _ => Bool) (ih true) (fun _ _ _ => false) t)
              (ih true) (le1 c.a))
            false seen)
        c.b) cs
def bipStar (o : Nat) (v : List W) (F : Nat → Bool) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool)
    (fun cs => Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (starCm cs false))
    (fun w _ ih cs => withF2 false o w (ih cs) (fun f => joinP ih f cs [f] [] [])) v
def anyE (m : List F2) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih =>
    List.rec (motive := fun _ => Bool) false (fun _ _ _ => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) t) m
def fltHitK (f : F2) (m : List F2) : (List F2 → Bool) → Bool :=
  List.rec (motive := fun _ => (List F2 → Bool) → Bool) (fun k => k [])
    (fun e _ ih k => Bool.rec (motive := fun _ => Bool) (ih k) (ih (fun r => k (e :: r))) (hit f e)) m
def hasK3 (m : List F2) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih =>
    List.rec (motive := fun _ => Bool) false (fun _ t1 _ =>
      List.rec (motive := fun _ => Bool) false (fun _ _ _ => Bool.rec (motive := fun _ => Bool) ih true (fltHitK f t anyE)) t1) t) m
def hasK4Inc (o : Nat) (v : List W) : List F2 → Bool :=
  List.rec (motive := fun _ => List F2 → Bool) (fun _ => false)
    (fun w _ ih acc => withF2 false o w (ih acc) (fun f =>
      List.rec (motive := fun _ => Bool) (ih (f :: acc)) (fun _ t1 _ =>
        List.rec (motive := fun _ => Bool) (ih (f :: acc)) (fun _ t2 _ =>
          List.rec (motive := fun _ => Bool) (ih (f :: acc)) (fun _ _ _ =>
            Bool.rec (motive := fun _ => Bool) (ih (f :: acc)) true (fltHitK f acc hasK3)) t2) t1) acc)) v
def mark1 (v : List W) : List W :=
  List.rec (motive := fun _ => List W) [] (fun w _ ih => ⟨w.tt, w.p, w.q, w.a, w.b, w.c, 1⟩ :: ih) v
def porOk (ls a b s : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def mkX (d : Bool) (o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, Nat.land (spW d w) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
    (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.tt y)) (ih h) (Nat.beq w.tt x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o])
    (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (fz tt p q x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  st tt (fun tt => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (st p (fun p => st q (fun q => st x (fun x1 => st y (fun y1 => st (Nat.lor x1 y1) (fun w => ins ⟨tt, p, q, x1, y1, w, 0⟩ v h))))))
      false (Nat.beq tt fz))
    false (Nat.beq tt 0))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) oa)
          true
          (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) oc))
        (Nat.ble (Nat.succ n) e)))
    true
    (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm a c' r h)) z) oc) oa)
def mid (f : Nat → List W → Bool) (fz g e n z : Nat) (v : List W) (a c : W) (da dc tt p q x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z =>
      kids (child f g) e n z a.c c.c a.tt c.tt (Nat.beq da 0) (Nat.beq dc 0) (put fz tt p q x y v)))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)
def midP (ls : Nat) (f : Nat → Nat → List W → Bool) (fz g e n z : Nat) (v : List W) (a c : W) (da dc tt p q x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z =>
      st tt (fun tt => Bool.rec (motive := fun _ => Bool) false
        (kids (child (f tt) g) e n z a.c c.c a.tt c.tt (Nat.beq da 0) (Nat.beq dc 0) (put fz tt p q x y v))
        (porOk ls a.tt c.tt tt))))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc tt p q x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (h a c 0 0 tt p q x y) (Nat.beq dc 0)) (Nat.beq da 0)
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc tt p q x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (h a c 1 0 tt p q x y) (Nat.beq dc 0)) (h a c 0 dc tt p q x y) (Nat.beq da 0)
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc tt p q x y : Nat) : Bool := h a c da dc tt p q x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a u => X.rec (motive := fun _ => Bool) (fun c u' =>
    Bool.rec (motive := fun _ => Bool)
      (h a c (Nat.land u c.q) (Nat.land u' a.q) (Nat.lor a.tt c.tt) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.a c.a) (Nat.lor a.b c.b))
      true
      (h a c (Nat.xor (Nat.land u c.p) u) (Nat.xor (Nat.land u' a.p) u') (Nat.land a.tt c.tt) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.a c.a) (Nat.land a.b c.b))) cx) ax
def hb (H k : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight H k) 1) 1
def pairOC (lb H : Nat) (h : Nat → W → W → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a u => X.rec (motive := fun _ => Bool) (fun c u' =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (h (Nat.succ (gkey a.r c.r true)) a c (Nat.land u c.q) (Nat.land u' a.q) (Nat.lor a.tt c.tt) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.a c.a) (Nat.lor a.b c.b))
          (hb H (gkey a.r c.r true)))
        (Nat.ble lb (gkey a.r c.r true)))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (h (Nat.succ (gkey a.r c.r false)) a c (Nat.xor (Nat.land u c.p) u) (Nat.xor (Nat.land u' a.p) u') (Nat.land a.tt c.tt) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.a c.a) (Nat.land a.b c.b))
          (hb H (gkey a.r c.r false)))
        (Nat.ble lb (gkey a.r c.r false)))) cx) ax
def pairO (lb : Nat) (h : Nat → W → W → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a u => X.rec (motive := fun _ => Bool) (fun c u' =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (h (Nat.succ (gkey a.r c.r true)) a c (Nat.land u c.q) (Nat.land u' a.q) (Nat.lor a.tt c.tt) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.a c.a) (Nat.lor a.b c.b))
        (Nat.ble lb (gkey a.r c.r true)))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (h (Nat.succ (gkey a.r c.r false)) a c (Nat.xor (Nat.land u c.p) u) (Nat.xor (Nat.land u' a.p) u') (Nat.land a.tt c.tt) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.a c.a) (Nat.land a.b c.b))
        (Nat.ble lb (gkey a.r c.r false)))) cx) ax
def scan (p : X → Bool) (xs : List X) : Bool := List.rec (motive := fun _ => Bool) false (fun c _ jh => Bool.rec (motive := fun _ => Bool) jh true (p c)) xs
def pairs (h : X → X → Bool) (xs : List X) : Bool := List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true (scan (h a) r)) xs
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => Bool.rec (motive := fun _ => Bool) false (scan (fun c => Bool.rec (motive := fun _ => Bool) (h a c) false (Nat.beq c.w.tt q)) xs) (Nat.beq a.w.tt q)) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => Bool.rec (motive := fun _ => Bool) false (scan (fun c => Bool.rec (motive := fun _ => Bool) false (h a c) (Nat.beq c.w.tt q')) xs) (Nat.beq a.w.tt q)) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (isG1 : Bool) (f : Nat → Nat → List W → Bool) (ls fz g e n z q : Nat) (v r : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a _ ih => Bool.rec (motive := fun _ => Bool) ih true
      (Bool.rec (motive := fun _ => Bool)
        (st (Nat.xor a.tt fz) (fun tt => st (Nat.xor a.p ls) (fun p => st (Nat.xor a.q ls) (fun qq =>
          st (Bool.rec (motive := fun _ => Nat) (Nat.sub z a.c) z isG1) (fun z => ins ⟨tt, p, qq, a.b, a.a, a.c, 0⟩ v (fun v =>
            Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) false (child (f tt) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))
              true
              (Bool.rec (motive := fun _ => Bool) false (child (f tt) g (rm a.tt a.tt v) z) (Nat.ble n e))))))))
        false (Nat.beq (Nat.succ a.tt) q))) r
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (ls : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (covW d v) ls)) b d
def node (f : Nat → List W → Bool) (d : Bool) (ls fz g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => st (wstW d ls v) (fun o => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d o v)))
  (mid f fz g e (Nat.pred n) z v)
def nodeP (ls0 : Nat) (f : Nat → Nat → List W → Bool) (d : Bool) (ls fz g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => st (wstW d ls v) (fun o => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d o v)))
  (midP ls0 f fz g e (Nat.pred n) z v)
def nodeOC (lb H : Nat) (f : Nat → Nat → List W → Bool) (d : Bool) (ls fz g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => st (wstW d ls v) (fun o => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pairOC lb H (fun nl => f0 (h nl))) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pairOC lb H (fun nl => f1 (h nl))) xs) (go (pairOC lb H (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d o v)))
  (fun nl => mid (f nl) fz g e (Nat.pred n) z v)
def nodeO (lb : Nat) (f : Nat → Nat → List W → Bool) (d : Bool) (ls fz g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => st (wstW d ls v) (fun o => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f0 (h nl))) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f1 (h nl))) xs) (go (pairO lb (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d o v)))
  (fun nl => mid (f nl) fz g e (Nat.pred n) z v)
def tst (d : Bool) (ls e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  st v.length (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (F 0) false (st (wstW d ls v) (fun o => hasK4Inc o v []))) (Nat.beq (Nat.succ (Nat.succ n)) e))
      (st (wstW d ls v) (fun o => bipStar o v F []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (st (wstW d ls v) (fun o => rect d o v []))) (Nat.beq n e))
def mv (isG1 : Bool) (F : Nat → Nat → Nat → Nat → List W → Bool) (ls fz g k t ls0 z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s =>
    (fun vp => nots isG1 (fun q z v => cv (pos s) ls v (tst (pos s) ls (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots isG1 (fun q' z v => cv (pos s) ls v (tst (pos s) ls (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s 0) (pos s) ls fz g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          ls fz g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s 0) (pos s) ls fz g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      ls fz g (Nat.sub (Nat.sub k s) y) n z 0 vp vp) (Bool.rec (motive := fun _ => List W) v (mark1 v) (Nat.beq s 0)))) true
    (nodeP ls0 (F (Nat.sub k 1) t) (pos t) ls fz g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (isG1 : Bool) (ls fz g : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t ls0 z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) ls (Nat.sub (Nat.succ k) t) v (fun y => mv isG1 ih ls fz g k t ls0 z v y)) true (Nat.ble v.length 1)) fuel
def look1 (isG1 : Bool) (ls fz g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t lb z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) ls (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv isG1 (look isG1 ls fz g K) ls fz g k t 0 z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) ls fz g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
def pL (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end core
def rIdxAux (P : List ℕ) (m s k : ℕ) : ℕ := match P with
  | [] => 0
  | w :: ws => bif Nat.beq (Nat.land w m) s then k else rIdxAux ws m s (k + 1)
def rIdx (m s : ℕ) : ℕ := rIdxAux rawP m s 1
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
noncomputable def mkW (P : List ℕ) (l m s : ℕ) : W :=
  let a := pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))
  let b := pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))
  ⟨Nat.land s FPM, Nat.shiftRight (Nat.land s l) 256, Nat.shiftRight s (NN + 256), a, b, Nat.lor a b, rIdx m s⟩
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt)) v
def avl (P : List ℕ) (l m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P l m (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.tt fun tt => st w.p fun p => st w.q fun q => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨tt, p, q, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (ls : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (covW d t)) ls)) true
    (st (Nat.lor c (spW d w)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def topC2 (isG1 : Bool) (ls fz g K H2 ph2 k t lb z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) ls (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (mv isG1 (look isG1 ls fz g K) ls fz g k t 0 z v y) (Nat.beq ph2 1))
      true
      (nodeOC lb H2 (look1 isG1 ls fz g K K (Nat.sub k 1) t) (pos t) ls fz g (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
    true (Nat.ble v.length 1)
def topC (isG1 : Bool) (ls fz g K H1 ph1 H2 ph2 k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) ls (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (mv isG1 (look isG1 ls fz g K) ls fz g k t 0 z v y) (Nat.beq ph1 1))
      true
      (nodeOC 0 H1 (topC2 isG1 ls fz g K H2 ph2 (Nat.sub k 1) t) (pos t) ls fz g (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
    true (Nat.ble v.length 1)
def startv (isG1 : Bool) (ls fz g B K t H1 ph1 H2 ph2 : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC isG1 ls fz g K H1 ph1 H2 ph2 K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))
end
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
noncomputable def chk (isG1 : Bool) (Q : List (ℕ × ℕ)) (Z K t H1 ph1 H2 ph2 : ℕ) : Bool :=
  (fun l => (fun fz0 => (fun m => (fun P => (fun g => (fun B =>
    frc (avl P l m rawP) (fun v => st (Nat.shiftRight l 256) fun ls => st fz0 fun fz0 => st g fun g => st B fun B =>
      anySub (pos t) ls v 0 (fun r => startv isG1 ls fz0 g B K t H1 ph1 H2 ph2 r)))
    (pL (Q.map fun e => 16 + ((bif isG1 then K - t else K) - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (fz Z)) (lz Z)


lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl

structure WSync (Z : ℕ) (w : W) : Prop where
  tt_lt : w.tt < 2 ^ 256
  p_sub : ∀ i, w.p.testBit i = true → (lz Z >>> 256).testBit i = true
  q_sub : ∀ i, w.q.testBit i = true → (lz Z >>> 256).testBit i = true
  det : Det (mz Z) w.s
  sub_m : w.s &&& mz Z = w.s

lemma WSync.p_lt {Z : ℕ} {w : W} (h : WSync Z w) : w.p < 2 ^ (NN - 256) := by
  have h1 : ∀ i, NN - 256 ≤ i → w.p.testBit i = false := by
    intro i hi; by_contra hc
    have := h.p_sub i (by simpa using hc)
    rw [Nat.testBit_shiftRight, lz_hi_zero Z (by have := NN_ge; omega)] at this; simp at this
  have hle : w.p ≤ 2 ^ (NN - 256) - 1 := by
    have : w.p &&& (2 ^ (NN - 256) - 1) = w.p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < NN - 256
      · simp [hi]
      · simp [hi, h1 i (by omega)]
    rw [← this]; exact Nat.and_le_right
  have : 0 < 2 ^ (NN - 256) := Nat.two_pow_pos _
  omega

lemma WSync.q_lt {Z : ℕ} {w : W} (h : WSync Z w) : w.q < 2 ^ (NN - 256) := by
  have h1 : ∀ i, NN - 256 ≤ i → w.q.testBit i = false := by
    intro i hi; by_contra hc
    have := h.q_sub i (by simpa using hc)
    rw [Nat.testBit_shiftRight, lz_hi_zero Z (by have := NN_ge; omega)] at this; simp at this
  have hle : w.q ≤ 2 ^ (NN - 256) - 1 := by
    have : w.q &&& (2 ^ (NN - 256) - 1) = w.q := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < NN - 256
      · simp [hi]
      · simp [hi, h1 i (by omega)]
    rw [← this]; exact Nat.and_le_right
  have : 0 < 2 ^ (NN - 256) := Nat.two_pow_pos _
  omega

lemma W_s_bit {w : W} (h1 : w.tt < 2 ^ 256) (h2 : w.p < 2 ^ (NN - 256)) (k : ℕ) :
    w.s.testBit k = if k < 256 then w.tt.testBit k else if k < NN then w.p.testBit (k - 256) else if NN + 256 ≤ k then w.q.testBit (k - (NN + 256)) else false := by
  rw [W.s, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases c1 : k < 256
  · have hnn : ¬ NN + 256 ≤ k := by have := NN_ge; omega
    simp [c1, show ¬ 256 ≤ k by omega, hnn]
  · have ht0 : w.tt.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega)))
    by_cases c2 : k < NN
    · have hnn : ¬ NN + 256 ≤ k := by omega
      simp [c1, c2, show 256 ≤ k by omega, ht0, hnn]
    · have hp0 : w.p.testBit (k - 256) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega)))
      by_cases c3 : NN + 256 ≤ k <;> simp [c1, c2, c3, ht0, hp0]

lemma WSync.tt_eq {Z : ℕ} {w : W} (h : WSync Z w) : w.tt = w.s &&& FPM := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, FPM, Nat.testBit_two_pow_sub_one, W_s_bit h.tt_lt h.p_lt]
  by_cases hi : i < 256
  · simp [hi]
  · have h256 : 256 ≤ i := by omega
    have hpow : 2 ^ 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h256
    simp [hi, Nat.testBit_lt_two_pow (lt_of_lt_of_le h.tt_lt hpow)]

lemma WSync.p_bit {Z : ℕ} {w : W} (h : WSync Z w) (i : ℕ) : w.p.testBit i = (w.s &&& lz Z).testBit (256 + i) := by
  rw [Nat.testBit_and, W_s_bit h.tt_lt h.p_lt]
  by_cases hlt : 256 + i < NN
  · simp only [show ¬ 256 + i < 256 by omega, hlt, ↓reduceIte, Nat.add_sub_cancel_left]
    cases hp : w.p.testBit i with
    | false => simp
    | true => have := h.p_sub i hp; rw [Nat.testBit_shiftRight] at this; simp [this]
  · rw [lz_hi_zero Z (by omega), Bool.and_false]
    by_contra hc; have := h.p_sub i (by simpa using hc)
    rw [Nat.testBit_shiftRight, lz_hi_zero Z (by omega)] at this; simp at this

lemma WSync.q_bit {Z : ℕ} {w : W} (h : WSync Z w) (i : ℕ) : w.q.testBit i = w.s.testBit (NN + (256 + i)) := by
  rw [W_s_bit h.tt_lt h.p_lt]
  have h1 : ¬ NN + (256 + i) < 256 := by omega
  have h2 : ¬ NN + (256 + i) < NN := by omega
  have h3 : NN + 256 ≤ NN + (256 + i) := by omega
  have h4 : NN + (256 + i) - (NN + 256) = i := by omega
  simp [h1, h2, h3, h4]

lemma WSync.eq_iff {Z : ℕ} {a b : W} (ha : WSync Z a) (hb : WSync Z b) : a.tt = b.tt ↔ a.s = b.s := by
  constructor
  · intro htt; rw [ha.tt_eq, hb.tt_eq] at htt; exact det_inj ha.det hb.det ha.sub_m hb.sub_m htt
  · intro hs; rw [ha.tt_eq, hb.tt_eq, hs]

lemma WSync.tt_zero_iff {Z : ℕ} {a : W} (ha : WSync Z a) : a.tt = 0 ↔ a.s = 0 := by
  constructor
  · intro htt; rw [ha.tt_eq] at htt; exact det_inj ha.det (Det_zero _) ha.sub_m (by simp) (by simpa using htt)
  · intro hs; rw [ha.tt_eq, hs]; simp

lemma WSync.tt_fz_iff {Z : ℕ} {a : W} (ha : WSync Z a) : a.tt = fz Z ↔ a.s = mz Z := by
  have hmf : mz Z &&& FPM = fz Z := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, FPM, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 256
    · simp [hi, mz_testBit_lt Z i hi]
    · have h256 : 256 ≤ i := by omega
      simp [hi, fz_hi_zero Z h256]
  constructor
  · intro htt; rw [ha.tt_eq] at htt; exact det_inj ha.det (Det_mask _) ha.sub_m (by simp) (by rw [htt, hmf])
  · intro hs; rw [ha.tt_eq, hs, hmf]

lemma WSync.mkW_sync (P : List ℕ) (Z : ℕ) {x : ℕ} (hx : x ∈ rawP) :
    WSync Z (mkW P (lz Z) (mz Z) (x &&& mz Z)) ∧ (mkW P (lz Z) (mz Z) (x &&& mz Z)).s = x &&& mz Z := by
  set s0 := x &&& mz Z
  have hsm : s0 &&& mz Z = s0 := by simp [s0, Nat.and_assoc]
  have htt_lt : (mkW P (lz Z) (mz Z) s0).tt < 2 ^ 256 := by
    change s0 &&& FPM < 2 ^ 256
    have : s0 &&& FPM ≤ FPM := Nat.and_le_right
    have : FPM < 2 ^ 256 := by unfold FPM; omega
    omega
  have hp_sub : ∀ i, (mkW P (lz Z) (mz Z) s0).p.testBit i = true → (lz Z >>> 256).testBit i = true := by
    intro i hi; change ((s0 &&& lz Z) >>> 256).testBit i = true at hi
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Bool.and_eq_true] at hi
    rw [Nat.testBit_shiftRight]; exact hi.2
  have hp_lt : (mkW P (lz Z) (mz Z) s0).p < 2 ^ (NN - 256) := by
    have h1 : ∀ i, NN - 256 ≤ i → (mkW P (lz Z) (mz Z) s0).p.testBit i = false := by
      intro i hi; by_contra hc; have := hp_sub i (by simpa using hc)
      rw [Nat.testBit_shiftRight, lz_hi_zero Z (by have := NN_ge; omega)] at this; simp at this
    have hle : (mkW P (lz Z) (mz Z) s0).p ≤ 2 ^ (NN - 256) - 1 := by
      have : (mkW P (lz Z) (mz Z) s0).p &&& (2 ^ (NN - 256) - 1) = (mkW P (lz Z) (mz Z) s0).p := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
        by_cases hi : i < NN - 256
        · simp [hi]
        · simp [hi, h1 i (by omega)]
      rw [← this]; exact Nat.and_le_right
    have : 0 < 2 ^ (NN - 256) := Nat.two_pow_pos _
    omega
  have hs_eq : (mkW P (lz Z) (mz Z) s0).s = s0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [W_s_bit htt_lt hp_lt]
    have em := congrArg (fun n => n.testBit k) hsm
    simp only [Nat.testBit_and] at em
    by_cases c1 : k < 256
    · have hFpm : FPM.testBit k = true := by rw [FPM, Nat.testBit_two_pow_sub_one]; exact decide_eq_true c1
      simp [c1, mkW, nl, hFpm]
    · by_cases c2 : k < NN
      · simp only [c1, c2, ↓reduceIte, mkW, nl, nsr, Nat.testBit_shiftRight, Nat.testBit_and]
        rw [show 256 + (k - 256) = k by omega, ← mz_testBit_mid Z k (by omega) c2]; exact em
      · by_cases c3 : NN + 256 ≤ k
        · have hq : (mkW P (lz Z) (mz Z) s0).q = s0 >>> (NN + 256) := rfl
          simp only [c1, c2, c3, ↓reduceIte, hq, Nat.testBit_shiftRight, Nat.add_sub_of_le c3]
        · simp only [c1, c2, c3, ↓reduceIte]
          rw [mz_testBit_hi Z k (by omega), lz_lo_zero Z (by omega), Bool.and_false] at em
          exact em
  refine ⟨⟨htt_lt, hp_sub, ?_, ?_, ?_⟩, hs_eq⟩
  · intro i hi; change (s0 >>> (NN + 256)).testBit i = true at hi
    rw [Nat.testBit_shiftRight] at hi
    have em := congrArg (fun n => n.testBit (NN + 256 + i)) hsm
    rw [Nat.testBit_and, hi, Bool.true_and, mz_testBit_hi Z (NN + 256 + i) (by omega),
      show NN + 256 + i - NN = 256 + i by omega] at em
    rw [Nat.testBit_shiftRight]; exact em
  · rw [hs_eq]; exact Det_raw (mz Z) hx
  · rw [hs_eq]; exact hsm

def opW (d : Bool) (a c : W) : W :=
  bif d then ⟨Nat.lor a.tt c.tt, Nat.lor a.p c.p, Nat.lor a.q c.q, Nat.land a.a c.a, Nat.lor a.b c.b, Nat.lor (Nat.land a.a c.a) (Nat.lor a.b c.b), 0⟩
  else ⟨Nat.land a.tt c.tt, Nat.land a.p c.p, Nat.land a.q c.q, Nat.lor a.a c.a, Nat.land a.b c.b, Nat.lor (Nat.lor a.a c.a) (Nat.land a.b c.b), 0⟩

lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl

lemma opW_sync {Z : ℕ} (d : Bool) {a c : W} (ha : WSync Z a) (hc : WSync Z c) :
    WSync Z (opW d a c) ∧ (opW d a c).s = op d a.s c.s := by
  have hop_tt : (opW d a c).tt < 2 ^ 256 := by
    cases d <;> simp only [opW, Bool.cond_true, Bool.cond_false, nl, no]
    · exact lt_of_le_of_lt Nat.and_le_left ha.tt_lt
    · exact Nat.or_lt_two_pow ha.tt_lt hc.tt_lt
  have hop_p_lt : (opW d a c).p < 2 ^ (NN - 256) := by
    cases d <;> simp only [opW, Bool.cond_true, Bool.cond_false, nl, no]
    · exact lt_of_le_of_lt Nat.and_le_left ha.p_lt
    · exact Nat.or_lt_two_pow ha.p_lt hc.p_lt
  have hs_eq : (opW d a c).s = op d a.s c.s := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [op_bit, W_s_bit hop_tt hop_p_lt, W_s_bit ha.tt_lt ha.p_lt, W_s_bit hc.tt_lt hc.p_lt]
    by_cases c1 : k < 256
    · simp only [c1, ↓reduceIte]; cases d <;> simp [opW, nl, no]
    · by_cases c2 : k < NN
      · simp only [c1, c2, ↓reduceIte]; cases d <;> simp [opW, nl, no]
      · by_cases c3 : NN + 256 ≤ k
        · simp only [c1, c2, c3, ↓reduceIte]; cases d <;> simp [opW, nl, no]
        · simp only [c1, c2, c3, ↓reduceIte]; cases d <;> simp
  refine ⟨⟨hop_tt, ?_, ?_, ?_, ?_⟩, hs_eq⟩
  · intro j hj; cases d <;> simp only [opW, Bool.cond_true, Bool.cond_false, nl, no, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hj
    · exact ha.p_sub j hj.1
    · exact hj.elim (ha.p_sub j) (hc.p_sub j)
  · intro j hj; cases d <;> simp only [opW, Bool.cond_true, Bool.cond_false, nl, no, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hj
    · exact ha.q_sub j hj.1
    · exact hj.elim (ha.q_sub j) (hc.q_sub j)
  · rw [hs_eq]; exact Det_op d ha.det hc.det
  · rw [hs_eq, and_op, ha.sub_m, hc.sub_m]

def notW (ls fz0 : ℕ) (a : W) : W := ⟨Nat.xor a.tt fz0, Nat.xor a.p ls, Nat.xor a.q ls, a.b, a.a, a.c, 0⟩

lemma notW_sync {Z : ℕ} {a : W} (ha : WSync Z a) :
    WSync Z (notW (lz Z >>> 256) (fz Z) a) ∧ (notW (lz Z >>> 256) (fz Z) a).s = a.s ^^^ mz Z := by
  set n := notW (lz Z >>> 256) (fz Z) a
  have htt : n.tt < 2 ^ 256 := Nat.xor_lt_two_pow ha.tt_lt (fz_lt Z)
  have hp : ∀ j, n.p.testBit j = true → (lz Z >>> 256).testBit j = true := by
    intro j hj; simp only [n, notW, nx, Nat.testBit_xor] at hj
    by_contra hc; simp only [Bool.not_eq_true] at hc
    cases hp0 : a.p.testBit j with
    | false => rw [hp0, hc] at hj; simp at hj
    | true => rw [ha.p_sub j hp0] at hc; simp at hc
  have hq : ∀ j, n.q.testBit j = true → (lz Z >>> 256).testBit j = true := by
    intro j hj; simp only [n, notW, nx, Nat.testBit_xor] at hj
    by_contra hc; simp only [Bool.not_eq_true] at hc
    cases hq0 : a.q.testBit j with
    | false => rw [hq0, hc] at hj; simp at hj
    | true => rw [ha.q_sub j hq0] at hc; simp at hc
  have hp_lt : n.p < 2 ^ (NN - 256) := by
    have h1 : ∀ i, NN - 256 ≤ i → n.p.testBit i = false := by
      intro i hi; by_contra hc; have := hp i (by simpa using hc)
      rw [Nat.testBit_shiftRight, lz_hi_zero Z (by have := NN_ge; omega)] at this; simp at this
    have hle : n.p ≤ 2 ^ (NN - 256) - 1 := by
      have : n.p &&& (2 ^ (NN - 256) - 1) = n.p := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
        by_cases hi : i < NN - 256
        · simp [hi]
        · simp [hi, h1 i (by omega)]
      rw [← this]; exact Nat.and_le_right
    have : 0 < 2 ^ (NN - 256) := Nat.two_pow_pos _
    omega
  have hs_eq : n.s = a.s ^^^ mz Z := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [W_s_bit htt hp_lt, Nat.testBit_xor, W_s_bit ha.tt_lt ha.p_lt]
    by_cases c1 : k < 256
    · simp only [c1, ↓reduceIte, mz_testBit_lt Z k c1, n, notW, nx, Nat.testBit_xor]
    · by_cases c2 : k < NN
      · simp only [c1, c2, ↓reduceIte, mz_testBit_mid Z k (by omega) c2, n, notW, nx, Nat.testBit_xor, Nat.testBit_shiftRight]
        rw [show 256 + (k - 256) = k by omega]
      · by_cases c3 : NN + 256 ≤ k
        · have hq : n.q = a.q ^^^ (lz Z >>> 256) := rfl
          have hsub : 256 + (k - (NN + 256)) = k - NN := by
            rw [← Nat.sub_sub]; exact Nat.add_sub_of_le (Nat.le_sub_of_add_le' c3)
          simp only [c1, c2, c3, ↓reduceIte, hq, mz_testBit_hi Z k (Nat.le_of_not_lt c2), Nat.testBit_xor, Nat.testBit_shiftRight, hsub]
        · have hklt : k - NN < 256 := by omega
          simp only [c1, c2, c3, ↓reduceIte, mz_testBit_hi Z k (by omega), lz_lo_zero Z hklt]; rfl
  refine ⟨⟨htt, hp, hq, ?_, ?_⟩, hs_eq⟩
  · rw [hs_eq]; exact Det_xor ha.det
  · rw [hs_eq, and_neg (Nat.and_self _), ha.sub_m]

lemma spW_bit {Z : ℕ} (d : Bool) {w : W} (hw : WSync Z w) (i : ℕ) :
    (spW d w).testBit i = ((lz Z).testBit (256 + i) && sepb NN d w.s (256 + i)) := by
  have hp := hw.p_bit i
  have hq := hw.q_bit i
  cases d with
  | false =>
    simp only [spW, sepb, Bool.cond_false, nx, nl, Nat.testBit_xor, Nat.testBit_and, hp, hq]
    cases w.s.testBit (256 + i) <;> cases (lz Z).testBit (256 + i) <;> cases w.s.testBit (NN + (256 + i)) <;> rfl
  | true =>
    simp only [spW, sepb, Bool.cond_true, nx, Nat.testBit_xor]
    cases hl : (lz Z).testBit (256 + i) with
    | false =>
      have hp0 : w.p.testBit i = false := by rw [hp, Nat.testBit_and, hl, Bool.and_false]
      have hq0 : w.q.testBit i = false := by
        by_contra hc; have := hw.q_sub i (by simpa using hc); rw [Nat.testBit_shiftRight, hl] at this; simp at this
      simp [hp0, hq0]
    | true =>
      rw [hp, hq, Nat.testBit_and, hl, Bool.and_true]
      cases w.s.testBit (256 + i) <;> cases w.s.testBit (NN + (256 + i)) <;> rfl

lemma covW_bit {Z : ℕ} (d : Bool) (i : ℕ) {v : List W} (hv : ∀ w ∈ v, WSync Z w) :
    (covW d v).testBit i = true ↔ ∃ w ∈ v, (spW d w).testBit i = true := by
  induction v with
  | nil => simp [covW]
  | cons w v ih =>
    change (Nat.lor (spW d w) (covW d v)).testBit i = true ↔ _
    simp [no, ih (fun x hx => hv x (by simp [hx]))]

lemma twiceRec_bit {Z : ℕ} (d : Bool) (i : ℕ) {v : List W} (hv : ∀ w ∈ v, WSync Z w)
    (h : (twiceRec d v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((spW d w).testBit i = true ∧ (spW d w').testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    have hv' : ∀ x ∈ v, WSync Z x := fun x hx => hv x (by simp [hx])
    change (Nat.lor (Nat.land (spW d w) (covW d v)) (twiceRec d v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih hv' h.2⟩
    have := (covW_bit d i hv').2 ⟨w', hw', h2⟩
    simp [h1, this] at h

def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1

lemma uq_of {Z : ℕ} {d : Bool} {i : ℕ} {v : List W} {S : Finset ℕ}
    (h : Rep v S) (hv : ∀ w ∈ v, WSync Z w) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (spW d w) (wstW d (lz Z >>> 256) v)).testBit i = true) :
    (lz Z).testBit (256 + i) = true ∧ Uq NN d S w.s (256 + i) := by
  simp only [nl, wstW, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, spW_bit d (hv w hw), Nat.testBit_shiftRight] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twiceRec d v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twiceRec_bit d i hv ht
  haveI : Std.Symm (fun w w' : W => ¬ ((spW d w).testBit i = true ∧ (spW d w').testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [spW_bit d (hv w hw), spW_bit d (hv w' hw'), hl, hs, Bool.true_and, true_and] at this
  simpa using this

def segOk (s : ℕ × ℕ) : Bool := decide (255 ≤ s.1) && decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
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
  by_contra hno; push Not at hno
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
  rw [e2] at hs; simp [Nat.testBit_zero] at hs b1 b2; omega

lemma flag_seg_sh {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ}
    (hu : ∀ i, u.testBit i = true → AA.testBit (256 + i) = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (AAS + u).testBit (s.2 - 256) = true) :
    ∃ i, s.1 < i ∧ i < s.2 ∧ 256 ≤ i ∧ u.testBit (i - 256) = true := by
  rw [Nat.add_comm] at hb
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  have hs256 : 256 ≤ s.2 := by omega
  have hsh : ((u <<< 256) + AA).testBit s.2 = true := by
    rw [AA_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, ← Nat.add_mul, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp [hs256, hb]
  have hu' : ∀ k, (u <<< 256).testBit k = true → AA.testBit k = true := by
    intro k hk
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hk
    have := hu (k - 256) hk.2
    rwa [show 256 + (k - 256) = k by omega] at this
  have h1 : (u <<< 256).testBit s.2 = false := by
    by_contra hc; have := hu' _ (by simpa using hc); rw [h.2] at this; simp at this
  have h2 : (u <<< 256).testBit s.1 = false := by
    by_contra hc; have := hu' _ (by simpa using hc); rw [h.1.2] at this; simp at this
  obtain ⟨i, a1, a2, a3⟩ := carry h.1.1.1.2 h.1.1.2 h.2 h1 h2 hsh
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at a3
  exact ⟨i, a1, a2, a3.1, a3.2⟩

lemma tag32_eq (x : ℕ) : tag32 x = x * 2 ^ 32 + x % P32 := by
  change (x <<< 32) + (x % P32) = _
  rw [Nat.shiftLeft_eq]

lemma tag32_zero_iff (x : ℕ) : tag32 x = 0 ↔ x = 0 := by
  rw [tag32_eq]
  constructor
  · intro h; omega
  · rintro rfl; simp

lemma tag32_land_gt {x y : ℕ} (h : Nat.ble (Nat.land (tag32 x) (tag32 y)) M32 = false) : x &&& y ≠ 0 := by
  rw [nl] at h
  have hgt : M32 < (tag32 x &&& tag32 y) := by
    by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h; simp at h
  have hP32 : 0 < P32 ∧ P32 < 2 ^ 32 := by unfold P32; omega
  have hM32 : M32 = 2 ^ 32 - 1 := by unfold M32; omega
  have hmod : ∀ a, a % P32 < 2 ^ 32 := fun a => lt_trans (Nat.mod_lt a hP32.1) hP32.2
  have hbit : ∀ a k, (tag32 a).testBit (32 + k) = a.testBit k := by
    intro a k; rw [tag32_eq, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ (hmod a)]
    simp [show ¬ 32 + k < 32 by omega]
  intro h0
  have hle : (tag32 x &&& tag32 y) < 2 ^ 32 := by
    have : (tag32 x &&& tag32 y) &&& M32 = tag32 x &&& tag32 y := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, hM32, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < 32
      · simp [hi]
      · simp only [hi, decide_false, Bool.and_false]
        rw [Nat.testBit_and, show i = 32 + (i - 32) by omega, hbit x, hbit y, ← Nat.testBit_and, h0]; simp
    have hle1 : tag32 x &&& tag32 y ≤ M32 := by rw [← this]; exact Nat.and_le_right
    omega
  omega

lemma tag32_refl_hit {x : ℕ} (hx : x ≠ 0) : Nat.ble (Nat.land (tag32 x) (tag32 x)) M32 = false := by
  have hM32 : M32 < 2 ^ 32 := by unfold M32; omega
  have h2 : 2 ^ 32 ≤ tag32 x := by
    rw [tag32_eq]
    have h1 : 1 * 2 ^ 32 ≤ x * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at h1
    exact le_trans h1 (Nat.le_add_right _ _)
  rw [nl, Nat.and_self]
  cases hb : Nat.ble (tag32 x) M32 with
  | false => rfl
  | true =>
    have := Nat.le_of_ble_eq_true hb
    omega

def f2Of (d : Bool) (o : ℕ) (w : W) : Option F2 :=
  if tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w) o)) HX256) = 0 ∨
     tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w) o)) HY256) = 0 then none
  else some ⟨tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w) o)) HX256),
             tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w) o)) HY256)⟩

lemma withF2_eq (d : Bool) (o : ℕ) (w : W) (skip : Bool) (k : F2 → Bool) :
    withF2 d o w skip k = match f2Of d o w with | none => skip | some f => k f := by
  unfold withF2 f2Of
  simp only [st_eq, bR]
  generalize tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w) o)) HX256) = tx
  generalize tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w) o)) HY256) = ty
  cases hx : Nat.beq tx 0 with
  | true => have hx' := Nat.eq_of_beq_eq_true hx; simp [hx']
  | false =>
    have hx' : tx ≠ 0 := fun e => by rw [e, Nat.beq_refl] at hx; simp at hx
    cases hy : Nat.beq ty 0 with
    | true => have hy' := Nat.eq_of_beq_eq_true hy; simp [hy']
    | false =>
      have hy' : ty ≠ 0 := fun e => by rw [e, Nat.beq_refl] at hy; simp at hy
      simp [hx', hy']

lemma hit_refl_of_f2Of {d : Bool} {o : ℕ} {w : W} {f : F2} (h : f2Of d o w = some f) : hit f f = true := by
  unfold f2Of at h
  by_cases h0 : tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w) o)) HX256) = 0 ∨
                tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w) o)) HY256) = 0
  · rw [if_pos h0] at h; simp at h
  · rw [if_neg h0] at h
    push Not at h0
    injection h with hf; subst hf
    have hx : (Nat.land (Nat.add AAS (Nat.land (spW d w) o)) HX256) ≠ 0 := fun e => h0.1 ((tag32_zero_iff _).2 e)
    have hy : (Nat.land (Nat.add AAS (Nat.land (spW d w) o)) HY256) ≠ 0 := fun e => h0.2 ((tag32_zero_iff _).2 e)
    simp only [hit, bR, tag32_refl_hit hx, tag32_refl_hit hy, Bool.cond_false]

lemma hit_comm (f e : F2) : hit f e = hit e f := by simp only [hit, bR, nl, Nat.and_comm]

lemma hit_spec_f2 {d : Bool} {o : ℕ} {w1 w2 : W} {f1 f2 : F2}
    (hf1 : f2Of d o w1 = some f1) (hf2 : f2Of d o w2 = some f2) (hh : hit f1 f2 = true) :
    (∃ s ∈ segsX, (Nat.add AAS (Nat.land (spW d w1) o)).testBit (s.2 - 256) = true ∧ (Nat.add AAS (Nat.land (spW d w2) o)).testBit (s.2 - 256) = true) ∧
    (∃ s ∈ segsY, (Nat.add AAS (Nat.land (spW d w1) o)).testBit (s.2 - 256) = true ∧ (Nat.add AAS (Nat.land (spW d w2) o)).testBit (s.2 - 256) = true) := by
  unfold f2Of at hf1 hf2
  by_cases c1 : tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w1) o)) HX256) = 0 ∨
                tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w1) o)) HY256) = 0
  · rw [if_pos c1] at hf1; simp at hf1
  rw [if_neg c1] at hf1; injection hf1 with e1
  by_cases c2 : tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w2) o)) HX256) = 0 ∨
                tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w2) o)) HY256) = 0
  · rw [if_pos c2] at hf2; simp at hf2
  rw [if_neg c2] at hf2; injection hf2 with e2
  rw [← e1, ← e2] at hh
  simp only [hit, bR] at hh
  cases h1 : Nat.ble (Nat.land (tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w1) o)) HX256)) (tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w2) o)) HX256))) M32 with
  | true => rw [h1] at hh; simp at hh
  | false =>
    cases h2 : Nat.ble (Nat.land (tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w1) o)) HY256)) (tag32 (Nat.land (Nat.add AAS (Nat.land (spW d w2) o)) HY256))) M32 with
    | true => rw [h1, h2] at hh; simp at hh
    | false =>
      have hx := tag32_land_gt h1
      have hy := tag32_land_gt h2
      obtain ⟨ix, hix⟩ := Nat.exists_testBit_of_ne_zero hx
      obtain ⟨iy, hiy⟩ := Nat.exists_testBit_of_ne_zero hy
      simp only [nl, Nat.testBit_and, Bool.and_eq_true] at hix hiy
      have hxb : HX.testBit (256 + ix) = true := by rw [HX_sh, Nat.testBit_shiftLeft]; simp [hix.1.2]
      have hyb : HY.testBit (256 + iy) = true := by rw [HY_sh, Nat.testBit_shiftLeft]; simp [hiy.1.2]
      rw [HX_eq] at hxb; rw [HY_eq] at hyb
      obtain ⟨sx, hsx, esx⟩ := bitsOf_bit hxb
      obtain ⟨sy, hsy, esy⟩ := bitsOf_bit hyb
      refine ⟨⟨sx, hsx, ?_, ?_⟩, ⟨sy, hsy, ?_, ?_⟩⟩
      · rw [esx, Nat.add_sub_cancel_left]; exact hix.1.1
      · rw [esx, Nat.add_sub_cancel_left]; exact hix.2.1
      · rw [esy, Nat.add_sub_cancel_left]; exact hiy.1.1
      · rw [esy, Nat.add_sub_cancel_left]; exact hiy.2.1

lemma hits_false {f : F2} {m : List F2} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma hits_true {f : F2} {m : List F2} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc; push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h

lemma rect_false {d : Bool} {o : ℕ} {v : List W} : ∀ {m : List F2},
    v.Pairwise (fun a b => ∀ fa fb, f2Of d o a = some fa → f2Of d o b = some fb → hit fb fa = false) →
    (∀ w ∈ v, ∀ fw, f2Of d o w = some fw → ∀ e ∈ m, hit fw e = false) → rect d o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    rw [List.pairwise_cons] at hp
    change withF2 d o w (rect d o v m) (fun f => Bool.rec (motive := fun _ => Bool) (rect d o v (f :: m)) true (hits f m)) = false
    rw [withF2_eq]
    cases hf : f2Of d o w with
    | none => exact ih hp.2 (fun w' hw' => hm w' (by simp [hw']))
    | some f =>
      simp only [bR, hits_false (hm w (by simp) f hf), Bool.cond_false]
      refine ih hp.2 fun w' hw' fw' hfw' e he => ?_
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact hp.1 w' hw' e fw' hf hfw'
      · exact hm w' (by simp [hw']) fw' hfw' e he

lemma app_mem {x y : List F2} {e : F2} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]

lemma app_nodup {x y : List F2} (hx : x.Nodup) (hy : y.Nodup) (hd : ∀ e ∈ x, e ∉ y) : (app x y).Nodup := by
  induction x with
  | nil => exact hy
  | cons a x ih =>
    rw [List.nodup_cons] at hx
    change (a :: app x y).Nodup
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hx.2 (fun e he => hd e (by simp [he]))⟩
    rcases app_mem.1 hmem with h1 | h2
    · exact hx.1 h1
    · exact hd a (by simp) h2

lemma le1_false {xs : List F2} (h : le1 xs = false) : ∃ a b r, xs = a :: b :: r := by
  cases xs with
  | nil => simp [le1] at h
  | cons a t =>
    cases t with
    | nil => simp [le1] at h
    | cons b r => exact ⟨a, b, r, rfl⟩

def CmOk (F : W → Option F2) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop :=
  (∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = some e ∧ col w.s = κ) ∧ (∀ e ∈ c.b, ∃ w ∈ r, F w = some e ∧ col w.s = 1 - κ)) ∧
  ((c.b = [] → ∃ x, c.a = [x]) ∧ (c.b ≠ [] → (∀ e ∈ c.a, ∃ e' ∈ c.b, hit e e' = true) ∧ (∀ e' ∈ c.b, ∃ e ∈ c.a, hit e e' = true))) ∧
  c.a.Nodup ∧ c.b.Nodup

def CmDisj (cs : List Cm) : Prop :=
  cs.Pairwise (fun c1 c2 => ∀ e1 ∈ c1.a ++ c1.b, ∀ e2 ∈ c2.a ++ c2.b, hit e1 e2 = false)

def TwoDisjEdges (F : W → Option F2) (r : List W) : Prop :=
  ∃ w1 w2 w3 w4 f1 f2 f3 f4,
    w1 ∈ r ∧ w2 ∈ r ∧ w3 ∈ r ∧ w4 ∈ r ∧
    F w1 = some f1 ∧ F w2 = some f2 ∧ F w3 = some f3 ∧ F w4 = some f4 ∧
    hit f1 f2 = true ∧ hit f3 f4 = true ∧
    w1.s ≠ w2.s ∧ w3.s ≠ w4.s ∧ w1.s ≠ w3.s ∧ w1.s ≠ w4.s ∧ w2.s ≠ w3.s ∧ w2.s ≠ w4.s

lemma starCm_false {F : W → Option F2} {r : List W} {col : ℕ → ℕ}
    (hinj : ∀ w1 ∈ r, ∀ w2 ∈ r, w1.s = w2.s → w1 = w2)
    (hrefl : ∀ w ∈ r, ∀ f, F w = some f → hit f f = true) :
    ∀ {cs : List Cm} {seen : Bool},
      (∀ c ∈ cs, CmOk F r col c) → CmDisj cs →
      (seen = true → ∃ w1 w2 f1 f2, w1 ∈ r ∧ w2 ∈ r ∧ F w1 = some f1 ∧ F w2 = some f2 ∧
        hit f1 f2 = true ∧ w1.s ≠ w2.s ∧ ∀ c ∈ cs, ∀ e ∈ c.a ++ c.b, hit f1 e = false ∧ hit f2 e = false) →
      starCm cs seen = false → TwoDisjEdges F r := by
  intro cs
  induction cs with
  | nil => intro seen _ _ _ h; simp [starCm] at h
  | cons c cs ih =>
    intro seen hok hdisj hseen h
    have hc := hok c (by simp)
    have hcs : ∀ c' ∈ cs, CmOk F r col c' := fun c' h' => hok c' (by simp [h'])
    rw [CmDisj, List.pairwise_cons] at hdisj
    have hspec : starCm (c :: cs) seen = match c.b with
        | [] => starCm cs seen
        | _ :: t => bif seen then false else bif le1 c.a then starCm cs true else match t with | [] => starCm cs true | _ :: _ => false := by
      rcases c with ⟨ca, cb⟩
      cases cb with
      | nil => rfl
      | cons b1 tb =>
        change (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (List.rec (motive := fun _ => Bool) (starCm cs true) (fun _ _ _ => false) tb)
            (starCm cs true) (le1 ca))
          false seen : Bool) = _
        rw [bR, bR]; cases tb <;> rfl
    rw [hspec] at h
    cases hb : c.b with
    | nil =>
      rw [hb] at h
      exact ih hcs hdisj.2 (fun hs => by
        obtain ⟨w1, w2, f1, f2, q1, q2, q3, q4, q5, q6, q7⟩ := hseen hs
        exact ⟨w1, w2, f1, f2, q1, q2, q3, q4, q5, q6, fun c' hc' => q7 c' (by simp [hc'])⟩) h
    | cons b1 tb =>
      rw [hb] at h
      have hcb_ne : c.b ≠ [] := by simp [hb]
      obtain ⟨⟨κ, hκ, hca, hcb⟩, ⟨_, hconn⟩, hnda, hndb⟩ := hc
      obtain ⟨hconnA, hconnB⟩ := hconn hcb_ne
      have hne_col : ∀ {w1 w2 : W}, col w1.s = κ → col w2.s = 1 - κ → w1.s ≠ w2.s := fun c1 c2 e => by rw [e] at c1; omega
      have hne_f : ∀ {w1 w2 : W} {e1 e2 : F2}, w1 ∈ r → w2 ∈ r → F w1 = some e1 → F w2 = some e2 → e1 ≠ e2 → w1.s ≠ w2.s := by
        intro w1 w2 e1 e2 hw1 hw2 q1 q2 he hs
        have := hinj w1 hw1 w2 hw2 hs; subst this
        rw [q1] at q2; exact he (Option.some.inj q2)
      cases seen with
      | true =>
        obtain ⟨w1, w2, f1, f2, hw1, hw2, hf1, hf2, hh12, hne12, hdis⟩ := hseen rfl
        have hb1 : b1 ∈ c.b := by simp [hb]
        obtain ⟨ea, hea, hhe⟩ := hconnB b1 hb1
        obtain ⟨w3, hw3, hf3, hc3⟩ := hca ea hea
        obtain ⟨w4, hw4, hf4, hc4⟩ := hcb b1 hb1
        have hda := hdis c (by simp) ea (List.mem_append_left _ hea)
        have hdb := hdis c (by simp) b1 (List.mem_append_right _ hb1)
        have n13 : f1 ≠ ea := fun e => by rw [← e, hrefl w1 hw1 f1 hf1] at hda; simp at hda
        have n14 : f1 ≠ b1 := fun e => by rw [← e, hrefl w1 hw1 f1 hf1] at hdb; simp at hdb
        have n23 : f2 ≠ ea := fun e => by rw [← e, hrefl w2 hw2 f2 hf2] at hda; simp at hda
        have n24 : f2 ≠ b1 := fun e => by rw [← e, hrefl w2 hw2 f2 hf2] at hdb; simp at hdb
        exact ⟨w1, w2, w3, w4, f1, f2, ea, b1, hw1, hw2, hw3, hw4, hf1, hf2, hf3, hf4, hh12, hhe,
          hne12, hne_col hc3 hc4, hne_f hw1 hw3 hf1 hf3 n13, hne_f hw1 hw4 hf1 hf4 n14,
          hne_f hw2 hw3 hf2 hf3 n23, hne_f hw2 hw4 hf2 hf4 n24⟩
      | false =>
        simp only [Bool.cond_false] at h
        have rec_seen : starCm cs true = false → TwoDisjEdges F r := fun hst => by
          refine ih hcs hdisj.2 (fun _ => ?_) hst
          have hb1 : b1 ∈ c.b := by simp [hb]
          obtain ⟨ea, hea, hhe⟩ := hconnB b1 hb1
          obtain ⟨w1, hw1, hf1, hc1⟩ := hca ea hea
          obtain ⟨w2, hw2, hf2, hc2⟩ := hcb b1 hb1
          exact ⟨w1, w2, ea, b1, hw1, hw2, hf1, hf2, hhe, hne_col hc1 hc2, fun c' hc' e he =>
            ⟨hdisj.1 c' hc' ea (List.mem_append_left _ hea) e he,
             hdisj.1 c' hc' b1 (List.mem_append_right _ hb1) e he⟩⟩
        cases hla : le1 c.a with
        | true => rw [hla, Bool.cond_true] at h; exact rec_seen h
        | false =>
          rw [hla, Bool.cond_false] at h
          cases tb with
          | nil => exact rec_seen h
          | cons b2 tb2 =>
            obtain ⟨a1, a2, ta, ha_eq⟩ := le1_false hla
            have ha1 : a1 ∈ c.a := by simp [ha_eq]
            have ha2 : a2 ∈ c.a := by simp [ha_eq]
            have hne_a : a1 ≠ a2 := by rw [ha_eq, List.nodup_cons] at hnda; intro e; exact hnda.1 (by simp [e])
            have hb1 : b1 ∈ c.b := by simp [hb]
            have hb2 : b2 ∈ c.b := by simp [hb]
            have hne_b : b1 ≠ b2 := by rw [hb, List.nodup_cons] at hndb; intro e; exact hndb.1 (by simp [e])
            obtain ⟨y1, hy1, h1⟩ := hconnA a1 ha1
            obtain ⟨y2, hy2, h2⟩ := hconnA a2 ha2
            have mkPair : ∀ {p1 p2 q1 q2 : F2}, p1 ∈ c.a → p2 ∈ c.a → q1 ∈ c.b → q2 ∈ c.b →
                p1 ≠ p2 → q1 ≠ q2 → hit p1 q1 = true → hit p2 q2 = true → TwoDisjEdges F r := by
              intro p1 p2 q1 q2 hp1 hp2 hq1 hq2 hnp hnq hh1 hh2
              obtain ⟨w1, hw1, hf1, hc1⟩ := hca p1 hp1
              obtain ⟨w2, hw2, hf2, hc2⟩ := hcb q1 hq1
              obtain ⟨w3, hw3, hf3, hc3⟩ := hca p2 hp2
              obtain ⟨w4, hw4, hf4, hc4⟩ := hcb q2 hq2
              exact ⟨w1, w2, w3, w4, p1, q1, p2, q2, hw1, hw2, hw3, hw4, hf1, hf2, hf3, hf4, hh1, hh2,
                hne_col hc1 hc2, hne_col hc3 hc4, hne_f hw1 hw3 hf1 hf3 hnp, hne_col hc1 hc4,
                (hne_col hc3 hc2).symm, hne_f hw2 hw4 hf2 hf4 hnq⟩
            by_cases hy12 : y1 = y2
            · obtain ⟨y3, hy3, hne_y13⟩ : ∃ y3 ∈ c.b, y1 ≠ y3 := by
                by_cases e : y1 = b1
                · exact ⟨b2, hb2, by rw [e]; exact hne_b⟩
                · exact ⟨b1, hb1, e⟩
              obtain ⟨x3, hx3, h3⟩ := hconnB y3 hy3
              by_cases hx13 : a1 = x3
              · subst hx13; exact mkPair ha1 ha2 hy3 hy2 hne_a (by rw [← hy12]; exact hne_y13.symm) h3 h2
              · exact mkPair ha1 hx3 hy1 hy3 hx13 hne_y13 h1 h3
            · exact mkPair ha1 ha2 hy1 hy2 hne_a hy12 h1 h2

lemma bipStar_sound {o : ℕ} {col : ℕ → ℕ} :
    ∀ (v r : List W) (cs : List Cm),
      (∀ w ∈ v, col w.s ≤ 1) →
      (∀ w1 ∈ v ++ r, ∀ w2 ∈ v ++ r, w1.s = w2.s → w1 = w2) →
      (∀ c ∈ cs, CmOk (f2Of false o) r col c) → CmDisj cs →
      (∀ w ∈ v, ∀ w' ∈ r, ∀ f f', f2Of false o w = some f → f2Of false o w' = some f' → hit f f' = true → col w.s ≠ col w'.s) →
      v.Pairwise (fun a b => ∀ fa fb, f2Of false o a = some fa → f2Of false o b = some fb → hit fb fa = true → col b.s ≠ col a.s) →
      ∃ y, (∀ F : ℕ → Bool, bipStar o v F cs = F y) ∧ (y = 0 ∨ (y = 1 ∧ TwoDisjEdges (f2Of false o) (v ++ r))) := by
  intro v
  induction v with
  | nil =>
    intro r cs _ hinj hcs hcsd _ _
    cases hst : starCm cs false with
    | true => exact ⟨0, fun F => by change (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (starCm cs false)) = F 0; rw [hst], Or.inl rfl⟩
    | false =>
      refine ⟨1, fun F => by change (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (starCm cs false)) = F 1; rw [hst], Or.inr ⟨rfl, ?_⟩⟩
      exact starCm_false (r := r) (col := col) (fun w1 h1 w2 h2 => hinj w1 h1 w2 h2) (fun w _ f hf => hit_refl_of_f2Of hf) hcs hcsd (by simp) hst
  | cons w v ih =>
    intro r cs h1 hinj h2 h2d h3 h4
    rw [List.pairwise_cons] at h4
    have hinj' : ∀ w1 ∈ v ++ (w :: r), ∀ w2 ∈ v ++ (w :: r), w1.s = w2.s → w1 = w2 := by
      intro w1 hw1 w2 hw2
      have m1 : w1 ∈ (w :: v) ++ r := by simp at hw1 ⊢; tauto
      have m2 : w2 ∈ (w :: v) ++ r := by simp at hw2 ⊢; tauto
      exact hinj w1 m1 w2 m2
    have lift2 : TwoDisjEdges (f2Of false o) (v ++ (w :: r)) → TwoDisjEdges (f2Of false o) ((w :: v) ++ r) := by
      rintro ⟨w1, w2, w3, w4, f1, f2, f3, f4, q1, q2, q3, q4, rest⟩
      have mv : ∀ x, x ∈ v ++ (w :: r) → x ∈ (w :: v) ++ r := fun x hx => by simp at hx ⊢; tauto
      exact ⟨w1, w2, w3, w4, f1, f2, f3, f4, mv _ q1, mv _ q2, mv _ q3, mv _ q4, rest⟩
    have hw1 : col w.s ≤ 1 := h1 w (by simp)
    cases hf : f2Of false o w with
    | none =>
      have eqF : ∀ F : ℕ → Bool, bipStar o (w :: v) F cs = bipStar o v F cs := fun F => by
        change withF2 false o w (bipStar o v F cs) (fun f => joinP (bipStar o v F) f cs [f] [] []) = _; rw [withF2_eq, hf]
      have liftC : ∀ c ∈ cs, CmOk (f2Of false o) (w :: r) col c := fun c hc => by
        obtain ⟨⟨κ, hκ, ha, hb⟩, hrest⟩ := h2 c hc
        exact ⟨⟨κ, hκ, fun e he => by obtain ⟨x, hx, r1⟩ := ha e he; exact ⟨x, by simp [hx], r1⟩,
                      fun e he => by obtain ⟨x, hx, r1⟩ := hb e he; exact ⟨x, by simp [hx], r1⟩⟩, hrest⟩
      obtain ⟨y, hyF, hy2⟩ := ih (w :: r) cs (fun x hx => h1 x (by simp [hx])) hinj' liftC h2d (fun x hx w' hw' => by
        simp only [List.mem_cons] at hw'; rcases hw' with rfl | hw'
        · exact fun fx fw' _ hfw' => by rw [hf] at hfw'; simp at hfw'
        · exact h3 x (by simp [hx]) w' hw') h4.2
      exact ⟨y, fun F => by rw [eqF, hyF], hy2.imp id fun ⟨e1, e2⟩ => ⟨e1, lift2 e2⟩⟩
    | some f =>
      have hex : ∃ cs', (∀ F : ℕ → Bool, joinP (bipStar o v F) f cs [f] [] [] = bipStar o v F cs') ∧
          (∀ c ∈ cs', CmOk (f2Of false o) (w :: r) col c) ∧ CmDisj cs' := by
        have hstep : ∀ (cs0 : List Cm) (S O : List F2) (Q : List Cm),
            (∀ c ∈ cs0, CmOk (f2Of false o) r col c) → CmDisj cs0 →
            (∀ c ∈ Q, CmOk (f2Of false o) (w :: r) col c) → CmDisj Q →
            (∀ c1 ∈ cs0, ∀ c2 ∈ Q, ∀ e1 ∈ c1.a ++ c1.b, ∀ e2 ∈ c2.a ++ c2.b, hit e1 e2 = false) →
            (∀ e ∈ S, ∃ w' ∈ w :: r, f2Of false o w' = some e ∧ col w'.s = col w.s) →
            (∀ e ∈ O, ∃ w' ∈ w :: r, f2Of false o w' = some e ∧ col w'.s = 1 - col w.s) →
            S.Nodup → O.Nodup → f ∈ S →
            (O = [] → S = [f]) →
            (O ≠ [] → (∀ e ∈ S, ∃ e' ∈ O, hit e e' = true) ∧ (∀ e' ∈ O, ∃ e ∈ S, hit e e' = true)) →
            (∀ c ∈ cs0, ∀ e1 ∈ c.a ++ c.b, (∀ e2 ∈ O, hit e1 e2 = false) ∧ (∀ e2 ∈ S, e2 ≠ f → hit e1 e2 = false)) →
            (∀ c ∈ Q, ∀ e1 ∈ c.a ++ c.b, ∀ e2 ∈ S ++ O, hit e1 e2 = false) →
            ∃ cs', (∀ k : List Cm → Bool, joinP k f cs0 S O Q = k cs') ∧ (∀ c ∈ cs', CmOk (f2Of false o) (w :: r) col c) ∧ CmDisj cs' := by
          intro cs0
          induction cs0 with
          | nil =>
            intro S O Q _ _ hQ hQd _ hS hO hSnd hOnd hfS hO0 hO1 _ hQSO
            refine ⟨⟨S, O⟩ :: Q, fun _ => rfl, ?_, ?_⟩
            · intro c hc; simp only [List.mem_cons] at hc
              rcases hc with rfl | hc
              · exact ⟨⟨col w.s, hw1, hS, hO⟩, ⟨fun h0 => ⟨f, hO0 h0⟩, hO1⟩, hSnd, hOnd⟩
              · exact hQ c hc
            · rw [CmDisj, List.pairwise_cons]
              exact ⟨fun c2 hc2 e1 he1 e2 he2 => by rw [hit_comm]; exact hQSO c2 hc2 e2 he2 e1 he1, hQd⟩
          | cons c cs0 ih0 =>
            intro S O Q hcs0 hcsd0 hQ hQd hcsQ hS hO hSnd hOnd hfS hO0 hO1 hcsSO hQSO
            have hc := hcs0 c (by simp)
            have hcs' : ∀ c' ∈ cs0, CmOk (f2Of false o) r col c' := fun c' h' => hcs0 c' (by simp [h'])
            rw [CmDisj, List.pairwise_cons] at hcsd0
            obtain ⟨⟨κ, hκ, ha, hb⟩, ⟨hcb0, hcb1⟩, hnda, hndb⟩ := hc
            have hA : hits f c.a = true → κ = 1 - col w.s := by
              intro h; obtain ⟨x, hx, hhx⟩ := hits_true h; obtain ⟨w', hw', hf', hc'⟩ := ha x hx
              have := h3 w (by simp) w' hw' f x hf hf' hhx; omega
            have hB : hits f c.b = true → κ = col w.s := by
              intro h; obtain ⟨x, hx, hhx⟩ := hits_true h; obtain ⟨w', hw', hf', hc'⟩ := hb x hx
              have := h3 w (by simp) w' hw' f x hf hf' hhx; omega
            have up : ∀ {κ' : ℕ} {L : List F2}, (∀ e ∈ L, ∃ w' ∈ r, f2Of false o w' = some e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, f2Of false o w' = some e ∧ col w'.s = κ' := by
              intro κ' L h e he; obtain ⟨w', h1, h2⟩ := h e he; exact ⟨w', by simp [h1], h2⟩
            have hc_refl : ∀ e ∈ c.a ++ c.b, hit e e = true := by
              intro e he; rw [List.mem_append] at he
              rcases he with ha' | hb'
              · obtain ⟨w', _, hf', _⟩ := ha e ha'; exact hit_refl_of_f2Of hf'
              · obtain ⟨w', _, hf', _⟩ := hb e hb'; exact hit_refl_of_f2Of hf'
            have hcs_so : ∀ c' ∈ cs0, ∀ e1 ∈ c'.a ++ c'.b, ∀ e2 ∈ c.a ++ c.b, hit e1 e2 = false := fun c' hc' e1 he1 e2 he2 => by
              rw [hit_comm]; exact hcsd0.1 c' hc' e2 he2 e1 he1
            have hdisjO : ∀ e ∈ c.a ++ c.b, e ∉ O := fun e he hm => by
              have := (hcsSO c (by simp) e he).1 e hm; rw [hc_refl e he] at this; simp at this
            have hnohit_mem : ∀ {L : List F2}, hits f L = false → ∀ e ∈ L, hit f e = false := by
              intro L hnh e he
              induction L with
              | nil => simp at he
              | cons a t ihL =>
                change (Bool.rec (motive := fun _ => Bool) (hits f t) true (hit f a) : Bool) = false at hnh
                rw [bR] at hnh; simp only [List.mem_cons] at he
                rcases he with rfl | he
                · revert hnh; cases hit f e <;> simp
                · exact ihL (by revert hnh; cases hits f t <;> simp) he
            have hdisjS_of_nohit : ∀ {L : List F2}, (∀ e ∈ L, e ∈ c.a ++ c.b) → hits f L = false → ∀ e ∈ L, e ∉ S := by
              intro L hsub hnh e he hm
              by_cases hef : e = f
              · subst hef; have := hnohit_mem hnh e he; rw [hc_refl e (hsub e he)] at this; simp at this
              · have := (hcsSO c (by simp) e (hsub e he)).2 e hm hef; rw [hc_refl e (hsub e he)] at this; simp at this
            have hconn_old : ∀ {S' O' : List F2}, (∀ e ∈ S, e ∈ S') → (∀ e ∈ O, e ∈ O') →
                (∃ e' ∈ O', hit f e' = true) →
                (∀ e ∈ S, ∃ e' ∈ O', hit e e' = true) ∧ (∀ e' ∈ O, ∃ e ∈ S', hit e e' = true) := by
              intro S' O' hSS hOO hfO
              by_cases hO_eq : O = []
              · have hSf := hO0 hO_eq; subst hSf; subst hO_eq
                exact ⟨fun e he => by simp only [List.mem_singleton] at he; subst he; exact hfO, by simp⟩
              · obtain ⟨c1, c2⟩ := hO1 hO_eq
                exact ⟨fun e he => by obtain ⟨e', he', hh'⟩ := c1 e he; exact ⟨e', hOO e' he', hh'⟩,
                       fun e' he' => by obtain ⟨e, he, hh'⟩ := c2 e' he'; exact ⟨e, hSS e he, hh'⟩⟩
            have stepEq : ∀ k : List Cm → Bool, joinP k f (c :: cs0) S O Q =
                bif hits f c.a then (bif hits f c.b then false else joinP k f cs0 (app c.b S) (app c.a O) Q)
                else (bif hits f c.b then joinP k f cs0 (app c.a S) (app c.b O) Q else joinP k f cs0 S O (c :: Q)) := fun k => by
              change (Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) (joinP k f cs0 S O (c :: Q)) (joinP k f cs0 (app c.a S) (app c.b O) Q) (hits f c.b))
                (Bool.rec (motive := fun _ => Bool) (joinP k f cs0 (app c.b S) (app c.a O) Q) false (hits f c.b)) (hits f c.a) : Bool) = _
              rw [bR, bR, bR]
            cases ha1 : hits f c.a with
            | true =>
              have k1 := hA ha1
              cases hb1 : hits f c.b with
              | true => have k2 := hB hb1; omega
              | false =>
                obtain ⟨a0, ha0, hfa0⟩ := hits_true ha1
                have hSnd' := app_nodup hndb hSnd (hdisjS_of_nohit (fun e he => List.mem_append_right _ he) hb1)
                have hOnd' := app_nodup hnda hOnd (fun e he => hdisjO e (List.mem_append_left _ he))
                have hO'ne : app c.a O ≠ [] := fun e0 => by have hmem : a0 ∈ app c.a O := app_mem.2 (Or.inl ha0); rw [e0] at hmem; simp at hmem
                obtain ⟨cs', hcs'eq, hcs'ok, hcs'd⟩ := ih0 (app c.b S) (app c.a O) Q hcs' hcsd0.2 hQ hQd (fun c1 hc1 => hcsQ c1 (by simp [hc1]))
                  (fun e he => (app_mem.1 he).elim (fun h => by obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩) (hS e))
                  (fun e he => (app_mem.1 he).elim (fun h => by obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩) (hO e))
                  hSnd' hOnd' (app_mem.2 (Or.inr hfS)) (fun h0 => absurd h0 hO'ne)
                  (fun _ => by
                    obtain ⟨hSo, hOo⟩ := hconn_old (fun e he => app_mem.2 (Or.inr he)) (fun e he => app_mem.2 (Or.inr he)) ⟨a0, app_mem.2 (Or.inl ha0), hfa0⟩
                    refine ⟨fun e he => ?_, fun e' he' => ?_⟩
                    · rcases app_mem.1 he with h | h
                      · have hcne : c.b ≠ [] := fun e0 => by rw [e0] at h; simp at h
                        obtain ⟨e', he', hh'⟩ := (hcb1 hcne).2 e h
                        exact ⟨e', app_mem.2 (Or.inl he'), by rw [hit_comm]; exact hh'⟩
                      · exact hSo e h
                    · rcases app_mem.1 he' with h | h
                      · by_cases hcb0' : c.b = []
                        · obtain ⟨x, hx⟩ := hcb0 hcb0'; rw [hx, List.mem_singleton] at h ha0; subst h; subst ha0
                          exact ⟨f, app_mem.2 (Or.inr hfS), hfa0⟩
                        · obtain ⟨e, he, hh'⟩ := (hcb1 hcb0').1 e' h
                          exact ⟨e, app_mem.2 (Or.inl he), by rw [hit_comm]; exact hh'⟩
                      · exact hOo e' h)
                  (fun c' hc' e1 he1 => ⟨
                    fun e2 he2 => (app_mem.1 he2).elim (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_left _ h)) (fun h => (hcsSO c' (by simp [hc']) e1 he1).1 e2 h),
                    fun e2 he2 hnef => (app_mem.1 he2).elim (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_right _ h)) (fun h => (hcsSO c' (by simp [hc']) e1 he1).2 e2 h hnef)⟩)
                  (fun c' hc' e1 he1 e2 he2 => by
                    rw [List.mem_append] at he2
                    rcases he2 with h | h <;> rcases app_mem.1 h with h' | h'
                    · rw [hit_comm]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_right _ h') e1 he1
                    · exact hQSO c' hc' e1 he1 e2 (List.mem_append_left _ h')
                    · rw [hit_comm]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_left _ h') e1 he1
                    · exact hQSO c' hc' e1 he1 e2 (List.mem_append_right _ h'))
                exact ⟨cs', fun k => by rw [stepEq, ha1, hb1]; exact hcs'eq k, hcs'ok, hcs'd⟩
            | false =>
              cases hb1 : hits f c.b with
              | true =>
                have k2 := hB hb1
                obtain ⟨b0, hb0, hfb0⟩ := hits_true hb1
                have hcne : c.b ≠ [] := fun e0 => by rw [e0] at hb0; simp at hb0
                have hSnd' := app_nodup hnda hSnd (hdisjS_of_nohit (fun e he => List.mem_append_left _ he) ha1)
                have hOnd' := app_nodup hndb hOnd (fun e he => hdisjO e (List.mem_append_right _ he))
                have hO'ne : app c.b O ≠ [] := fun e0 => by have hmem : b0 ∈ app c.b O := app_mem.2 (Or.inl hb0); rw [e0] at hmem; simp at hmem
                obtain ⟨cs', hcs'eq, hcs'ok, hcs'd⟩ := ih0 (app c.a S) (app c.b O) Q hcs' hcsd0.2 hQ hQd (fun c1 hc1 => hcsQ c1 (by simp [hc1]))
                  (fun e he => (app_mem.1 he).elim (fun h => by obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩) (hS e))
                  (fun e he => (app_mem.1 he).elim (fun h => by obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩) (hO e))
                  hSnd' hOnd' (app_mem.2 (Or.inr hfS)) (fun h0 => absurd h0 hO'ne)
                  (fun _ => by
                    obtain ⟨hSo, hOo⟩ := hconn_old (fun e he => app_mem.2 (Or.inr he)) (fun e he => app_mem.2 (Or.inr he)) ⟨b0, app_mem.2 (Or.inl hb0), hfb0⟩
                    refine ⟨fun e he => ?_, fun e' he' => ?_⟩
                    · rcases app_mem.1 he with h | h
                      · obtain ⟨e', he', hh'⟩ := (hcb1 hcne).1 e h; exact ⟨e', app_mem.2 (Or.inl he'), hh'⟩
                      · exact hSo e h
                    · rcases app_mem.1 he' with h | h
                      · obtain ⟨e, he, hh'⟩ := (hcb1 hcne).2 e' h; exact ⟨e, app_mem.2 (Or.inl he), hh'⟩
                      · exact hOo e' h)
                  (fun c' hc' e1 he1 => ⟨
                    fun e2 he2 => (app_mem.1 he2).elim (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_right _ h)) (fun h => (hcsSO c' (by simp [hc']) e1 he1).1 e2 h),
                    fun e2 he2 hnef => (app_mem.1 he2).elim (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_left _ h)) (fun h => (hcsSO c' (by simp [hc']) e1 he1).2 e2 h hnef)⟩)
                  (fun c' hc' e1 he1 e2 he2 => by
                    rw [List.mem_append] at he2
                    rcases he2 with h | h <;> rcases app_mem.1 h with h' | h'
                    · rw [hit_comm]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_left _ h') e1 he1
                    · exact hQSO c' hc' e1 he1 e2 (List.mem_append_left _ h')
                    · rw [hit_comm]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_right _ h') e1 he1
                    · exact hQSO c' hc' e1 he1 e2 (List.mem_append_right _ h'))
                exact ⟨cs', fun k => by rw [stepEq, ha1, hb1]; exact hcs'eq k, hcs'ok, hcs'd⟩
              | false =>
                obtain ⟨cs', hcs'eq, hcs'ok, hcs'd⟩ := ih0 S O (c :: Q) hcs' hcsd0.2
                  (fun c' hc' => (List.mem_cons.1 hc').elim (fun e => e ▸ ⟨⟨κ, hκ, up ha, up hb⟩, ⟨hcb0, hcb1⟩, hnda, hndb⟩) (hQ c'))
                  (by rw [CmDisj, List.pairwise_cons]; exact ⟨fun c2 hc2 => hcsQ c (by simp) c2 hc2, hQd⟩)
                  (fun c1 hc1 c2 hc2 => (List.mem_cons.1 hc2).elim (fun e => e ▸ hcs_so c1 hc1) (hcsQ c1 (by simp [hc1]) c2))
                  hS hO hSnd hOnd hfS hO0 hO1 (fun c' hc' => hcsSO c' (by simp [hc']))
                  (fun c' hc' e1 he1 e2 he2 => by
                    simp only [List.mem_cons] at hc'; rcases hc' with rfl | hc'
                    · rw [List.mem_append] at he2
                      rcases he2 with hS2 | hO2
                      · by_cases hef : e2 = f
                        · subst hef; rw [hit_comm, List.mem_append] at *; rcases he1 with ha' | hb'
                          · exact hnohit_mem ha1 e1 ha'
                          · exact hnohit_mem hb1 e1 hb'
                        · exact (hcsSO c' (by simp) e1 he1).2 e2 hS2 hef
                      · exact (hcsSO c' (by simp) e1 he1).1 e2 hO2
                    · exact hQSO c' hc' e1 he1 e2 he2)
                exact ⟨cs', fun k => by rw [stepEq, ha1, hb1]; exact hcs'eq k, hcs'ok, hcs'd⟩
        obtain ⟨cs', hcs'eq, hcs'ok, hcs'd⟩ := hstep cs [f] [] [] h2 h2d (by simp) (by simp [CmDisj]) (by simp)
          (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨w, by simp, hf, rfl⟩)
          (by simp) (List.nodup_singleton f) List.nodup_nil (by simp) (fun _ => rfl) (by simp)
          (fun _ _ _ _ => ⟨by simp, fun e2 he2 hne => by simp only [List.mem_singleton] at he2; exact absurd he2 hne⟩)
          (by simp)
        exact ⟨cs', fun F => hcs'eq (bipStar o v F), hcs'ok, hcs'd⟩
      obtain ⟨cs', hcs'eq, hcs'ok, hcs'd⟩ := hex
      obtain ⟨y, hyF, hy2⟩ := ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hinj' hcs'ok hcs'd
        (fun x hx w' hw' => by
          simp only [List.mem_cons] at hw'; rcases hw' with rfl | hw'
          · exact fun fx fw' hfx hfw' hh' => h4.1 x hx fw' fx hfw' hfx hh'
          · exact h3 x (by simp [hx]) w' hw') h4.2
      refine ⟨y, fun F => ?_, hy2.imp id fun ⟨e1, e2⟩ => ⟨e1, lift2 e2⟩⟩
      change withF2 false o w (bipStar o v F cs) (fun f0 => joinP (bipStar o v F) f0 cs [f0] [] []) = F y
      rw [withF2_eq, hf]; dsimp only; rw [hcs'eq, hyF]

lemma fltHitK_eq (f : F2) (m : List F2) : ∀ k, fltHitK f m k = k (m.filter (hit f)) := by
  induction m with
  | nil => intro k; rfl
  | cons e m ih =>
    intro k
    change (Bool.rec (motive := fun _ => Bool) (fltHitK f m k) (fltHitK f m (fun r => k (e :: r))) (hit f e)) = _
    rw [bR, ih, ih, List.filter_cons]
    cases hit f e <;> rfl

lemma filter_filterMap {α β : Type} (F : α → Option β) (p : β → Bool) (ws : List α) :
    (ws.filterMap F).filter p = (ws.filter (fun w => match F w with | none => false | some e => p e)).filterMap F := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases h : F w with
    | none => simp [List.filterMap_cons, h, ih]
    | some e => cases hp : p e <;> simp [List.filterMap_cons, h, hp, ih]

lemma anyE_false_fm {F : W → Option F2} : ∀ {ws : List W},
    ws.Pairwise (fun a b => ∀ fa fb, F a = some fa → F b = some fb → hit fa fb = false) →
    anyE (ws.filterMap F) = false := by
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons w t ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    cases hfw : F w with
    | none => simp only [List.filterMap_cons, hfw]; exact ih hp.2
    | some f =>
      simp only [List.filterMap_cons, hfw]
      cases hm : t.filterMap F with
      | nil => rfl
      | cons f1 t1 =>
        change (Bool.rec (motive := fun _ => Bool) (anyE (f1 :: t1)) true (hits f (f1 :: t1))) = false
        rw [bR]
        have hnh : hits f (f1 :: t1) = false := by
          refine hits_false fun e he => ?_
          rw [← hm, List.mem_filterMap] at he
          obtain ⟨w', hw', hfw'⟩ := he
          exact hp.1 w' hw' f e hfw hfw'
        rw [hnh, Bool.cond_false, ← hm]
        exact ih hp.2

lemma hasK3_false_fm {F : W → Option F2} {col : W → ℕ} {c0 : ℕ} (hc0 : c0 < 3) :
    ∀ {ws : List W},
      (∀ w ∈ ws, col w < 3 ∧ col w ≠ c0) →
      ws.Pairwise (fun a b => ∀ fa fb, F a = some fa → F b = some fb → hit fa fb = true → col a ≠ col b) →
      hasK3 (ws.filterMap F) = false := by
  intro ws
  induction ws with
  | nil => intros; rfl
  | cons w t ih =>
    intro hc hpw
    rw [List.pairwise_cons] at hpw
    have hc_t : ∀ x ∈ t, col x < 3 ∧ col x ≠ c0 := fun x hx => hc x (by simp [hx])
    have hcw := hc w (by simp)
    cases hfw : F w with
    | none => simp only [List.filterMap_cons, hfw]; exact ih hc_t hpw.2
    | some f =>
      simp only [List.filterMap_cons, hfw]
      cases hm : t.filterMap F with
      | nil => rfl
      | cons f1 t1 =>
        cases t1 with
        | nil => rfl
        | cons f2 t2 =>
          change (Bool.rec (motive := fun _ => Bool) (hasK3 (f1 :: f2 :: t2)) true (fltHitK f (f1 :: f2 :: t2) anyE)) = false
          have ha : anyE ((t.filterMap F).filter (hit f)) = false := by
            rw [filter_filterMap]
            refine anyE_false_fm ((hpw.2.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab fa fb hfa hfb => ?_)
            have ha' := List.mem_filter.1 ha
            have hb' := List.mem_filter.1 hb
            simp only [hfa] at ha'
            simp only [hfb] at hb'
            have hca := hc_t a ha'.1
            have hcb := hc_t b hb'.1
            have hwa : col w ≠ col a := hpw.1 a ha'.1 f fa hfw hfa ha'.2
            have hwb : col w ≠ col b := hpw.1 b hb'.1 f fb hfw hfb hb'.2
            cases hh : hit fa fb with
            | false => rfl
            | true => have := hab fa fb hfa hfb hh; omega
          rw [bR, fltHitK_eq, ← hm, ha, Bool.cond_false]
          exact ih hc_t hpw.2

lemma hasK4Inc_false_fm {o : ℕ} {col : W → ℕ} :
    ∀ {v accW : List W},
      (∀ w ∈ v ++ accW, col w < 3) →
      v.Pairwise (fun a b => ∀ fa fb, f2Of false o a = some fa → f2Of false o b = some fb → hit fb fa = true → col b ≠ col a) →
      accW.Pairwise (fun a b => ∀ fa fb, f2Of false o a = some fa → f2Of false o b = some fb → hit fa fb = true → col a ≠ col b) →
      (∀ w ∈ v, ∀ w' ∈ accW, ∀ fw fw', f2Of false o w = some fw → f2Of false o w' = some fw' → hit fw fw' = true → col w ≠ col w') →
      hasK4Inc o v (accW.filterMap (f2Of false o)) = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro accW hc hpv hpa hva
    rw [List.pairwise_cons] at hpv
    have hcw : col w < 3 := hc w (by simp)
    have hc' : ∀ x ∈ v ++ (w :: accW), col x < 3 := fun x hx => hc x (by simp at hx ⊢; tauto)
    have hpa' : (w :: accW).Pairwise (fun a b => ∀ fa fb, f2Of false o a = some fa → f2Of false o b = some fb → hit fa fb = true → col a ≠ col b) :=
      List.pairwise_cons.2 ⟨hva w (by simp), hpa⟩
    have hva' : ∀ x ∈ v, ∀ w' ∈ w :: accW, ∀ fx fw', f2Of false o x = some fx → f2Of false o w' = some fw' → hit fx fw' = true → col x ≠ col w' := by
      intro x hx w' hw' fx fw' hfx hfw' hh
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact hpv.1 x hx fw' fx hfw' hfx hh
      · exact hva x (by simp [hx]) w' hw' fx fw' hfx hfw' hh
    have hstep : hasK4Inc o (w :: v) (accW.filterMap (f2Of false o)) =
        withF2 false o w (hasK4Inc o v (accW.filterMap (f2Of false o))) (fun f =>
          List.rec (motive := fun _ => Bool) (hasK4Inc o v (f :: accW.filterMap (f2Of false o))) (fun _ t1 _ =>
            List.rec (motive := fun _ => Bool) (hasK4Inc o v (f :: accW.filterMap (f2Of false o))) (fun _ t2 _ =>
              List.rec (motive := fun _ => Bool) (hasK4Inc o v (f :: accW.filterMap (f2Of false o))) (fun _ _ _ =>
                Bool.rec (motive := fun _ => Bool) (hasK4Inc o v (f :: accW.filterMap (f2Of false o))) true (fltHitK f (accW.filterMap (f2Of false o)) hasK3)) t2) t1) (accW.filterMap (f2Of false o))) := rfl
    rw [hstep, withF2_eq]
    cases hf : f2Of false o w with
    | none =>
      exact ih (fun x hx => hc x (by simp at hx ⊢; tauto)) hpv.2 hpa (fun x hx => hva x (by simp [hx]))
    | some f =>
      dsimp only
      have hpush : f :: accW.filterMap (f2Of false o) = (w :: accW).filterMap (f2Of false o) := by
        simp [List.filterMap_cons, hf]
      cases hm : accW.filterMap (f2Of false o) with
      | nil => dsimp only; rw [← hm, hpush]; exact ih hc' hpv.2 hpa' hva'
      | cons a1 t1 =>
        cases t1 with
        | nil => dsimp only; rw [← hm, hpush]; exact ih hc' hpv.2 hpa' hva'
        | cons a2 t2 =>
          cases t2 with
          | nil => dsimp only; rw [← hm, hpush]; exact ih hc' hpv.2 hpa' hva'
          | cons a3 t3 =>
            change (Bool.rec (motive := fun _ => Bool) (hasK4Inc o v (f :: a1 :: a2 :: a3 :: t3)) true (fltHitK f (a1 :: a2 :: a3 :: t3) hasK3)) = false
            have hk3 : hasK3 ((accW.filterMap (f2Of false o)).filter (hit f)) = false := by
              rw [filter_filterMap]
              refine hasK3_false_fm hcw ?_ (hpa.sublist List.filter_sublist)
              intro x hx
              have hx' := List.mem_filter.1 hx
              refine ⟨hc x (by simp [hx'.1]), ?_⟩
              cases hfx : f2Of false o x with
              | none => simp [hfx] at hx'
              | some fx =>
                simp only [hfx] at hx'
                exact (hva w (by simp) x hx'.1 f fx hf hfx hx'.2).symm
            rw [bR, fltHitK_eq, ← hm, hk3, Bool.cond_false, hpush]
            exact ih hc' hpv.2 hpa' hva'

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

def Cl (isG1 : Bool) (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  if isG1 then
    ∀ j < P.length, ∀ q u, u ≤ t → q + b j + t < k + u → ¬ Steps (P.getD j 0) (T &&& P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
  else
    ∀ j < P.length, ∀ q, q + b j < k → ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))

structure StOk (isG1 : Bool) (P : List ℕ) (Z k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  wsync : ∀ w ∈ v, WSync Z w
  good : ∀ w ∈ v, Good (lz Z) w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl isG1 P (tz Z) k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)

structure Ctx (P : List ℕ) (Z g : ℕ) : Prop where
  hP : ∀ j < P.length, P.getD j 0 &&& mz Z = P.getD j 0 ∧ tz Z &&& P.getD j 0 ≠ 0 ∧ tz Z &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)

lemma cnt_le {isG1 : Bool} {P : List ℕ} {Z g k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ}
    (X : Ctx P Z g) (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl isG1 P (tz Z) k t b S) (hm : Min R (mz Z) (tz Z) k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  have hcnt_card : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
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
  cases isG1 with
  | false =>
    simp only [Cl, Bool.false_eq_true, ↓reduceIte] at hc
    obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
    have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
    omega
  | true =>
    simp only [Cl, ↓reduceIte] at hc
    obtain ⟨q, u, hu, hq, hs⟩ := hm.projectCount p1 p2 p3
    have hqb : ¬ q + b j + t < k + u := fun h => hc j hj q u hu h hs
    omega

lemma guard_ok {isG1 : Bool} {P : List ℕ} {Z g k k' t z : ℕ} {v : List W} {S : Finset ℕ}
    (X : Ctx P Z g) (hr : StOk isG1 P Z k t z v S) (hm : Min R (mz Z) (tz Z) k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj; have := hb j hj; have := hle j hj; omega

lemma child_sound {isG1 : Bool} {P : List ℕ} {Z g : ℕ} (X : Ctx P Z g)
    {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk isG1 P Z k t z r S) (hm : Min R (mz Z) (tz Z) k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, Bool.cond_true, hmk] at h
  exact h

lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.tt x || Nat.beq w.tt y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.tt y)) (rm x y v h) (Nat.beq w.tt x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.tt x <;> cases Nat.beq w.tt y <;> simp

lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.tt ≠ o.tt) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun _ => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.tt o.tt then (bif Nat.beq o.tt w.tt then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.tt o.tt with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.tt w.tt = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl

lemma filter_perm_tt {Z : ℕ} {v : List W} (hv : (v.map W.s).Nodup) (hvs : ∀ w ∈ v, WSync Z w) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.tt a.tt)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    have hvs' : ∀ x ∈ v, WSync Z x := fun x hx => hvs x (by simp [hx])
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.tt a.tt) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        have hsne : w'.s ≠ a.s := hv.1 w' hw'
        have httne : w'.tt ≠ a.tt := fun e => hsne ((hvs' w' hw').eq_iff (hvs a (by simp)) |>.1 e)
        rw [hne _ _ httne]; rfl
      rw [List.filter_cons, this]; simp
    · have hsne : w.s ≠ a.s := fun e => hv.1 a ha e.symm
      have httne : w.tt ≠ a.tt := fun e => hsne ((hvs w (by simp)).eq_iff (hvs' a ha) |>.1 e)
      rw [List.filter_cons, hne w.tt a.tt httne]
      simp only [Bool.not_false, ↓reduceIte]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 hvs' ha).cons w)

lemma filter2_tt {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.tt x || Nat.beq w.tt y)) =
    (v.filter (fun w => !Nat.beq w.tt x)).filter (fun w => !Nat.beq w.tt y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.tt x <;> cases Nat.beq w.tt y <;> rfl
lemma filter1_tt {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.tt x || Nat.beq w.tt x)) = v.filter (fun w => !Nat.beq w.tt x) := by
  congr 1; funext w; cases Nat.beq w.tt x <;> rfl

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

lemma shape_all_tt {Z : ℕ} {o a c : W} {v r : List W}
    (ho : ∀ w ∈ v, w.s ≠ o.s) (hos : WSync Z o) (hvs : ∀ w ∈ v, WSync Z w)
    (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.tt a.tt || Nat.beq w.tt c.tt))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.tt c.tt || Nat.beq w.tt c.tt))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.tt a.tt || Nat.beq w.tt a.tt))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have hrs : ∀ w ∈ r, WSync Z w := fun w hw => by
    have := hp.subset hw; simp only [List.mem_cons] at this
    rcases this with rfl | h; exacts [hos, hvs w h]
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  have p1 := filter_perm_tt hnd hrs har
  have p2 := filter_perm_tt hnd hrs hcr
  have hcr' : c ∈ r.filter (fun w => !Nat.beq w.tt a.tt) := by
    rw [List.mem_filter]; refine ⟨hcr, ?_⟩
    have httne : c.tt ≠ a.tt := fun e => hac ((hvs c hc).eq_iff (hvs a ha) |>.1 e).symm
    have : Nat.beq c.tt a.tt = false := Bool.eq_false_iff.2 fun h => httne (Nat.eq_of_beq_eq_true h)
    rw [this]; rfl
  have hnd' : ((r.filter (fun w => !Nat.beq w.tt a.tt)).map W.s).Nodup := hnd.sublist (List.filter_sublist.map _)
  have hrs' : ∀ w ∈ r.filter (fun w => !Nat.beq w.tt a.tt), WSync Z w := fun w hw => hrs w (List.mem_of_mem_filter hw)
  have p12 := filter_perm_tt hnd' hrs' hcr'
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2_tt]; exact ((p12.cons a).trans p1).trans hp
  · rw [filter1_tt]; exact p2.trans hp
  · rw [filter1_tt]; exact p1.trans hp

lemma opW_ok {P : List ℕ} {Z : ℕ} (d : Bool) {a c : W} (has : WSync Z a) (hcs : WSync Z c)
    (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  have hs := (opW_sync d has hcs).2
  cases d with
  | false =>
    refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · rw [hs, and_op]
      simp only [opW, Bool.cond_false, no, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · rw [hs, and_op]
      simp only [opW, Bool.cond_false, nl, Nat.testBit_and, Bool.and_eq_true] at h
      rw [ha.cb j hj h.1, hc.cb j hj h.2]; simp [op]
  | true =>
    refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · rw [hs, and_op]
      simp only [opW, Bool.cond_true, nl, Nat.testBit_and, Bool.and_eq_true] at h
      rw [ha.ca j hj h.1, hc.ca j hj h.2]; simp [op]
    · rw [hs, and_op]
      simp only [opW, Bool.cond_true, no, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]

lemma fl_pk {P : List ℕ} {w : W} (h : WOk P w) : w.c = pk P.length (fl w) := pk_of h.pc
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and ha.pc)]
  refine pk_congr fun j _ => ?_
  unfold fl; rw [Nat.testBit_and]
  cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hnd : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  classical
  have := (List.perm_cons_erase ha).map (fun w => fl w j)
  have e := this.sum_eq
  change cnt v j = fl a j + _ at e; omega
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hnd : (v.map W.s).Nodup) (hne : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  classical
  have hne' : c ≠ a := fun e => hne (by rw [e])
  have hc' : c ∈ v.erase a := (List.mem_erase_of_ne hne').2 hc
  have p1 := List.perm_cons_erase ha
  have p2 := List.perm_cons_erase hc'
  have e := (p1.trans (p2.cons a)).map (fun w => fl w j) |>.sum_eq
  change cnt v j = fl a j + (fl c j + _) at e; omega

section sound
variable {isG1 : Bool} {P : List ℕ} {Z g : ℕ} (X : Ctx P Z g)
include X

lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk isG1 P Z (k + 1) t z v S) (hm : Min R (mz Z) (tz Z) (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R (mz Z) (tz Z) k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk isG1 P Z k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have has := hs.wsync a ha; have hcs := hs.wsync c hc
  obtain ⟨hos, hos_eq⟩ := opW_sync d' has hcs
  have hfS : (opW d' a c).s ∉ S := by rw [hos_eq]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' has hcs wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [hos_eq] at hfS ⊢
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
  have hwsync : ∀ w ∈ r, WSync Z w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ hos) (hs.wsync w)
  have hgood : ∀ w ∈ r, Good (lz Z) w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [hos_eq]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl isG1 P (tz Z) k t b' S' := by
    cases isG1 with
    | false =>
      simp only [Cl, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
      intro j hj q hq hsol
      have hl1 := hle j hj; have h2 := cnt_two ha hc hs.rep.1 hab j
      simp only [b'] at hq
      by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
      · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
        have : 1 ≤ max (fl a j) (fl c j) := by rcases hkill with h | h <;> simp [fl, h]
        have := fl_le a j; have := fl_le c j; omega
      · push Not at hkill
        refine hcl j hj (q + 1) ?_ (hb.im hsol)
        have e1 : fl a j = 0 := by simp [fl, hkill.1]
        have e2 : fl c j = 0 := by simp [fl, hkill.2]
        rw [e1, e2] at hq; simp at hq; omega
    | true =>
      simp only [Cl, ↓reduceIte] at hcl ⊢
      intro j hj q u hu hq hsol
      have hl1 := hle j hj; have h2 := cnt_two ha hc hs.rep.1 hab j
      simp only [b'] at hq
      by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
      · refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
        have : 1 ≤ max (fl a j) (fl c j) := by rcases hkill with h | h <;> simp [fl, h]
        have := fl_le a j; have := fl_le c j; omega
      · push Not at hkill
        refine hcl j hj (q + 1) u hu ?_ (hb.stepIm hsol)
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
  refine ⟨⟨hrep, hwok, hwsync, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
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

lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ}
    (hr : Rep v S) (hvs : ∀ w ∈ v, WSync Z w)
    (hb : Bi R d' a.s c.s S S') (hl : Live R (mz Z) (tz Z) k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (spW (pos' t) a) (wstW (pos' t) (lz Z >>> 256) v)).testBit i = true) :
    bif d' then c.s.testBit (NN + (256 + i)) = false else c.s.testBit (256 + i) = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr hvs ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z (256 + i) hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) (256 + i) = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw)); rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit (256 + i) <;> cases a.s.testBit (NN + (256 + i)) <;>
    cases c.s.testBit (256 + i) <;> cases c.s.testBit (NN + (256 + i)) <;> simp

lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk isG1 P Z k t z r S) (hm : Min R (mz Z) (tz Z) k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) (wstW (pos' t) (lz Z >>> 256) r) r [] = false := by
  cases hrect : rect (pos' t) (wstW (pos' t) (lz Z >>> 256) r) r [] with
  | false => rfl
  | true =>
    exfalso
    have hs := hm.size
    have hcard := hr.rep.card
    have hpos : 0 < S.card := hm.1.pos
    have htight : S.card + t = k' + 1 := by omega
    rw [rect_false (o := wstW (pos' t) (lz Z >>> 256) r)] at hrect; · simp at hrect
    · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
      refine hnd.imp_of_mem fun {a b} ha hb' hab fa fb hfa hfb => ?_
      by_contra hhit; rw [Bool.not_eq_false] at hhit
      obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec_f2 hfb hfa hhit
      have hu : ∀ w ∈ r, ∀ i, (Nat.land (spW (pos' t) w) (wstW (pos' t) (lz Z >>> 256) r)).testBit i = true → AA.testBit (256 + i) = true := by
        intro w hw i hi
        simp only [nl, Nat.testBit_and, spW_bit (pos' t) (hr.wsync w hw), Bool.and_eq_true] at hi
        exact (lz_lg Z (256 + i) hi.1.1).2
      obtain ⟨i2, b1, b2, b256, b3⟩ := flag_seg_sh segX_ok (hu b hb') hs1 x1
      obtain ⟨i1, a1, a2, a256, a3⟩ := flag_seg_sh segX_ok (hu a ha) hs1 x2
      obtain ⟨j2, d1, d2, d256, d3⟩ := flag_seg_sh segY_ok (hu b hb') hs2 y1
      obtain ⟨j1, c1, c2, c256, c3⟩ := flag_seg_sh segY_ok (hu a ha) hs2 y2
      have uqA := fun {w : W} (hw : w ∈ r) {idx : ℕ} (h256 : 256 ≤ idx) (hu' : (Nat.land (spW (pos' t) w) (wstW (pos' t) (lz Z >>> 256) r)).testBit (idx - 256) = true) => by
        have := uq_of hr.rep hr.wsync hw hu'; rwa [show 256 + (idx - 256) = idx by omega] at this
      obtain ⟨l1, u1⟩ := uqA ha a256 a3
      obtain ⟨l2, u2⟩ := uqA hb' b256 b3
      obtain ⟨l3, u3⟩ := uqA ha c256 c3
      obtain ⟨l4, u4⟩ := uqA hb' d256 d3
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
        exact rect0 hm.1 hm.2 (by simpa using htight) (lz_lg Z _ l1).1 (lz_lg Z _ l2).1 (lz_lg Z _ l3).1 (lz_lg Z _ l4).1
          ma mb hab g1 g2 u1 u2 u3 u4
      · have hd' : pos' t = true := by simp [pos', htp]
        rw [hd'] at u1 u2 u3 u4
        exact rect1 hm.1 hm.2 htight (lz_lg Z _ l1).1 (lz_lg Z _ l2).1 (lz_lg Z _ l3).1 (lz_lg Z _ l4).1
          ma mb hab g1 g2 u1 u2 u3 u4
    · simp

lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk isG1 P Z k t z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    {fa fb : F2} (hfa : f2Of false (wstW d (lz Z >>> 256) r) a = some fa) (hfb : f2Of false (wstW d (lz Z >>> 256) r) b = some fb)
    (h : hit fa fb = true) : Ht NN (mz Z) (tz Z) d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec_f2 hfa hfb h
  have hu : ∀ w ∈ r, ∀ i, (Nat.land (spW false w) (wstW d (lz Z >>> 256) r)).testBit i = true → AA.testBit (256 + i) = true := by
    intro w hw i hi
    simp only [nl, Nat.testBit_and, spW_bit false (hr.wsync w hw), Bool.and_eq_true] at hi
    exact (lz_lg Z (256 + i) hi.1.1).2
  have uq : ∀ {w : W} {idx : ℕ}, w ∈ r → 256 ≤ idx → (Nat.land (spW false w) (wstW d (lz Z >>> 256) r)).testBit (idx - 256) = true →
      (lz Z).testBit idx = true ∧ Uq NN d S w.s idx ∧ w.s.testBit idx = true := by
    intro w idx hw h256 hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, spW_bit false (hr.wsync w hw), Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s (256 + (idx - 256)) = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hr.wsync hw (d := d) (i := idx - 256) (by
      simp only [nl, Nat.testBit_and, spW_bit d (hr.wsync w hw), Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    rw [show 256 + (idx - 256) = idx by omega] at q1 q2 hs
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, Bool.cond_false]; cases w.s.testBit idx <;> simp
  obtain ⟨i1, a1, a2, a256, a3⟩ := flag_seg_sh segX_ok (hu a ha) hs1 x1
  obtain ⟨i2, b1, b2, b256, b3⟩ := flag_seg_sh segX_ok (hu b hb) hs1 x2
  obtain ⟨j1, c1, c2, c256, c3⟩ := flag_seg_sh segY_ok (hu a ha) hs2 y1
  obtain ⟨j2, d1, d2, d256, d3⟩ := flag_seg_sh segY_ok (hu b hb) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a256 a3
  obtain ⟨l2, u2, p2⟩ := uq hb b256 b3
  obtain ⟨l3, u3, p3⟩ := uq ha c256 c3
  obtain ⟨l4, u4, p4⟩ := uq hb d256 d3
  refine ⟨i1, i2, j1, j2, (lz_lg Z _ l1).1, (lz_lg Z _ l2).1, (lz_lg Z _ l3).1, (lz_lg Z _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4

end sound

def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card

section sound
variable {isG1 : Bool} {P : List ℕ} {Z g : ℕ} (X : Ctx P Z g)
include X

lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk isG1 P Z k t z v S) (hm : Min R (mz Z) (tz Z) k' t S)
    (hx : k' ≤ S.card + t) (htwo : TwoDisjEdges (f2Of false (wstW (pos' t) (lz Z >>> 256) v)) v) : NK R (mz Z) (tz Z) k' t S := by
  have hsz := hm.size
  obtain ⟨w1, w2, w3, w4, f1, f2, f3, f4, hw1, hw2, hw3, hw4, hf1, hf2, hf3, hf4, hh12, hh34, n12, n34, n13, n14, n23, n24⟩ := htwo
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN (mz Z) (tz Z) (pos' t) S p q := by
    intro a _
    by_cases h1 : a = w1.s ∨ a = w2.s
    · have ha3 : w3.s ≠ a := by rcases h1 with rfl | rfl; exacts [n13.symm, n23.symm]
      have ha4 : w4.s ≠ a := by rcases h1 with rfl | rfl; exacts [n14.symm, n24.symm]
      exact ⟨w3.s, w4.s, hs.rep.mem.2 ⟨w3, hw3, rfl⟩, hs.rep.mem.2 ⟨w4, hw4, rfl⟩, n34, ha3, ha4, hit_ht X hs hw3 hw4 hf3 hf4 hh34⟩
    · push Not at h1
      exact ⟨w1.s, w2.s, hs.rep.mem.2 ⟨w1, hw1, rfl⟩, hs.rep.mem.2 ⟨w2, hw2, rfl⟩, n12, h1.1.symm, h1.2.symm, hit_ht X hs hw1 hw2 hf1 hf2 hh12⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h; rcases h with h | h
    · exact Or.inl h
    · subst h; rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R (mz Z) (tz Z) k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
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
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this; have c1 := h2 _ m1; have c2 := h2 _ m2; omega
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
      · have : S.card = U.card + 2 := by rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ mz Z ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by by_contra ha; rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1; rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, ↓reduceIte] at this
    have m1 : p ∈ insert (a ^^^ mz Z) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ mz Z) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this; have c1 := h2 _ m1; have c2 := h2 _ m2; omega

lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk isG1 P Z k t z v S) (hm : Min R (mz Z) (tz Z) k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) (lz Z >>> 256) (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R (mz Z) (tz Z) k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) (lz Z >>> 256) (k + 1 - t) v F =
      bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) (wstW (pos' t) (lz Z >>> 256) v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then bipStar (wstW (pos' t) (lz Z >>> 256) v) v F [] else
        (bif Nat.beq (v.length + 2) (k + 1 - t) then (bif hasK4Inc (wstW (pos' t) (lz Z >>> 256) v) v [] then false else F 0) else F 0)) := by
    intro F
    unfold tst
    simp only [st_eq, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false =>
      cases h2b : Nat.beq (v.length + 2) (k + 1 - t) with
      | false => exact ⟨0, fun F => by rw [e, h1, h2, h2b]; rfl, Or.inl rfl⟩
      | true =>
        have h2b' := Nat.eq_of_beq_eq_true h2b
        have hk4 : hasK4Inc (wstW (pos' t) (lz Z >>> 256) v) v [] = false := by
          obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
            rcases Nat.eq_zero_or_pos t with h | h
            · exact Or.inr h
            · exact Or.inl (by simp [pos', h]))
          have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hasK4Inc_false_fm (col := fun w => f w.s) (accW := []) ?_ ?_ List.Pairwise.nil (by simp)
          · intro w hw; simp only [List.append_nil] at hw
            have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
          · exact hnd.imp_of_mem fun {a b} ha hb hab fa fb hfa hfb hh =>
              q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) hab.symm (hit_ht X hs hb ha hfb hfa hh)
        exact ⟨0, fun F => by rw [e, h1, h2, h2b, hk4]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
        rcases Nat.eq_zero_or_pos t with h | h
        · exact Or.inr h
        · exact Or.inl (by simp [pos', h]))
      obtain ⟨y, hyF, hy2⟩ := bipStar_sound (o := wstW (pos' t) (lz Z >>> 256) v) (col := f) v [] []
        (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega)
        (fun w1 hw1 w2 hw2 => hs.rep.inj (by simpa using hw1) (by simpa using hw2))
        (by simp) (by simp [CmDisj]) (by simp)
        (by
          have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          exact hnd.imp_of_mem fun {a b} ha hb hab fa fb hfa hfb hh =>
            q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) hab.symm (hit_ht X hs hb ha hfb hfa hh))
      refine ⟨y, fun F => by rw [e, h1, h2]; simp only [Bool.cond_false, Bool.cond_true]; exact hyF F, ?_⟩
      rcases hy2 with rfl | ⟨rfl, htwo⟩
      · exact Or.inl rfl
      · rw [List.append_nil] at htwo
        exact Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) htwo⟩

lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool}
    (hs : StOk isG1 P Z k t z v S) (hl : Live R (mz Z) (tz Z) k' t S)
    (h : cv (pos' t) (lz Z >>> 256) v b = false) : b = false := by
  have hcov : Nat.beq (covW (pos' t) v) (lz Z >>> 256) = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_shiftRight]
    cases hli : (lz Z).testBit (256 + i) with
    | false =>
      by_contra hc
      obtain ⟨w, hw, hw'⟩ := (covW_bit (pos' t) i hs.wsync).1 (by simpa using hc)
      rw [spW_bit (pos' t) (hs.wsync w hw), hli] at hw'; simp at hw'
    | true =>
      rw [covW_bit (pos' t) i hs.wsync]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z (256 + i) hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [spW_bit (pos' t) (hs.wsync w' hw'), hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, Bool.cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound

def mkx (d : Bool) (o : ℕ) (w : W) : X := ⟨w, Nat.land (spW d w) o⟩
lemma mkX_eq (d : Bool) (o : ℕ) (v : List W) : mkX d o v = v.map (mkx d o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (ls fz g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d ls fz g e n z v go = go (pair (modeF n e (mid f fz g e (Nat.pred n) z v))) (v.map (mkx d (wstW d ls v))) := by
  rw [← mkX_eq]; unfold node modeF; simp only [st_eq]
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma beq0_eq {x y : ℕ} (h : x = 0 ↔ y = 0) : Nat.beq x 0 = Nat.beq y 0 := by
  cases x <;> cases y <;> simp [Nat.beq] at h ⊢
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc tt p q x y : ℕ}
    (heq : ∀ da1 da2 dc1 dc2, (da1 = 0 ↔ da2 = 0) → (dc1 = 0 ↔ dc2 = 0) → h a c da1 dc1 tt p q x y = h a c da2 dc2 tt p q x y)
    (hf : modeF n e h a c da dc tt p q x y = false)
    (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc tt p q x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h' => by rw [Nat.ble_eq_true_of_le h'] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; simp only [Bool.cond_false, f0, bR, Nat.beq_refl, Bool.cond_true] at hf
    rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h' => by rw [Nat.ble_eq_true_of_le h'] at b2; simp at b2)
      rw [b1, b2] at hf; simp only [Bool.cond_true, Bool.cond_false, f1, bR] at hf
      cases ha0 : Nat.beq da 0 with
      | true =>
        have ha' := Nat.eq_of_beq_eq_true ha0; rw [ha0, Bool.cond_true] at hf; rwa [ha']
      | false =>
        have ha' : da ≠ 0 := fun e' => by rw [e', Nat.beq_refl] at ha0; simp at ha0
        have hc' : dc = 0 := this.resolve_left ha'
        rw [ha0, hc', Nat.beq_refl, Bool.cond_false, Bool.cond_true] at hf
        rw [hc', ← heq 1 da 0 0 (by simp [ha']) Iff.rfl]; exact hf
    | true => rw [b1, b2] at hf; exact hf

def dfc (d d' : Bool) (o : ℕ) (a c : W) : ℕ :=
  bif d' then Nat.land (Nat.land (spW d a) o) c.q
  else Nat.xor (Nat.land (Nat.land (spW d a) o) c.p) (Nat.land (spW d a) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {o : ℕ} {a c : W}
    (hp : pair h (mkx d o a) (mkx d o c) = false) (d' : Bool) :
    h a c (dfc d d' o a c) (dfc d d' o c a) (opW d' a c).tt (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma nodeP_eq (ls0 : ℕ) (f : ℕ → ℕ → List W → Bool) (d : Bool) (ls fz g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeP ls0 f d ls fz g e n z v go = go (pair (modeF n e (midP ls0 f fz g e (Nat.pred n) z v))) (v.map (mkx d (wstW d ls v))) := by
  rw [← mkX_eq]; unfold nodeP modeF; simp only [st_eq]
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma porOk_true {ls a b s : ℕ} (h : ls = 0 ∨ a = ls ∨ b = ls ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [bR]
  rcases h with rfl | rfl | rfl | hlt
  · simp
  · cases Nat.beq a 0 <;> simp
  · cases Nat.beq b 0 <;> cases Nat.beq a b <;> simp
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls with
      | true => have := Nat.le_of_ble_eq_true hb; omega
      | false => rfl
    cases Nat.beq ls 0 <;> cases Nat.beq a ls <;> cases Nat.beq b ls <;> simp [hble]
lemma midP_false {ls0 : ℕ} {f : ℕ → ℕ → List W → Bool} {fz g e n z : ℕ} {v : List W} {a c : W} {da dc tt p q x y : ℕ}
    (hp : midP ls0 f fz g e n z v a c da dc tt p q x y = false)
    (hpor : ls0 = 0 ∨ a.tt = ls0 ∨ c.tt = ls0 ∨ ls0 < tt) :
    mid (f tt) fz g e n z v a c da dc tt p q x y = false := by
  unfold midP at hp; unfold mid
  rw [bR, st_eq, st_eq, bR, porOk_true hpor, Bool.cond_true] at hp
  rw [bR, st_eq]; exact hp
lemma modeF_midP {ls0 : ℕ} {f : ℕ → ℕ → List W → Bool} {fz g e n z : ℕ} {v : List W} {a c : W} {da dc tt p q x y : ℕ}
    (hp : modeF n e (midP ls0 f fz g e (Nat.pred n) z v) a c da dc tt p q x y = false)
    (hpor : ls0 = 0 ∨ a.tt = ls0 ∨ c.tt = ls0 ∨ ls0 < tt) :
    modeF n e (mid (f tt) fz g e (Nat.pred n) z v) a c da dc tt p q x y = false := by
  unfold modeF at hp ⊢
  revert hp
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> intro hp <;> simp only [Bool.cond_false, Bool.cond_true] at hp ⊢
  · unfold f0 at hp ⊢; simp only [bR] at hp ⊢; revert hp
    cases Nat.beq da 0 <;> cases Nat.beq dc 0 <;> intro hp <;> simp only [Bool.cond_false, Bool.cond_true] at hp ⊢
    exact midP_false hp hpor
  · unfold f0 at hp ⊢; simp only [bR] at hp ⊢; revert hp
    cases Nat.beq da 0 <;> cases Nat.beq dc 0 <;> intro hp <;> simp only [Bool.cond_false, Bool.cond_true] at hp ⊢
    exact midP_false hp hpor
  · unfold f1 at hp ⊢; simp only [bR] at hp ⊢; revert hp
    cases Nat.beq da 0 with
    | true => simp only [Bool.cond_true]; intro hp; exact midP_false hp hpor
    | false =>
      simp only [Bool.cond_false]
      cases Nat.beq dc 0 with
      | false => simp only [Bool.cond_false]; intro hp; exact hp
      | true => simp only [Bool.cond_true]; intro hp; exact midP_false hp hpor
  · exact midP_false hp hpor

lemma mark1_eq (v : List W) : mark1 v = v.map (fun w => ⟨w.tt, w.p, w.q, w.a, w.b, w.c, 1⟩) := by
  induction v with
  | nil => rfl
  | cons w t ih => change ⟨w.tt, w.p, w.q, w.a, w.b, w.c, 1⟩ :: mark1 t = _; rw [ih]; rfl
lemma mark1_len (v : List W) : (mark1 v).length = v.length := by rw [mark1_eq, List.length_map]
lemma mark1_map_s (v : List W) : (mark1 v).map W.s = v.map W.s := by rw [mark1_eq, List.map_map]; rfl
lemma cnt_mark1 (v : List W) (j : ℕ) : cnt (mark1 v) j = cnt v j := by
  induction v with
  | nil => rfl
  | cons w t ih =>
    change cnt (⟨w.tt, w.p, w.q, w.a, w.b, w.c, 1⟩ :: mark1 t) j = cnt (w :: t) j
    simp only [cnt_cons, ih]; rfl
lemma stOk_mark1 {isG1 : Bool} {P : List ℕ} {Z k t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk isG1 P Z k t z v S) :
    StOk isG1 P Z k t z (mark1 v) S := by
  refine ⟨⟨by rw [mark1_map_s]; exact hs.rep.1, by rw [mark1_map_s]; exact hs.rep.2⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw; rw [mark1_eq, List.mem_map] at hw
    obtain ⟨w0, hw0, rfl⟩ := hw
    have hw' := hs.wok w0 hw0; exact ⟨hw'.pa, hw'.pb, hw'.ec, hw'.ca, hw'.cb⟩
  · intro w hw; rw [mark1_eq, List.mem_map] at hw
    obtain ⟨w0, hw0, rfl⟩ := hw
    have hw' := hs.wsync w0 hw0; exact ⟨hw'.tt_lt, hw'.p_sub, hw'.q_sub, hw'.det, hw'.sub_m⟩
  · intro w hw; rw [mark1_eq, List.mem_map] at hw
    obtain ⟨w0, hw0, rfl⟩ := hw; exact hs.good w0 hw0
  · obtain ⟨b, hb1, hb2, hb3⟩ := hs.bud
    refine ⟨b, hb1, hb2, ?_⟩
    rw [hb3]; exact pk_congr fun j _ => by rw [cnt_mark1]

lemma nodeO_eq (lb : ℕ) (f : ℕ → ℕ → List W → Bool) (d : Bool) (ls fz g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeO lb f d ls fz g e n z v go = go (pairO lb (fun nl => modeF n e (mid (f nl) fz g e (Nat.pred n) z v))) (v.map (mkx d (wstW d ls v))) := by
  rw [← mkX_eq]; unfold nodeO modeF; simp only [st_eq]
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma nodeOC_eq (lb H : ℕ) (f : ℕ → ℕ → List W → Bool) (d : Bool) (ls fz g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeOC lb H f d ls fz g e n z v go = go (pairOC lb H (fun nl => modeF n e (mid (f nl) fz g e (Nat.pred n) z v))) (v.map (mkx d (wstW d ls v))) := by
  rw [← mkX_eq]; unfold nodeOC modeF; simp only [st_eq]
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma pairO_false {lb : ℕ} {h : ℕ → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {o : ℕ} {a c : W}
    (hp : pairO lb h (mkx d o a) (mkx d o c) = false) (d' : Bool) (hlb : lb ≤ gkey a.r c.r d') :
    h (gkey a.r c.r d' + 1) a c (dfc d d' o a c) (dfc d d' o c a) (opW d' a c).tt (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b = false := by
  simp only [pairO, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  have hb := Nat.ble_eq_true_of_le hlb
  cases d'
  · rw [hb, Bool.cond_true] at h1; exact h1
  · rw [hb, Bool.cond_true] at hp; exact hp
lemma pairOC_false {lb H : ℕ} {h : ℕ → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {o : ℕ} {a c : W}
    (hp : pairOC lb H h (mkx d o a) (mkx d o c) = false) (d' : Bool) (hlb : lb ≤ gkey a.r c.r d') (hhb : hb H (gkey a.r c.r d') = true) :
    h (gkey a.r c.r d' + 1) a c (dfc d d' o a c) (dfc d d' o c a) (opW d' a c).tt (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b = false := by
  simp only [pairOC, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  have hble := Nat.ble_eq_true_of_le hlb
  cases d'
  · rw [hble, Bool.cond_true, hhb, Bool.cond_true] at h1; exact h1
  · rw [hble, Bool.cond_true, hhb, Bool.cond_true] at hp; exact hp
lemma put_eq {Z : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0)
    (hos : WSync Z o) (h0 : o.s ≠ 0) (h1 : o.s ≠ mz Z) (h : List W → Bool) :
    put (fz Z) o.tt o.p o.q o.a o.b v h = ins o v h := by
  have ht0 : o.tt ≠ 0 := fun e => h0 (hos.tt_zero_iff.1 e)
  have ht1 : o.tt ≠ fz Z := fun e => h1 (hos.tt_fz_iff.1 e)
  have hb0 : Nat.beq o.tt 0 = false := Bool.eq_false_iff.2 fun h' => ht0 (Nat.eq_of_beq_eq_true h')
  have hb1 : Nat.beq o.tt (fz Z) = false := Bool.eq_false_iff.2 fun h' => ht1 (Nat.eq_of_beq_eq_true h')
  simp only [put, st_eq, bR, hb0, hb1, Bool.cond_false, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {fz g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f fz g e n z v a c da dc (opW d' a c).tt (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.tt c.tt (Nat.beq da 0) (Nat.beq dc 0)
      (put fz (opW d' a c).tt (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h; exact h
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
variable {isG1 : Bool} {P : List ℕ} {Z g : ℕ} (X : Ctx P Z g)
include X

lemma gate_sound_core {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk isG1 P Z (k + 1) t z v S) (hm : Min R (mz Z) (tz Z) (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R (mz Z) (tz Z) k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : modeF n e (mid f (fz Z) g e (Nat.pred n) z v) a c
      (dfc d d' (wstW d (lz Z >>> 256) v) a c) (dfc d d' (wstW d (lz Z >>> 256) v) c a)
      (opW d' a c).tt (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b = false) :
    ∃ z' r, f z' r = false ∧ StOk isG1 P Z k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  obtain ⟨hos, hos_eq⟩ := opW_sync d' (hs.wsync a ha) (hs.wsync c hc)
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← hos_eq, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have hosT : ∀ w ∈ v, w.tt ≠ (opW d' a c).tt := fun w hw e => hosS w hw ((hs.wsync w hw).eq_iff hos |>.1 e)
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← hos_eq, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ mz Z := fun e => hfr (by rw [← hos_eq, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosT
  obtain ⟨s1, s2, s3, s4⟩ := shape_all_tt hosS hos hs.wsync hr0 hs.rep.1 ha hc hb.1
  generalize hoa : dfc (pos' t) d' (wstW (pos' t) (lz Z >>> 256) v) a c = da at hp
  generalize hoc : dfc (pos' t) d' (wstW (pos' t) (lz Z >>> 256) v) c a = dc at hp
  have filt : ∀ {x y : W}, x ∈ v → y ∈ v →
      (∀ i, (Nat.land (spW (pos' t) x) (wstW (pos' t) (lz Z >>> 256) v)).testBit i = true →
        bif d' then y.s.testBit (NN + (256 + i)) = false else y.s.testBit (256 + i) = true) →
      dfc (pos' t) d' (wstW (pos' t) (lz Z >>> 256) v) x y = 0 := by
    intro x y hx hy hu
    unfold dfc
    have hxs := hs.wsync x hx; have hys := hs.wsync y hy
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have h1 := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]
      cases hu1 : (spW (pos' t) x &&& wstW (pos' t) (lz Z >>> 256) v).testBit i with
      | false => simp
      | true =>
        have hli : (lz Z).testBit (256 + i) = true := by
          simp only [Nat.testBit_and, spW_bit (pos' t) hxs, Bool.and_eq_true] at hu1; exact hu1.1.1
        have hpy : y.p.testBit i = true := by rw [hys.p_bit i, Nat.testBit_and, hli, h1 hu1]; rfl
        simp [hpy]
    · simp only [Bool.cond_true, nl] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have h1 := hu i
      rw [Nat.testBit_and, hys.q_bit i]
      cases hu1 : (spW (pos' t) x &&& wstW (pos' t) (lz Z >>> 256) v).testBit i with
      | false => simp
      | true => simp [h1 hu1]
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt ha hc fun i hi => drop_ok X hs.rep hs.wsync hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt hc ha fun i hi => drop_ok X hs.rep hs.wsync hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put (fz Z) (opW d' a c).tt (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) hos ho0 ho1, hins]
  have hmid_eq : ∀ da1 da2 dc1 dc2, (da1 = 0 ↔ da2 = 0) → (dc1 = 0 ↔ dc2 = 0) →
      mid f (fz Z) g e (Nat.pred v.length) z v a c da1 dc1 (opW d' a c).tt (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b =
      mid f (fz Z) g e (Nat.pred v.length) z v a c da2 dc2 (opW d' a c).tt (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b := by
    intro da1 da2 dc1 dc2 e1 e2; unfold mid; rw [beq0_eq e1, beq0_eq e2]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk isG1 P Z k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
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
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk isG1 P Z k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk isG1 P Z k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hmid_eq hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hmid_eq hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hmid_eq hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hmid_eq hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))

lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk isG1 P Z (k + 1) (t + 1) z v S) (hm : Min R (mz Z) (tz Z) (k' + 1) (t + 1) S) (hk : k' ≤ k)
    (hb : Un (mz Z) a.s S S') (hl : Live R (mz Z) (tz Z) k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW (lz Z >>> 256) (fz Z) a :: v) else (a :: r).Perm (notW (lz Z >>> 256) (fz Z) a :: v)) :
    StOk isG1 P Z k t ((bif isG1 then z else z - a.c) - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ mz Z ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  obtain ⟨hns, hns_eq⟩ := notW_sync (hs.wsync a ha)
  set nw := notW (lz Z >>> 256) (fz Z) a
  have wo : WOk P nw := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · rw [hns_eq, and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · rw [hns_eq, and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((nw :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2, ← hns_eq]; simpa using hm
  have hov2 : ∀ x, x ∈ (nw :: v).map W.s ↔ x = a.s ^^^ mz Z ∨ x ∈ S := fun x => by
    rw [← hs.rep.2, ← hns_eq]; simp
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ mz Z ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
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
  have hne : a.s ≠ a.s ^^^ mz Z := fun e => hfS (e ▸ haS)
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
  have hmem : ∀ w ∈ r, w = nw ∨ w ∈ v := by
    intro w hw
    have : w ∈ nw :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl nw j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hwsync : ∀ w ∈ r, WSync Z w := fun w hw => (hmem w hw).elim (fun e => e ▸ hns) (hs.wsync w)
  have hgood : ∀ w ∈ r, Good (lz Z) w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · rw [hns_eq, Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
      · rw [hns_eq, Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := if isG1 then b else fun j => b j - fl a j
  have hcl' : Cl isG1 P (tz Z) k t b' S' := by
    cases isG1 with
    | false =>
      simp only [Cl, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
      intro j hj q hq hsol
      have hl1 := hle j hj; have h2 := cnt_one ha hs.rep.1 j
      simp only [b', Bool.false_eq_true, ↓reduceIte] at hq
      by_cases hkill : a.c.testBit (5 * j) = true
      · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
        have : fl a j = 1 := by simp [fl, hkill]
        omega
      · refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
        have e1 : fl a j = 0 := by simp [fl, hkill]
        omega
    | true =>
      simp only [Cl, ↓reduceIte] at hcl ⊢
      intro j hj q u hu hq hsol
      by_cases hkill : a.c.testBit (5 * j) = true
      · exact hcl j hj q u (by omega) (by dsimp [b'] at hq; omega) (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
      · exact hcl j hj (q + 1) (u + 1) (by omega) (by dsimp [b'] at hq; omega) (hb.stepIm (X.hP j hj).1 hsol)
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hwsync, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj
    dsimp [b']
    split_ifs
    · exact this
    · dsimp only; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    cases isG1 with
    | false =>
      simp only [Bool.cond_false]
      rw [ea, hz]; conv_lhs => rw [fl_pk wa]
      rw [pk_sub, pk_sub]
      · refine pk_congr fun j hj => ?_
        have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
        have q5 := hcnt j; have q6 := fl_le a j
        simp only [b', Bool.false_eq_true, ↓reduceIte] at q2 ⊢
        cases ka <;> simp at q5 ⊢ <;> omega
      · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
      · intro j hj; have := hle j hj; have := fl_le a j; omega
    | true =>
      simp only [Bool.cond_true]
      rw [ea, hz, pk_sub]
      · refine pk_congr fun j hj => ?_
        have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
        have q5 := hcnt j; have q6 := fl_le a j
        simp only [b', ↓reduceIte] at q2 ⊢
        cases ka <;> simp at q5 ⊢ <;> omega
      · intro j hj; have := hle j hj; have := le1 j; omega
end sound

lemma nots_false {isG1 : Bool} {f : ℕ → ℕ → List W → Bool} {ls fz g e n z q : ℕ} {v r : List W}
    (h : nots isG1 f ls fz g e n z q v r = false) {a : W} (ha : a ∈ r) (hq : a.tt + 1 ≠ q) :
    ins (notW ls fz a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (notW ls fz a).tt) g (rm a.tt a.tt v) (bif isG1 then z else z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (notW ls fz a).tt) g (fun h => h v) ((bif isG1 then z else z - a.c) - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots isG1 f ls fz g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.tt fz) (fun tt => st (Nat.xor w.p ls) (fun p => st (Nat.xor w.q ls) (fun qq =>
        st (Bool.rec (motive := fun _ => Nat) (Nat.sub z w.c) z isG1) (fun z0 => ins ⟨tt, p, qq, w.b, w.a, w.c, 0⟩ v (fun v =>
          Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
            (child (f tt) g (fun h => h v) (Nat.sub z0 w.c)) (Nat.ble (Nat.succ n) e)) true
            (Bool.rec (motive := fun _ => Bool) false (child (f tt) g (rm w.tt w.tt v) z0) (Nat.ble n e))))))))
      false (Nat.beq (Nat.succ w.tt) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    have hbr : (Bool.rec (motive := fun _ => Nat) (Nat.sub z w.c) z isG1) = (bif isG1 then z else z - w.c) := by cases isG1 <;> rfl
    rw [hbr] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h' => hq (Nat.eq_of_beq_eq_true h'), Bool.cond_false] at h
      cases hh : ins (notW ls fz a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (notW ls fz a).tt) g (rm a.tt a.tt v) (bif isG1 then z else z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (notW ls fz a).tt) g (fun h => h v) ((bif isG1 then z else z - a.c) - a.c) else false))) with
      | false => rfl
      | true =>
        change (bif ins (notW ls fz a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (notW ls fz a).tt) g (rm a.tt a.tt v) (bif isG1 then z else z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (notW ls fz a).tt) g (fun h => h v) ((bif isG1 then z else z - a.c) - a.c) else false))) then true
          else nots isG1 f ls fz g e n z q v r) = false at h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h; cases nots isG1 f ls fz g e n z q v r <;> simp

section sound
variable {isG1 : Bool} {P : List ℕ} {Z g : ℕ} (X : Ctx P Z g)
include X

lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk isG1 P Z (k + 1) (t + 1) z v S) (hm : Min R (mz Z) (tz Z) (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un (mz Z) a.s S S') (hl : Live R (mz Z) (tz Z) k' t S') (ha : a ∈ v) (hq : a.tt + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots isG1 f (lz Z >>> 256) (fz Z) g e n z q v rr = false) :
    ∃ z' r, f (notW (lz Z >>> 256) (fz Z) a).tt z' r = false ∧ StOk isG1 P Z k t z' r S' ∧ ∀ w ∈ r, w = notW (lz Z >>> 256) (fz Z) a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  obtain ⟨hns, hns_eq⟩ := notW_sync (hs.wsync a ha)
  set nw := notW (lz Z >>> 256) (fz Z) a
  have hosS : ∀ w ∈ v, w.s ≠ nw.s := fun w hw e => hfr (by
    rw [← hns_eq, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have hosT : ∀ w ∈ v, w.tt ≠ nw.tt := fun w hw e => hosS w hw ((hs.wsync w hw).eq_iff hns |>.1 e)
  obtain ⟨r0, hr0, hins⟩ := ins_spec nw v hosT
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have hrs : ∀ w ∈ r0, WSync Z w := fun w hw => by
    have := hr0.subset hw; simp only [List.mem_cons] at this
    rcases this with rfl | h'; exacts [hns, hs.wsync w h']
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = nw ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f nw.tt) g (fun h => h r0) ((bif isG1 then z else z - a.c) - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f nw.tt) g (fun h => h r0) ((bif isG1 then z else z - a.c) - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.tt a.tt || Nat.beq w.tt a.tt))).Perm (nw :: v) := by
      rw [filter1_tt]; exact (filter_perm_tt hnd hrs har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq; simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f nw.tt) g (rm a.tt a.tt r0) (bif isG1 then z else z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f nw.tt) g (rm a.tt a.tt r0) (bif isG1 then z else z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound

lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h; intro c hc; simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc; revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp; rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false)
    (ha : a ∈ xs) (hq : a.w.tt = q) (hc : c ∈ xs) (hcq : c.w.tt ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false)
    (ha : a ∈ xs) (hq : a.w.tt = q) (hc : c ∈ xs) (hcq : c.w.tt = q') : h a c = false := by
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
  have : Std.Symm (fun a c : L_meta_60029.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, Bool.cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b

lemma mv_false (isG1 : Bool) (F : ℕ → ℕ → ℕ → ℕ → List W → Bool) (ls fz g k t ls0 z : ℕ) (v : List W) (y : ℕ)
    (h : mv isG1 F ls fz g k t ls0 z v y = false) :
    nodeP ls0 (F (k - 1) t) (pos' t) ls fz g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 →
      let vp := if s = 0 then mark1 v else v
      nots isG1 (fun q z v => cv (pos' s) ls v (tst (pos' s) ls (k - s) v (fun y =>
        bif node (F (k - 2) s 0) (pos' s) ls fz g (k - 1 - s - y) v.length z v (pairsP q) then true
        else prd s (fun s => nots isG1 (fun q' z v => cv (pos' s) ls v (tst (pos' s) ls (k - 1 - s) v (fun y =>
          node (F (k - 3) s 0) (pos' s) ls fz g (k - 2 - s - y) v.length z v (pairsQ q q'))))
          ls fz g (k - 1 - s - y) v.length z (q + 1) v v)))) ls fz g (k - s - y) v.length z 0 vp vp = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s =>
    (fun vp => nots isG1 (fun q z v => cv (pos s) ls v (tst (pos s) ls (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots isG1 (fun q' z v => cv (pos s) ls v (tst (pos s) ls (k - 1 - s) v (fun y =>
        node (F (k - 3) s 0) (pos s) ls fz g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        ls fz g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s 0) (pos s) ls fz g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) ls fz g (k - s - y) v.length z 0 vp vp)
      (Bool.rec (motive := fun _ => List W) v (mark1 v) (Nat.beq s 0)))) true
    (nodeP ls0 (F (k - 1) t) (pos t) ls fz g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : nodeP ls0 (F (k - 1) t) (pos' t) ls fz g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    dsimp only [prd] at h
    cases s with
    | zero => dsimp only [Nat.beq] at h; exact h
    | succ s' => dsimp only [Nat.beq] at h; simp only [Nat.succ_ne_zero, ↓reduceIte]; exact h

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
variable {isG1 : Bool} {P : List ℕ} {Z g : ℕ} (X : Ctx P Z g)
include X

lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_60029.X → L_meta_60029.X → Bool) → List L_meta_60029.X → Bool}
    (hs : StOk isG1 P Z (k + 1) t z v S) (hm : Min R (mz Z) (tz Z) (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R (mz Z) (tz Z) k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d (wstW d (lz Z >>> 256) v)) →
      h (mkx d (wstW d (lz Z >>> 256) v) a) (mkx d (wstW d (lz Z >>> 256) v) c) = false ∨
      h (mkx d (wstW d (lz Z >>> 256) v) c) (mkx d (wstW d (lz Z >>> 256) v) a) = false)
    (hp : node f d (lz Z >>> 256) (fz Z) g e n z v go = false) :
    ∃ z' r, f z' r = false ∧ StOk isG1 P Z k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  have hs1 := (opW_sync d' (hs.wsync a ha) (hs.wsync c hc)).2
  have hs2 := (opW_sync d' (hs.wsync c hc) (hs.wsync a ha)).2
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, hs1], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, hs2, op_comm], by rw [e, opW_r]⟩) id⟩

lemma nodeO_bi {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_60029.X → L_meta_60029.X → Bool) → List L_meta_60029.X → Bool}
    (hs : StOk isG1 P Z (k + 1) t z v S) (hm : Min R (mz Z) (tz Z) (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R (mz Z) (tz Z) k' t S')
    (hlb : ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → lb ≤ gkey a.r c.r d')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d (wstW d (lz Z >>> 256) v)) →
      h (mkx d (wstW d (lz Z >>> 256) v) a) (mkx d (wstW d (lz Z >>> 256) v) c) = false ∨
      h (mkx d (wstW d (lz Z >>> 256) v) c) (mkx d (wstW d (lz Z >>> 256) v) a) = false)
    (hp : nodeO lb f d (lz Z >>> 256) (fz Z) g e n z v go = false) :
    ∃ a c, a ∈ v ∧ c ∈ v ∧ a.s = x ∧ c.s = y ∧ ∃ z' r, f (gkey a.r c.r d' + 1) z' r = false ∧ StOk isG1 P Z k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeO_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  have hlb' := hlb a c ha hc rfl rfl
  have hs1 := (opW_sync d' (hs.wsync a ha) (hs.wsync c hc)).2
  have hs2 := (opW_sync d' (hs.wsync c hc) (hs.wsync a ha)).2
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pairO_false h d' hlb')
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, hs1], by rw [e, opW_r]⟩) id⟩
  · have hlb2 : lb ≤ gkey c.r a.r d' := by rw [gkey_comm]; exact hlb'
    obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pairO_false h d' hlb2)
    rw [gkey_comm] at h1
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, hs2, op_comm], by rw [e, opW_r]⟩) id⟩

lemma nodeOC_bi {lb H : ℕ} {f : ℕ → ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_60029.X → L_meta_60029.X → Bool) → List L_meta_60029.X → Bool}
    (hs : StOk isG1 P Z (k + 1) t z v S) (hm : Min R (mz Z) (tz Z) (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hbi : Bi R d' x y S S') (hl : Live R (mz Z) (tz Z) k' t S')
    (hlb : ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → lb ≤ gkey a.r c.r d')
    (hhb : ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → hb H (gkey a.r c.r d') = true)
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d (wstW d (lz Z >>> 256) v)) →
      h (mkx d (wstW d (lz Z >>> 256) v) a) (mkx d (wstW d (lz Z >>> 256) v) c) = false ∨
      h (mkx d (wstW d (lz Z >>> 256) v) c) (mkx d (wstW d (lz Z >>> 256) v) a) = false)
    (hp : nodeOC lb H f d (lz Z >>> 256) (fz Z) g e n z v go = false) :
    ∃ a c, a ∈ v ∧ c ∈ v ∧ a.s = x ∧ c.s = y ∧ ∃ z' r, f (gkey a.r c.r d' + 1) z' r = false ∧ StOk isG1 P Z k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeOC_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hbi.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
  have hlb' := hlb a c ha hc rfl rfl
  have hhb' := hhb a c ha hc rfl rfl
  have hs1 := (opW_sync d' (hs.wsync a ha) (hs.wsync c hc)).2
  have hs2 := (opW_sync d' (hs.wsync c hc) (hs.wsync a ha)).2
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hbi hl ha hc (pairOC_false h d' hlb' hhb')
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, hs1], by rw [e, opW_r]⟩) id⟩
  · have hlb2 : lb ≤ gkey c.r a.r d' := by rw [gkey_comm]; exact hlb'
    have hhb2 : hb H (gkey c.r a.r d') = true := by rw [gkey_comm]; exact hhb'
    obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hbi.symm hl hc ha (pairOC_false h d' hlb2 hhb2)
    rw [gkey_comm] at h1
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, hs2, op_comm], by rw [e, opW_r]⟩) id⟩

lemma nodeP_bi {ls0 : ℕ} {f : ℕ → ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_60029.X → L_meta_60029.X → Bool) → List L_meta_60029.X → Bool}
    (hs : StOk isG1 P Z (k + 1) t z v S) (hm : Min Z0 (mz Z) (tz Z) (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi Z0 d' x y S S') (hl : Live Z0 (mz Z) (tz Z) k' t S')
    (hpor : ls0 = 0 ∨ (x &&& FPM) = ls0 ∨ (y &&& FPM) = ls0 ∨ ls0 < (op d' x y &&& FPM))
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d (wstW d (lz Z >>> 256) v)) →
      h (mkx d (wstW d (lz Z >>> 256) v) a) (mkx d (wstW d (lz Z >>> 256) v) c) = false ∨
      h (mkx d (wstW d (lz Z >>> 256) v) c) (mkx d (wstW d (lz Z >>> 256) v) a) = false)
    (hp : nodeP ls0 f d (lz Z >>> 256) (fz Z) g e n z v go = false) :
    ∃ z' r, f (op d' x y &&& FPM) z' r = false ∧ StOk isG1 P Z k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeP_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  have has := hs.wsync a ha; have hcs := hs.wsync c hc
  obtain ⟨hos1, hs1⟩ := opW_sync d' has hcs
  obtain ⟨hos2, hs2⟩ := opW_sync d' hcs has
  have hat : a.tt = a.s &&& FPM := has.tt_eq
  have hct : c.tt = c.s &&& FPM := hcs.tt_eq
  have hot1 : (opW d' a c).tt = op d' a.s c.s &&& FPM := by rw [hos1.tt_eq, hs1]
  have hot2 : (opW d' c a).tt = op d' a.s c.s &&& FPM := by rw [hos2.tt_eq, hs2, op_comm]
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · have hmp := modeF_midP (pair_false h d') (by rw [hat, hct, hot1]; exact hpor)
    obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc hmp
    rw [hot1] at h1
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, hs1], by rw [e, opW_r]⟩) id⟩
  · have hpor' : ls0 = 0 ∨ c.tt = ls0 ∨ a.tt = ls0 ∨ ls0 < (opW d' c a).tt := by
      rw [hat, hct, hot2]; rcases hpor with h1 | h1 | h1 | h1 <;> simp [h1]
    have hmp := modeF_midP (pair_false h d') hpor'
    obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha hmp
    rw [hot2] at h1
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, hs2, op_comm], by rw [e, opW_r]⟩) id⟩

lemma mv_sound {F : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (R' : ℕ → ℕ) (k t ls0 z : ℕ) (v : List W) (S : Finset ℕ), F k t ls0 z v = false → StOk isG1 P Z k t z v S → Cod R' v →
      ∀ k' ≤ k, Canon (fun x => x &&& FPM) (mz Z) (tz Z) R' ls0 k' t S → (∀ q < k', ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) S)) → False)
    {R : ℕ → ℕ} {k t ls0 z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk isG1 P Z k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv isG1 F (lz Z >>> 256) (fz Z) g k t ls0 z v y = false) :
    ∀ k' ≤ k, Canon (fun x => x &&& FPM) (mz Z) (tz Z) R ls0 k' t S → (∀ q < k', ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) S)) →
      (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 (mz Z) (tz Z) k' t S)) → False := by
  intro k' hk hc hmin hy
  obtain ⟨hA, hN⟩ := mv_false isG1 F (lz Z >>> 256) (fz Z) g k t ls0 z v y h
  have hcard := hs.rep.card
  have hmZ : Min Z0 (mz Z) (tz Z) k' t S := ⟨hc.live, hmin⟩
  have codB : ∀ {R' : ℕ → ℕ} {v r : List W} {o : ℕ}, Cod R' v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R' r := by
    intro R' v r o hv hr w hw; rcases hr w hw with ⟨_, h⟩ | h; exacts [Or.inl h, hv w h]
  have codU : ∀ {R' : ℕ → ℕ} {v r : List W} {a : W}, Cod R' v → (∀ w ∈ r, w = notW (lz Z >>> 256) (fz Z) a ∨ w ∈ v) → Cod R' r := by
    intro R' v r o hv hr w hw; rcases hr w hw with h | h; exacts [Or.inl (by rw [h]; rfl), hv w h]
  cases hc with
  | stop hle _ => omega
  | @bi _ _ k0 _ d a b _ S1 hb hpor hc1 =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hbZ : Bi Z0 d a b S S1 := hb.rel fun _ _ _ _ => al0 _ _ _
    have hl1 := hc1.live
    obtain ⟨z', r, hf, hst, hmem⟩ := nodeP_bi X hs hmZ (by omega) rfl rfl (NK.sizeB hcard hmZ hk hbZ hl1 hy) hbZ hl1 hpor (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e; have : a.s = c.s := congrArg (fun x : L_meta_60029.X => x.w.s) e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'; push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        rw [← hax, ← hcy] at hal
        exact hal.elim (fun e => hc'.1 (h1.trans e)) (fun e => hc'.2 (h2.trans e))) hA
    exact hF R _ _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) hc1 (hbZ.min hl1 hmin).2
  | @un1 _ _ k0 t0 a c d _ S1 S2 hu hb hc1 =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hbZ : Bi Z0 d (a ^^^ mz Z) c S1 S2 := hb.rel fun _ _ _ _ => al0 _ _ _
    have hl := hc1.live
    have hl1 := hbZ.live hl
    have h2 := hN t0 rfl
    set vp := if t0 = 0 then mark1 v else v
    have hsvp : StOk isG1 P Z (k + 2) (t0 + 1) z vp S := by
      dsimp only [vp]; split_ifs
      · exact stOk_mark1 hs
      · exact hs
    have hlen_vp : vp.length = v.length := by
      dsimp only [vp]; split_ifs
      · exact mark1_len v
      · rfl
    have hcod_vp : Cod (if t0 = 0 then (fun x => if x ∈ S then 1 else 0) else R) vp := by
      dsimp only [vp]; split_ifs with ht0
      · intro w hw; rw [mark1_eq, List.mem_map] at hw
        obtain ⟨w0, hw0, rfl⟩ := hw; right
        have hmem : ({ tt := w0.tt, p := w0.p, q := w0.q, a := w0.a, b := w0.b, c := w0.c, r := 1 } : W).s ∈ S := hs.rep.mem.2 ⟨w0, hw0, rfl⟩
        simp [hmem]
      · exact hcod
    obtain ⟨wa, hwa, rfl⟩ := hsvp.rep.mem.1 hu.sub.1
    rw [← hlen_vp] at h2
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hsvp hmZ (by omega) rfl (NK.sizeU hcard hmZ hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hmin
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨hnwa, hnwa_eq⟩ := notW_sync (hsvp.wsync wa hwa)
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hbZ hl hy1) hbZ hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      have ha_tt : a.tt = (notW (lz Z >>> 256) (fz Z) wa).tt := ((hst1.wsync a ha).eq_iff hnwa).2 (hax.trans hnwa_eq.symm)
      have hc_tt : c.tt ≠ (notW (lz Z >>> 256) (fz Z) wa).tt := fun e =>
        hb.1 (by rw [← hcy, ((hst1.wsync c hc).eq_iff hnwa).1 e, hnwa_eq])
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) ha_tt (List.mem_map_of_mem hc) hc_tt)) hf2
    exact hF _ _ _ _ _ _ _ hf hst (codB (codU hcod_vp hmem1) hmem) k0 (by simpa using hk) hc1 (hbZ.min hl hm1.2).2
  | @un2 _ _ k0 t0 a a' d _ S1 S2 S3 hu hne hu' hb hc1 =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hbZ : Bi Z0 d (a ^^^ mz Z) (a' ^^^ mz Z) S2 S3 := hb.rel fun _ _ _ _ => al0 _ _ _
    have hl := hc1.live
    have hl1 := hbZ.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    simp only [Nat.succ_ne_zero, ↓reduceIte] at h2
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hmZ (by omega) rfl (NK.sizeU hcard hmZ hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hmin
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨hnwa, hnwa_eq⟩ := notW_sync (hs.wsync wa hwa)
    obtain ⟨hnwa', hnwa'_eq⟩ := notW_sync (hst1.wsync wa' hwa')
    have hq_ne : wa'.tt + 1 ≠ (notW (lz Z >>> 256) (fz Z) wa).tt + 1 := by
      intro e; exact hne (by rw [← hnwa_eq]; exact ((hst1.wsync wa' hwa').eq_iff hnwa).1 (by omega))
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' hq_ne hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hbZ hl hy2) hbZ hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      have ha_tt : a.tt = (notW (lz Z >>> 256) (fz Z) wa).tt := ((hst2.wsync a ha).eq_iff hnwa).2 (hax.trans hnwa_eq.symm)
      have hc_tt : c.tt = (notW (lz Z >>> 256) (fz Z) wa').tt := ((hst2.wsync c hc).eq_iff hnwa').2 (hcy.trans hnwa'_eq.symm)
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) ha_tt (List.mem_map_of_mem hc) hc_tt)) hf3
    exact hF R _ _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) hc1 (hbZ.min hl hm2.2).2

theorem look_sound : ∀ (fuel : ℕ) (R : ℕ → ℕ) (k t ls0 z : ℕ) (v : List W) (S : Finset ℕ),
    look isG1 (lz Z >>> 256) (fz Z) g fuel k t ls0 z v = false → StOk isG1 P Z k t z v S → Cod R v →
    ∀ k' ≤ k, Canon (fun x => x &&& FPM) (mz Z) (tz Z) R ls0 k' t S → (∀ q < k', ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) S)) → False := by
  intro fuel
  induction fuel with
  | zero => intro R k t ls0 z v S h; simp [look] at h
  | succ fuel ih =>
    intro R k t ls0 z v S h hs hcod k' hk hc hmin
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) (lz Z >>> 256) (k + 1 - t) v (fun y => mv isG1 (look isG1 (lz Z >>> 256) (fz Z) g fuel) (lz Z >>> 256) (fz Z) g k t ls0 z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, Bool.cond_false] at h
      have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs ⟨hc.live, hmin⟩ hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X ih hs hcod hlen hy k' hk hc hmin hyk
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
variable {isG1 : Bool} {P : List ℕ} {Z g : ℕ} (X : Ctx P Z g)
include X

lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk isG1 P Z k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb' (mz Z) (tz Z) k' t S → (∀ q < k', ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk isG1 P Z k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb (mz Z) (tz Z) k' t S) (hmW : ∀ q < k', ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 (mz Z) (tz Z) k' t S))
    (h2 : mv isG1 (look isG1 (lz Z >>> 256) (fz Z) g K) (lz Z >>> 256) (fz Z) g k t 0 z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_60029.X → L_meta_60029.X → Bool) → List L_meta_60029.X → Bool,
      nodeO lb (f (k - 1) t) (pos' t) (lz Z >>> 256) (fz Z) g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) (wstW (pos' t) (lz Z >>> 256) v))) = false →
        h (mkx (pos' t) (wstW (pos' t) (lz Z >>> 256) v) a) (mkx (pos' t) (wstW (pos' t) (lz Z >>> 256) v) c) = false ∨
        h (mkx (pos' t) (wstW (pos' t) (lz Z >>> 256) v) c) (mkx (pos' t) (wstW (pos' t) (lz Z >>> 256) v) a) = false) : False := by
  have hmin : Min Z0 (mz Z) (tz Z) k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front_ord hRle hRinj hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlb, hb, hl1⟩
  · have hClo : ∀ x ∈ S, Det (mz Z) x ∧ x &&& mz Z = x := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := hs.rep.mem.1 hx; exact ⟨(hs.wsync w hw).det, (hs.wsync w hw).sub_m⟩
    have hcanon := min_to_canon (key := fun x => x &&& FPM) (Clo := fun x => Det (mz Z) x ∧ x &&& mz Z = x)
      (fun d a b ha hb => ⟨Det_op d ha.1 hb.1, by rw [and_op, ha.2, hb.2]⟩)
      (fun a ha => ⟨Det_xor ha.1, by rw [and_neg (Nat.and_self _), ha.2]⟩)
      (fun a b ha hb htt => det_inj ha.1 hb.1 ha.2 hb.2 htt)
      k' R 0 t S hClo ⟨hlR, hmin.2⟩ (ok_ls0 _ _ _ _ _ _ _)
    exact mv_sound X (look_sound X K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk hcanon hmin.2 hy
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
      have hx' := hb.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
    refine hF _ _ _ _ _ S1 hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw; rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'; exacts [Or.inl rfl, Or.inr (Or.inl (Or.inr hx'))]
      · exact Or.inr (Or.inr hx)

lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X; cases a <;> simp_all

theorem look1_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k t lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 isG1 (lz Z >>> 256) (fz Z) g K fuel k t lb z v = false → StOk isG1 P Z k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb (mz Z) (tz Z) k' t S → (∀ q < k', ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t lb z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t lb z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) (lz Z >>> 256) (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool)
      (mv isG1 (look isG1 (lz Z >>> 256) (fz Z) g K) (lz Z >>> 256) (fz Z) g k t 0 z v y) true
      (nodeO lb (look1 isG1 (lz Z >>> 256) (fz Z) g K fuel (k - 1) t) (pos t) (lz Z >>> 256) (fz Z) g (k - t - y) v.length z v pairsS)))
      true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, Bool.cond_false] at h
      have hlen : 2 ≤ v.length := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 (mz Z) (tz Z) k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hRle hRinj ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg (fun x : L_meta_60029.X => x.w.s) e))
end sound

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

lemma mkW_ok (P : List ℕ) (Z : ℕ) {x : ℕ} (hx : x ∈ rawP) : WOk P (mkW P (lz Z) (mz Z) (x &&& mz Z)) := by
  set s := x &&& mz Z
  have hs_eq : (mkW P (lz Z) (mz Z) s).s = s := (WSync.mkW_sync P Z hx).2
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd; obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢; cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · rw [hs_eq]; exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · rw [hs_eq]; exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)

lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.tt (fun tt => st w.p fun p => st w.q fun q => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨tt, p, q, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]

lemma anySub_false {Z : ℕ} {d : Bool} {v : List W} (hv : ∀ w ∈ v, WSync Z w) :
    ∀ {c : ℕ} {h : List W → Bool},
      (∀ i, c.testBit i = true → (lz Z >>> 256).testBit i = true) →
      anySub d (lz Z >>> 256) v c h = false →
      ∀ r, r.Sublist v →
      (∀ i, (lz Z >>> 256).testBit i = true → c.testBit i = true ∨ (covW d r).testBit i = true) →
      h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    have hws := hv w (by simp)
    have hvs : ∀ x ∈ v, WSync Z x := fun x hx => hv x (by simp [hx])
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d (lz Z >>> 256) v c h) (Nat.beq (Nat.lor c (covW d v)) (lz Z >>> 256))) true
      (st (Nat.lor c (spW d w)) fun c => anySub d (lz Z >>> 256) v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d (lz Z >>> 256) v (Nat.lor c (spW d w)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hsp_sub : ∀ x ∈ w :: v, ∀ i, (spW d x).testBit i = true → (lz Z >>> 256).testBit i = true := by
        intro x hx i hi; rw [spW_bit d (hv x hx), Bool.and_eq_true] at hi; rw [Nat.testBit_shiftRight]; exact hi.1
      have hc2 : ∀ i, (covW d v).testBit i = true → (lz Z >>> 256).testBit i = true := by
        intro i hi; obtain ⟨w', hw', h'⟩ := (covW_bit d i hvs).1 hi; exact hsp_sub w' (by simp [hw']) i h'
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (covW d v)) (lz Z >>> 256) = true := by
          rw [Nat.beq_eq]; apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : (lz Z >>> 256).testBit i with
          | false =>
            by_contra hc; rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (covW_bit d i (fun x hx => hvs x (hr.subset hx))).1 h
              rw [(covW_bit d i hvs).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hvs hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih hvs (c := Nat.lor c (spW d w)) ?_ h1 r' hr ?_
        · intro i hi; rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · exact hsp_sub w (by simp) i h
        · intro i hi; rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (spW d w) (covW d r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h

lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.tt o.tt then (bif Nat.beq o.tt w.tt then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt) = _
  cases Nat.ble w.tt o.tt <;> cases Nat.beq o.tt w.tt <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.tt < a.tt)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.tt = o.tt) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.tt o.tt with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.tt x.tt with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.tt ≠ x.tt := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw; rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.tt < x.tt := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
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

lemma avl_spec (P : List ℕ) (l m : ℕ) (L : List ℕ) :
    Srt (avl P l m L) ∧ (∀ w ∈ avl P l m L, ∃ x ∈ L, w = mkW P l m (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P l m L, w.tt = (mkW P l m (x &&& m)).tt := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P l m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P l m L else bif Nat.beq (Nat.land y m) m then avl P l m L else addS (mkW P l m (Nat.land y m)) (avl P l m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P l m (Nat.land y m)) (avl P l m L)) (avl P l m L) (Nat.beq (Nat.land y m) m)) (avl P l m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P l m L, ∃ x ∈ y :: L, w = mkW P l m (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx; rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx; rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P l m (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx; rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩

def FF : ℕ := 2 ^ 242 - 1
def allKeys : List ℕ :=
  [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81,
   104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
   138, 139, 140, 141, 142, 143, 144, 145,
   172, 173, 174, 175, 176, 177,
   206, 207, 208, 209,
   240, 241]
lemma gkey_mem_allKeys_aux : ∀ (a b : Fin 9) (d : Bool), 1 ≤ a.val → 1 ≤ b.val → a ≠ b → gkey a.val b.val d ∈ allKeys := by decide
lemma gkey_mem_allKeys {ra rb : ℕ} {d : Bool} (ha1 : 1 ≤ ra) (ha8 : ra ≤ 8) (hb1 : 1 ≤ rb) (hb8 : rb ≤ 8) (hne : ra ≠ rb) :
    gkey ra rb d ∈ allKeys :=
  gkey_mem_allKeys_aux ⟨ra, by omega⟩ ⟨rb, by omega⟩ d ha1 hb1 (fun e => hne (congrArg Fin.val e))
lemma hb_FF : ∀ k ∈ allKeys, hb FF k = true := by decide

def mFull (M : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  M.any (fun p => Nat.beq p.2.1 1) &&
  allKeys.all (fun k1 =>
    M.any (fun p => hb p.1 k1 && Nat.beq p.2.2.1 FF && Nat.beq p.2.2.2 1) ||
    (M.any (fun p => hb p.1 k1 && Nat.beq p.2.2.2 1) &&
     allKeys.all (fun k2 => Nat.ble k2 k1 || M.any (fun p => hb p.1 k1 && hb p.2.2.1 k2))))

lemma hmW_step {R : ℕ → ℕ} {m T k0 : ℕ} {d : Bool} {a b : ℕ} {S S1 : Finset ℕ}
    (hbi : Bi Z0 d a b S S1)
    (hmW : ∀ q < k0 + 1, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    ∀ q < k0, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S1 : Set ℕ))) := by
  intro q hq hs'
  refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
  rintro x ((hx | hx) | hx)
  · exact Or.inr (Or.inl (Or.inl hx))
  · have hx' := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl | hx'; exacts [Or.inl rfl, Or.inr (Or.inl (Or.inr hx'))]
  · exact Or.inr (Or.inr hx)

section sound
variable {isG1 : Bool} {P : List ℕ} {Z g : ℕ} (X : Ctx P Z g)
include X

lemma live_mv_false {R : ℕ → ℕ} {K k t z y : ℕ} {v : List W} {S : Finset ℕ}
    (hs : StOk isG1 P Z k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hlR : Live R (mz Z) (tz Z) k' t S)
    (hmW : ∀ q < k', ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 (mz Z) (tz Z) k' t S))
    (h2 : mv isG1 (look isG1 (lz Z >>> 256) (fz Z) g K) (lz Z >>> 256) (fz Z) g k t 0 z v y = false) : False := by
  have hmin2 : ∀ q < k', ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) S) := fun q hq hs' => hmW q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))
  have hClo : ∀ x ∈ S, Det (mz Z) x ∧ x &&& mz Z = x := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := hs.rep.mem.1 hx; exact ⟨(hs.wsync w hw).det, (hs.wsync w hw).sub_m⟩
  have hcanon := min_to_canon (key := fun x => x &&& FPM) (Clo := fun x => Det (mz Z) x ∧ x &&& mz Z = x)
    (fun d a b ha hb => ⟨Det_op d ha.1 hb.1, by rw [and_op, ha.2, hb.2]⟩)
    (fun a ha => ⟨Det_xor ha.1, by rw [and_neg (Nat.and_self _), ha.2]⟩)
    (fun a b ha hb htt => det_inj ha.1 hb.1 ha.2 hb.2 htt)
    k' R 0 t S hClo ⟨hlR, hmin2⟩ (ok_ls0 _ _ _ _ _ _ _)
  exact mv_sound X (look_sound X K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk hcanon hmin2 hy

lemma step_nodeOC {R : ℕ → ℕ} {lb H k t z y : ℕ} {f : ℕ → ℕ → List W → Bool} {v : List W} {S S1 : Finset ℕ}
    {d : Bool} {a b : ℕ} {k0 : ℕ}
    (hs : StOk isG1 P Z (k + 1) t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    (hk : k0 ≤ k) (hmW : ∀ q < k0 + 1, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hbi : Bi Z0 d a b S S1) (hl1 : LiveL R (gkey (R a) (R b) d + 1) (mz Z) (tz Z) k0 t S1)
    (ha : R a ≠ 0) (hb' : R b ≠ 0) (hlb : lb ≤ gkey (R a) (R b) d) (hhb : hb H (gkey (R a) (R b) d) = true)
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k + 1 ∧ NK Z0 (mz Z) (tz Z) (k0 + 1) t S))
    (hnode : nodeOC lb H f (pos' t) (lz Z >>> 256) (fz Z) g (k + 1 - t - y) v.length z v pairsS = false) :
    ∃ z1 r1, f (gkey (R a) (R b) d + 1) z1 r1 = false ∧ StOk isG1 P Z k t z1 r1 S1 ∧ (∀ w ∈ r1, w.r = R w.s) := by
  have hmin : Min Z0 (mz Z) (tz Z) (k0 + 1) t S := ⟨hbi.live hl1.toZ0, fun q hq hs' => hmW q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨a', c', ha', hc', ea', ec', z', r, hf, hst, hmem⟩ := nodeOC_bi X hs hmin hk rfl rfl (NK.sizeB hs.rep.card hmin (by omega) hbi hl1.toZ0 hy) hbi hl1.toZ0
    (fun w1 w2 hw1 hw2 ew1 ew2 => by rw [hcod w1 hw1, hcod w2 hw2, ew1, ew2]; exact hlb)
    (fun w1 w2 hw1 hw2 ew1 ew2 => by rw [hcod w1 hw1, hcod w2 hw2, ew1, ew2]; exact hhb)
    (fun h xs hp w1 w2 hw1 hw2 ew1 ew2 hxs => by
      subst hxs
      have hr1 : w1.r ≠ 0 := by rw [hcod w1 hw1, ew1]; exact ha
      have hr2 : w2.r ≠ 0 := by rw [hcod w2 hw2, ew2]; exact hb'
      exact pairs_any hp (fs_mem (List.mem_map_of_mem hw1) hr1) (fs_mem (List.mem_map_of_mem hw2) hr2)
        (fun e => hbi.1 (ew1.symm.trans ((congrArg (fun x : L_meta_60029.X => x.w.s) e).trans ew2))))
    hnode
  rw [hcod a' ha', hcod c' hc', ea', ec'] at hf
  have hfr : R (op d a b) = 0 := by
    by_contra hne
    refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx => ?_)
    have hx' := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
  refine ⟨z', r, hf, hst, fun w hw => ?_⟩
  rcases hmem w hw with ⟨e1, e2⟩ | h
  · rw [e1, e2, hfr]
  · exact hcod w h

lemma topC2_unpack {K H2 ph2 k t lb z : ℕ} {v : List W} {S : Finset ℕ} {k' : ℕ}
    (htc : topC2 isG1 (lz Z >>> 256) (fz Z) g K H2 ph2 k t lb z v = false)
    (hs : StOk isG1 P Z k t z v S) (hk : k' ≤ k)
    (hmin : Min Z0 (mz Z) (tz Z) k' t S) :
    ∃ y, 2 ≤ v.length ∧
      (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 (mz Z) (tz Z) k' t S)) ∧
      nodeOC lb H2 (look1 isG1 (lz Z >>> 256) (fz Z) g K K (k - 1) t) (pos' t) (lz Z >>> 256) (fz Z) g (k - t - y) v.length z v pairsS = false ∧
      (Nat.beq ph2 1 = true → mv isG1 (look isG1 (lz Z >>> 256) (fz Z) g K) (lz Z >>> 256) (fz Z) g k t 0 z v y = false) := by
  change (Bool.rec (motive := fun _ => Bool) (tst (pos t) (lz Z >>> 256) (k + 1 - t) v (fun y =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (mv isG1 (look isG1 (lz Z >>> 256) (fz Z) g K) (lz Z >>> 256) (fz Z) g k t 0 z v y) (Nat.beq ph2 1))
      true
      (nodeOC lb H2 (look1 isG1 (lz Z >>> 256) (fz Z) g K K (k - 1) t) (pos t) (lz Z >>> 256) (fz Z) g (k - t - y) v.length z v pairsS)))
    true (Nat.ble v.length 1) : Bool) = false at htc
  rw [bR, pos_eq] at htc
  cases h0 : Nat.ble v.length 1 with
  | true => rw [h0] at htc; simp at htc
  | false =>
    rw [h0, Bool.cond_false] at htc
    have hlen : 2 ≤ v.length := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
    obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
    have hy := (hFy _).symm.trans htc
    beta_reduce at hy
    obtain ⟨h1, h2⟩ := or_false' X hy
    refine ⟨y, hlen, hyk, h1, fun hph => ?_⟩
    rw [bR, hph, Bool.cond_true] at h2; exact h2

lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ × ℕ × ℕ)}
    (hM : mFull M = true)
    (h : ∀ p ∈ M, topC isG1 (lz Z >>> 256) (fz Z) g K p.1 p.2.1 p.2.2.1 p.2.2.2 k t z v = false)
    (hs : StOk isG1 P Z k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 (mz Z) (tz Z) k' t S)
    (hmW : ∀ q < k', ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at hM
  obtain ⟨⟨p0, hp0, hp0_ph1⟩, hMkeys⟩ := hM
  have hM_ph2 : ∀ k1 ∈ allKeys, ∃ p ∈ M, hb p.1 k1 = true ∧ Nat.beq p.2.2.2 1 = true := by
    intro k1 hk1
    rcases hMkeys k1 hk1 with ⟨p, hpM, ⟨h1, _⟩, h3⟩ | ⟨⟨p, hpM, h1, h2⟩, _⟩
    · exact ⟨p, hpM, h1, h3⟩
    · exact ⟨p, hpM, h1, h2⟩
  have hM_k2 : ∀ k1 ∈ allKeys, ∀ k2 ∈ allKeys, k1 < k2 → ∃ p ∈ M, hb p.1 k1 = true ∧ hb p.2.2.1 k2 = true := by
    intro k1 hk1 k2 hk2 hlt
    rcases hMkeys k1 hk1 with ⟨p, hpM, ⟨h1, h2⟩, _⟩ | ⟨_, h2⟩
    · exact ⟨p, hpM, h1, by rw [Nat.eq_of_beq_eq_true h2]; exact hb_FF k2 hk2⟩
    · rcases h2 k2 hk2 with hble | ⟨p, hpM, h1, h3⟩
      · have := Nat.le_of_ble_eq_true hble; omega
      · exact ⟨p, hpM, h1, h3⟩
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) (lz Z >>> 256) (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (mv isG1 (look isG1 (lz Z >>> 256) (fz Z) g K) (lz Z >>> 256) (fz Z) g k t 0 z v y) (Nat.beq p.2.1 1))
        true
        (nodeOC 0 p.1 (topC2 isG1 (lz Z >>> 256) (fz Z) g K p.2.2.1 p.2.2.2 (k - 1) t) (pos' t) (lz Z >>> 256) (fz Z) g (k - t - y) v.length z v pairsS)) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) (lz Z >>> 256) (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (mv isG1 (look isG1 (lz Z >>> 256) (fz Z) g K) (lz Z >>> 256) (fz Z) g k t 0 z v y) (Nat.beq p.2.1 1))
        true
        (nodeOC 0 p.1 (topC2 isG1 (lz Z >>> 256) (fz Z) g K p.2.2.1 p.2.2.2 (k - 1) t) (pos t) (lz Z >>> 256) (fz Z) g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, Bool.cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 (mz Z) (tz Z) k' t S := ⟨hl, fun q hq hs' => hmW q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  rcases front_ord hRle hRinj (LiveL.ofZ0 hl) hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', _, hbi, hl1⟩
  · have hmv := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp0_ph1, Bool.cond_true] at hmv
    exact live_mv_false X hs hcod (un p0 hp0).1 hk hlR hmW hyk hmv
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hneR : R a ≠ R b := fun e => hbi.1 (hRinj a b ha e)
    have hk1 : gkey (R a) (R b) d ∈ allKeys := gkey_mem_allKeys (by omega) (hRle a) (by omega) (hRle b) hneR
    have hmW1 := hmW_step hbi hmW
    have hmin1 : Min Z0 (mz Z) (tz Z) k0 t S1 := ⟨hl1.toZ0, fun q hq hs' => hmW1 q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))⟩
    have hstep0 : ∀ p ∈ M, hb p.1 (gkey (R a) (R b) d) = true →
        ∃ z1 r1, topC2 isG1 (lz Z >>> 256) (fz Z) g K p.2.2.1 p.2.2.2 k t (gkey (R a) (R b) d + 1) z1 r1 = false ∧
          StOk isG1 P Z k t z1 r1 S1 ∧ (∀ w ∈ r1, w.r = R w.s) := fun p hp hpb =>
      step_nodeOC X hs hcod (by omega) hmW hbi hl1 ha hb' (Nat.zero_le _) hpb hyk (or_false' X (un2 p hp)).1
    rcases front_ord hRle hRinj hl1 hmW1 with hlR1 | ⟨k0', d2, a2, b2, S2, rfl, ha2, hb2', hlb2, hbi2, hl2⟩
    · obtain ⟨p, hpM, hpb1, hp_ph2⟩ := hM_ph2 _ hk1
      obtain ⟨z1, r1, htc2, hst1, hcod1⟩ := hstep0 p hpM hpb1
      obtain ⟨y1, hlen1, hyk1, _, hmv1⟩ := topC2_unpack X htc2 hst1 (by omega) hmin1
      exact live_mv_false X hst1 hcod1 hlen1 (by omega) hlR1 hmW1 hyk1 (hmv1 hp_ph2)
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hneR2 : R a2 ≠ R b2 := fun e => hbi2.1 (hRinj a2 b2 ha2 e)
      have hk2 : gkey (R a2) (R b2) d2 ∈ allKeys := gkey_mem_allKeys (by omega) (hRle a2) (by omega) (hRle b2) hneR2
      obtain ⟨p, hpM, hpb1, hpb2⟩ := hM_k2 _ hk1 _ hk2 (by omega)
      obtain ⟨z1, r1, htc2, hst1, hcod1⟩ := hstep0 p hpM hpb1
      obtain ⟨y1, _, hyk1, hnode1, _⟩ := topC2_unpack X htc2 hst1 (by omega) hmin1
      obtain ⟨z2, r2, hlk, hst2, hcod2⟩ := step_nodeOC X hst1 hcod1 (by omega) hmW1 hbi2 hl2 ha2 hb2' hlb2 hpb2 hyk1 hnode1
      exact look1_sound X hR hRle hRinj K k t _ z2 r2 S2 hlk hst2 hcod2 k0' (by omega) hl2 (hmW_step hbi2 hmW1)
end sound

def WZ (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawP, x = w &&& mz Z}
def Imp (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ Z))
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ Z) : Im (mz Z') S ⊆ WZ Z' := by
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
lemma rIdx_WZ (Z : ℕ) : {x | rIdx (mz Z) x ≠ 0} = WZ Z := by
  ext x; simp only [Set.mem_setOf_eq, rIdx_iff, WZ]
  constructor <;> (rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩)

lemma ffull : mFull [(FF, 1, FF, 1)] = true := by decide +kernel
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)

lemma Steps.signCount {m T q u S} (h : Steps m T q u S) : u ≤ q := by
  induction h <;> omega
def gradedRow (t : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (e.1, e.2 + 1 - t)
def HasGrade (t : ℕ) (g : ℕ × ℕ) : Prop :=
  ∀ q u, u ≤ t → q < g.2 + u → ¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ g.1))

lemma rejectCore {isG1 : Bool} {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ if isG1 then 16 + t else 16) (hk : k < L)
    (hI : if isG1 then ∀ e ∈ Q, HasGrade t e else ∀ e ∈ Q, Imp e.1 e.2)
    (hSW : (S : Set ℕ) ⊆ WZ Z) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ Z)))
    (M : List (ℕ × ℕ × ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk isG1 Q Z (L - 1) t p.1 p.2.1 p.2.2.1 p.2.2.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW))⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx; obtain ⟨w, _, rfl⟩ := hSW hx; rw [Nat.and_assoc, Nat.and_self]
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he; obtain ⟨⟨a, b⟩, c⟩ := hp2 e he; exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have htk := hm.size.2
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (lz Z) (mz Z) rawP
  have havl_sync : ∀ w ∈ avl (PZ Q) (lz Z) (mz Z) rawP, WSync Z w := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := a2 w hw; exact (WSync.mkW_sync (PZ Q) Z hx).1
  set v := (avl (PZ Q) (lz Z) (mz Z) rawP).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (lz Z) (mz Z) rawP) := List.filter_sublist
  have hwsync : ∀ w ∈ v, WSync Z w := fun w hw => havl_sync w (hsub.subset hw)
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine (a1.sublist hsub).imp_of_mem fun {a b} ha hb hlt e => ?_
    have := ((hwsync a ha).eq_iff (hwsync b hb)).2 e; omega
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', ett⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      have hw's : w'.s = w &&& mz Z := by
        have hsy1 := havl_sync w' hw'
        obtain ⟨hsy2, hs2⟩ := WSync.mkW_sync (PZ Q) Z hw
        rw [← hs2]; exact (hsy1.eq_iff hsy2).1 ett
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [hw's] using hx⟩, hw's⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw; obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok (PZ Q) Z hx
  have hcod : ∀ w ∈ v, w.r = rIdx (mz Z) w.s := by
    intro w hw; obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    change rIdx (mz Z) (x &&& mz Z) = rIdx (mz Z) (mkW (PZ Q) (lz Z) (mz Z) (x &&& mz Z)).s
    rw [(WSync.mkW_sync (PZ Q) Z hx).2]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw; obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    rw [(WSync.mkW_sync (PZ Q) Z hx).2]; exact wire_good hx Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj; rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) Z (pL (Q.map fun _ => 16)) := by
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj; have h3 := hproj _ e2; rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  let K' : ℕ := bif isG1 then L - 1 - t else L - 1
  have hK'15 : K' ≤ 15 := by cases isG1 <;> simp only [K', Bool.cond_true, Bool.cond_false] at * <;> simp only [Bool.false_eq_true, ↓reduceIte] at hL <;> omega
  have hcl : Cl isG1 (PZ Q) (tz Z) (L - 1) t (fun j => K' - (Q.getD j (0, K')).2) S := by
    cases isG1 with
    | false =>
      simp only [Cl, Bool.false_eq_true, ↓reduceIte] at hI ⊢
      intro j hj q hq hs
      obtain ⟨e1, e2⟩ := hPget j hj
      have memj : j < Q.length := by simpa [PZ] using hj
      have eqj : Q.getD j (0, K') = Q.getD j (0, L - 1) := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem memj]
      have h3 := (hproj _ e2).1
      rw [e1, tz_sub h3] at hs
      have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := by simpa [K', eqj] using hq
      exact hI _ e2 q (by omega) (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
    | true =>
      simp only [Cl, ↓reduceIte] at hI ⊢
      intro j hj q u hu hq hs
      obtain ⟨e1, e2⟩ := hPget j hj
      have memj : j < Q.length := by simpa [PZ] using hj
      have eqj : Q.getD j (0, K') = Q.getD j (0, L - 1) := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem memj]
      have h3 := (hproj _ e2).1
      rw [e1, tz_sub h3] at hs
      have hq' : q + (L - 1 - t - (Q.getD j (0, L - 1)).2) + t < L - 1 + u := by dsimp only [K'] at hq; rw [eqj] at hq; exact hq
      exact hI _ e2 q u hu (by omega) (hs.widen (C_mono (Im_WZ h3 hSW)))
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk isG1 (PZ Q) Z (L - 1) t (pL (Q.map fun e => 16 + (K' - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hwsync, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z >>> 256).testBit i = true → (0 : ℕ).testBit i = true ∨ (covW (pos t) v).testBit i = true := by
    intro i hli; right
    rw [Nat.testBit_shiftRight] at hli
    rw [covW_bit (pos t) i hwsync]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z (256 + i) hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [pos_eq, spW_bit (pos' t) (hwsync w' hw'), hli, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have all : ∀ p ∈ M, topC isG1 (lz Z >>> 256) (fz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2.1 p.2.2.1 p.2.2.2 (L - 1) t
      (pL (Q.map fun e => 16 + (K' - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq, nsr] at h2
    have h3 := anySub_false havl_sync (by simp) h2 v hsub hcov
    simp only [startv, bR, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC isG1 (lz Z >>> 256) (fz Z) _ (L - 1) p.1 p.2.1 p.2.2.1 p.2.2.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [rIdx_WZ] at hs
  refine lower q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx

lemma rejectMinimum {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 16 + t) (hk : k < L)
    (hI : ∀ e ∈ Q, HasGrade t e) (hSW : (S : Set ℕ) ⊆ WZ Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ Z)))
    (M : List (ℕ × ℕ × ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk true Q Z (L - 1) t p.1 p.2.1 p.2.2.1 p.2.2.2 = false) : False :=
  rejectCore (isG1 := true) hp (by simpa using hL) hk (by simpa using hI) hSW hl lower M hMf hchk

lemma imp_reject0 {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 16) (hk : k < L)
    (hI : ∀ e ∈ Q, Imp e.1 e.2) (hSW : (S : Set ℕ) ⊆ WZ Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ Z)))
    (M : List (ℕ × ℕ × ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk false Q Z (L - 1) t p.1 p.2.1 p.2.2.1 p.2.2.2 = false) : False :=
  rejectCore (isG1 := false) hp (by simpa using hL) hk (by simpa using hI) hSW hl lower M hMf hchk

lemma gradeFromFloor {z h t : ℕ} (floor : Imp z h) (h0 : tz z ≠ 0) (h1 : tz z ≠ mz z)
    (no : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ z → Live Z0 (mz z) (tz z) h t S → False) :
    HasGrade t (gradedRow t (z, h)) := by
  intro q u hu hq steps
  change q < h + 1 - t + u at hq
  change Steps (mz z) (tz z) q u (C (mz z) (WZ z)) at steps
  have huq := steps.signCount
  by_cases cap : t ≤ h + 1
  · obtain ⟨k, v, S, hk, hv, count, hS, hl⟩ := steps.liveCount
    have hlow : h ≤ k := by by_contra short; exact floor k (by omega) (hl.sol.mono le_rfl hS)
    have ek : k = h := by omega
    have ev : v = t := by omega
    subst k v
    have hm : Min Z0 (mz z) (tz z) h t S := by
      refine ⟨hl, fun j hj hs => floor j hj (hs.mono le_rfl ?_)⟩
      rintro x (hx | hx); exacts [hS hx, Or.inr hx]
    have hbd : ∀ x ∈ S, x &&& mz z = x := by
      intro x hx; rcases hS hx with ⟨w, _, rfl⟩ | c
      · rw [Nat.and_assoc, Nat.and_self]
      · simp at c; rcases c with rfl | rfl <;> simp
    obtain ⟨ha, hb⟩ := hm.proper (by simp only [tz, nl, Nat.and_assoc, Nat.and_self]) h0 h1 hbd
    apply no S _ hl
    intro x hx; rcases hS hx with h | c
    · exact h
    · simp at c; rcases c with rfl | rfl; exacts [absurd hx ha, absurd hx hb]
  · omega

noncomputable def gradeTestDirect (t : ℕ) (Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  pOk e.1 Q && decide (e.2 + 1 ≤ 16 + t) && (decide (e.2 < t) || !chk true Q e.1 e.2 t FF 1 FF 1)

noncomputable def gradeTest (t : ℕ) (before : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  gradeTestDirect t (pr (before.map (gradedRow t)) e.1) e

lemma checkedGradeDirect {t : ℕ} {Q : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (floor : Imp e.1 e.2) (prior : ∀ x ∈ Q, HasGrade t x)
    (tested : gradeTestDirect t Q e = true) : HasGrade t (gradedRow t e) := by
  rcases e with ⟨z, h⟩
  simp only [gradeTestDirect, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at tested
  obtain ⟨⟨hp, hlim⟩, branch⟩ := tested
  have pn := hp
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at pn
  obtain ⟨⟨p0, p1⟩, _⟩ := pn
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  apply gradeFromFloor floor (nb p0) (nb p1)
  intro S sw hl
  have hm : Min Z0 (mz z) (tz z) h t S := ⟨hl, fun j hj hs => floor j hj (hs.mono le_rfl (C_mono sw))⟩
  rcases branch with lt | hchk
  · have := hm.size.2; omega
  · refine rejectMinimum (Q := Q) (L := h + 1) hp (by omega) (by omega) prior sw hl floor [(FF, 1, FF, 1)] ffull ?_
    intro p hp'; simp only [List.mem_singleton] at hp'; subst p; simpa using hchk

lemma checkedGrade {t : ℕ} {before : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (floor : Imp e.1 e.2) (prior : ∀ x ∈ before, HasGrade t (gradedRow t x))
    (tested : gradeTest t before e = true) : HasGrade t (gradedRow t e) :=
  checkedGradeDirect floor (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx); exact prior y hy) tested

lemma gradeWeak {z h t : ℕ} (floor : Imp z h) : HasGrade t (z, h - t) := by
  intro q u hu hq st
  change Steps (mz z) (tz z) q u (C (mz z) (WZ z)) at st
  change q < h - t + u at hq
  have huq := st.signCount
  obtain ⟨k, v, S, hk, _, _, hS, hl⟩ := st.liveCount
  exact floor k (by omega) (hl.sol.mono le_rfl hS)

theorem imp_of_g1 {Q Q1 : List (ℕ × ℕ)} {Z L : ℕ}
    (hp : pOk Z Q = true) (hp1 : pOk Z Q1 = true) (hL : L ≤ 16)
    (hI : ∀ e ∈ Q, Imp e.1 e.2) (hG : ∀ e ∈ Q1, HasGrade 1 e)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L,
      if t = 1 then ∃ M : List (ℕ × ℕ × ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk true Q1 Z (L - 1) 1 p.1 p.2.1 p.2.2.1 p.2.2.2 = false
      else ∃ M : List (ℕ × ℕ × ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk false Q Z (L - 1) t p.1 p.2.1 p.2.2.1 p.2.2.2 = false) :
    Imp Z L := by
  intro q hq hsol
  have hp' := hp
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp'
  obtain ⟨⟨hp0, hp1'⟩, hp2⟩ := hp'
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ Z) := by rintro x (hx | hx); exacts [hS hx, Or.inr hx]
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx; rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1') hbd
  have hSW : (S : Set ℕ) ⊆ WZ Z := by
    intro x hx; rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl; exacts [absurd hx h0, absurd hx h1]
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    have h3 : mz e.1 &&& mz Z = mz e.1 := Nat.eq_of_beq_eq_true a
    obtain ⟨q', hq', hs'⟩ := hm.const h3 (by rw [tz_sub h3]; exact nb b) (by rw [tz_sub h3]; exact nb c)
    rw [tz_sub h3] at hs'
    exact hI e he q' (by omega) (hs'.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  · have hlow : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ Z)) := fun j hj => Nat.find_min hex (by omega)
    by_cases ht1 : t = 1
    · subst ht1; have hbt := hb 1 (by omega); rw [if_pos rfl] at hbt
      obtain ⟨M, hMf, hchk⟩ := hbt
      exact rejectMinimum hp1 (by omega) (by omega) hG hSW hl hlow M hMf hchk
    · have hbt := hb t (by omega); rw [if_neg ht1] at hbt
      obtain ⟨M, hMf, hchk⟩ := hbt
      exact imp_reject0 hp hL (by omega) hI hSW hl hlow M hMf hchk

noncomputable def okTG1 (Q Q1 : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool :=
  ts.all (fun t => bif Nat.beq t 1 then !chk true Q1 Z (L - 1) 1 FF 1 FF 1 else !chk false Q Z (L - 1) t FF 1 FF 1)
noncomputable def okEG1 (Q Q1 : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  pOk e.1 Q && pOk e.1 Q1 && Nat.ble e.2 16 &&
    (Q.any (fun x => Nat.ble e.2 x.2) || okTG1 Q Q1 e.1 e.2 (List.range e.2))
lemma imp_okEG1 {Q Q1 : List (ℕ × ℕ)} {e : ℕ × ℕ} (h : okEG1 Q Q1 e = true)
    (hI : ∀ e' ∈ Q, Imp e'.1 e'.2) (hG : ∀ e' ∈ Q1, HasGrade 1 e') : Imp e.1 e.2 := by
  simp only [okEG1, okTG1, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range] at h
  refine imp_of_g1 h.1.1.1 h.1.1.2 (Nat.le_of_ble_eq_true h.1.2) hI hG (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht => ?_)
  have ht' := h t ht
  split_ifs with ht1
  · subst ht1; simp only [Nat.beq_refl, Bool.cond_true, Bool.not_eq_true'] at ht'
    exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ht'⟩
  · have hnb : Nat.beq t 1 = false := by
      cases hq : Nat.beq t 1 with
      | true => exact absurd (Nat.eq_of_beq_eq_true hq) ht1
      | false => rfl
    rw [hnb, Bool.cond_false, Bool.not_eq_true'] at ht'
    exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ht'⟩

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
def f (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 5 && x 7)
def EF : ℕ := (rawP.getD 0 0 &&& rawP.getD 3 0) ||| (rawP.getD 1 0 &&& rawP.getD 4 0) ||| (rawP.getD 2 0 &&& rawP.getD 4 0) ||| (rawP.getD 0 0 &&& rawP.getD 5 0) ||| (rawP.getD 1 0 &&& rawP.getD 5 0) ||| (rawP.getD 3 0 &&& rawP.getD 5 0) ||| (rawP.getD 0 0 &&& rawP.getD 6 0) ||| (rawP.getD 2 0 &&& rawP.getD 6 0) ||| (rawP.getD 3 0 &&& rawP.getD 6 0) ||| (rawP.getD 4 0 &&& rawP.getD 6 0) ||| (rawP.getD 0 0 &&& rawP.getD 7 0) ||| (rawP.getD 1 0 &&& rawP.getD 7 0) ||| (rawP.getD 2 0 &&& rawP.getD 7 0) ||| (rawP.getD 3 0 &&& rawP.getD 7 0) ||| (rawP.getD 5 0 &&& rawP.getD 7 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 8 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 8 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
def CC : List PEqualNP.CircuitLowerBounds.Gate := [⟨.or, [5, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [14, 8]⟩, ⟨.and, [16, 6]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [21, 19]⟩, ⟨.or, [22, 20]⟩]
set_option maxRecDepth 100000 in
lemma dec_f : ∀ x : Fin 8 → Bool, decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) = f x := by decide +kernel
set_option maxRecDepth 100000 in
lemma CC_f : ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨CC, 23⟩ (List.ofFn x) = f x := by decide +kernel
open PEqualNP.CircuitLowerBounds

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

lemma initialMono {k : ℕ} {S : Finset ℕ} (hs : (S : Set ℕ) ⊆ WZ 0)
    (hl : Live Z0 (mz 0) (tz 0) k 0 S) : monoResult k := by
  have h := liveMono hl rfl [] (by simp [monoGates]) (by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := hs ha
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
    ∃ k u, k ≤ D.size ∧ u ≤ countNot D.gates ∧ Steps (mz 0) (tz 0) k u (C (mz 0) (WZ 0)) := by
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 8 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ 0) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, hw, rfl⟩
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
  exact exSteps (mz 0) (tz 0) gates init (C (mz 0) (WZ 0))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma compareShort {q u budget : ℕ} (hbudget : budget < 16) (hq : q ≤ budget) (hu : u ≤ 1)
    (st : Steps (mz 0) (tz 0) q u (C (mz 0) (WZ 0))) (floor : Imp 0 15)
    (no : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ 0 → Live Z0 (mz 0) (tz 0) 15 1 S → False) : monoResult budget := by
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
  have sw : (S : Set ℕ) ⊆ WZ 0 := by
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


lemma consFloor {z l} {R : List (ℕ × ℕ)} (h : Imp z l) (tail : ∀ e ∈ R, Imp e.1 e.2) :
    ∀ e ∈ (z, l) :: R, Imp e.1 e.2 := by
  intro e he; rcases List.mem_cons.mp he with rfl | ht
  · exact h
  · exact tail _ ht
lemma consGrade {z l} {R : List (ℕ × ℕ)} (h : HasGrade 1 (z, l)) (tail : ∀ e ∈ R, HasGrade 1 e) :
    ∀ e ∈ (z, l) :: R, HasGrade 1 e := by
  intro e he; rcases List.mem_cons.mp he with rfl | ht
  · exact h
  · exact tail _ ht
def P5 : List (ℕ × ℕ) := []
def G5 : List (ℕ × ℕ) := []
lemma P5ok : ∀ e ∈ P5, Imp e.1 e.2 := by simp [P5]
lemma G5ok : ∀ e ∈ G5, HasGrade 1 e := by simp [G5]
lemma mkP {P G : List (ℕ × ℕ)} {z l : ℕ} (hP : ∀ e ∈ P, Imp e.1 e.2) (hG : ∀ e ∈ G, HasGrade 1 e)
    (h : okEG1 (pr P z) (pr G z) (z, l) = true) : Imp z l :=
  imp_okEG1 h (fun e he => hP e (List.mem_of_mem_filter he)) (fun e he => hG e (List.mem_of_mem_filter he))
lemma mkPA {Q Q1 : List (ℕ × ℕ)} {z l : ℕ} (hP : ∀ e ∈ Q, Imp e.1 e.2) (hG : ∀ e ∈ Q1, HasGrade 1 e)
    (h : okEG1 Q Q1 (z, l) = true) : Imp z l := imp_okEG1 h hP hG
lemma mkG {G : List (ℕ × ℕ)} {z l : ℕ} (hp : Imp z l) (hG : ∀ e ∈ G, HasGrade 1 e)
    (h : gradeTest 1 G (z, l) = true) : HasGrade 1 (z, l) :=
  checkedGrade (t := 1) (before := G) (e := (z, l)) hp (fun e he => by simpa [gradedRow] using hG e he) h
lemma mkGA {Q : List (ℕ × ℕ)} {z l : ℕ} (hp : Imp z l) (hG : ∀ e ∈ Q, HasGrade 1 e)
    (h : gradeTestDirect 1 Q (z, l) = true) : HasGrade 1 (z, l) :=
  checkedGradeDirect (t := 1) (Q := Q) (e := (z, l)) hp hG h

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_23 : Imp 23 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_23 : HasGrade 1 (23,5) := mkG p_23 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_27 : Imp 27 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_27 : HasGrade 1 (27,4) := mkG p_27 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_29 : Imp 29 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_29 : HasGrade 1 (29,4) := mkG p_29 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_30 : Imp 30 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_30 : HasGrade 1 (30,5) := mkG p_30 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_39 : Imp 39 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_39 : HasGrade 1 (39,4) := mkG p_39 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_43 : Imp 43 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_43 : HasGrade 1 (43,5) := mkG p_43 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_45 : Imp 45 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_45 : HasGrade 1 (45,4) := mkG p_45 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_46 : Imp 46 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_46 : HasGrade 1 (46,4) := mkG p_46 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_53 : Imp 53 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_53 : HasGrade 1 (53,4) := mkG p_53 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_54 : Imp 54 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_54 : HasGrade 1 (54,5) := mkG p_54 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_57 : Imp 57 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_57 : HasGrade 1 (57,4) := mkG p_57 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_60 : Imp 60 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_60 : HasGrade 1 (60,4) := mkG p_60 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_71 : Imp 71 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_71 : HasGrade 1 (71,4) := mkG p_71 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_75 : Imp 75 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_75 : HasGrade 1 (75,4) := mkG p_75 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_77 : Imp 77 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_77 : HasGrade 1 (77,5) := mkG p_77 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_78 : Imp 78 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_78 : HasGrade 1 (78,4) := mkG p_78 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_83 : Imp 83 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_83 : HasGrade 1 (83,5) := mkG p_83 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_85 : Imp 85 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_85 : HasGrade 1 (85,5) := mkG p_85 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_86 : Imp 86 7 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_86 : HasGrade 1 (86,7) := mkG p_86 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_89 : Imp 89 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_89 : HasGrade 1 (89,5) := mkG p_89 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_90 : Imp 90 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_90 : HasGrade 1 (90,5) := mkG p_90 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_92 : Imp 92 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_92 : HasGrade 1 (92,5) := mkG p_92 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_99 : Imp 99 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_99 : HasGrade 1 (99,4) := mkG p_99 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_101 : Imp 101 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_101 : HasGrade 1 (101,4) := mkG p_101 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_102 : Imp 102 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_102 : HasGrade 1 (102,4) := mkG p_102 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_106 : Imp 106 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_106 : HasGrade 1 (106,4) := mkG p_106 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_108 : Imp 108 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_108 : HasGrade 1 (108,4) := mkG p_108 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_114 : Imp 114 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_114 : HasGrade 1 (114,5) := mkG p_114 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_116 : Imp 116 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_116 : HasGrade 1 (116,5) := mkG p_116 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_135 : Imp 135 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_135 : HasGrade 1 (135,4) := mkG p_135 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_139 : Imp 139 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_139 : HasGrade 1 (139,4) := mkG p_139 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_141 : Imp 141 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_141 : HasGrade 1 (141,4) := mkG p_141 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_142 : Imp 142 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_142 : HasGrade 1 (142,4) := mkG p_142 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_147 : Imp 147 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_147 : HasGrade 1 (147,4) := mkG p_147 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_149 : Imp 149 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_149 : HasGrade 1 (149,4) := mkG p_149 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_150 : Imp 150 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_150 : HasGrade 1 (150,5) := mkG p_150 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_154 : Imp 154 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_154 : HasGrade 1 (154,4) := mkG p_154 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_156 : Imp 156 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_156 : HasGrade 1 (156,4) := mkG p_156 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_163 : Imp 163 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_163 : HasGrade 1 (163,5) := mkG p_163 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_165 : Imp 165 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_165 : HasGrade 1 (165,4) := mkG p_165 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_166 : Imp 166 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_166 : HasGrade 1 (166,5) := mkG p_166 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_169 : Imp 169 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_169 : HasGrade 1 (169,5) := mkG p_169 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_170 : Imp 170 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_170 : HasGrade 1 (170,5) := mkG p_170 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_172 : Imp 172 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_172 : HasGrade 1 (172,4) := mkG p_172 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_178 : Imp 178 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_178 : HasGrade 1 (178,5) := mkG p_178 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_180 : Imp 180 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_180 : HasGrade 1 (180,4) := mkG p_180 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_197 : Imp 197 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_197 : HasGrade 1 (197,4) := mkG p_197 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_198 : Imp 198 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_198 : HasGrade 1 (198,4) := mkG p_198 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_201 : Imp 201 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_201 : HasGrade 1 (201,4) := mkG p_201 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_204 : Imp 204 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_204 : HasGrade 1 (204,4) := mkG p_204 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_210 : Imp 210 4 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_210 : HasGrade 1 (210,4) := mkG p_210 G5ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_212 : Imp 212 5 := mkP P5ok G5ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_212 : HasGrade 1 (212,5) := mkG p_212 G5ok (by decide +kernel)

def P4 : List (ℕ × ℕ) := [(23, 5), (27, 4), (29, 4), (30, 5), (39, 4), (43, 5), (45, 4), (46, 4), (53, 4), (54, 5), (57, 4), (60, 4), (71, 4), (75, 4), (77, 5), (78, 4), (83, 5), (85, 5), (86, 7), (89, 5), (90, 5), (92, 5), (99, 4), (101, 4), (102, 4), (106, 4), (108, 4), (114, 5), (116, 5), (135, 4), (139, 4), (141, 4), (142, 4), (147, 4), (149, 4), (150, 5), (154, 4), (156, 4), (163, 5), (165, 4), (166, 5), (169, 5), (170, 5), (172, 4), (178, 5), (180, 4), (197, 4), (198, 4), (201, 4), (204, 4), (210, 4), (212, 5)] ++ P5
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma P4ok : ∀ e ∈ P4, Imp e.1 e.2 := consFloor p_23 (consFloor p_27 (consFloor p_29 (consFloor p_30 (consFloor p_39 (consFloor p_43 (consFloor p_45 (consFloor p_46 (consFloor p_53 (consFloor p_54 (consFloor p_57 (consFloor p_60 (consFloor p_71 (consFloor p_75 (consFloor p_77 (consFloor p_78 (consFloor p_83 (consFloor p_85 (consFloor p_86 (consFloor p_89 (consFloor p_90 (consFloor p_92 (consFloor p_99 (consFloor p_101 (consFloor p_102 (consFloor p_106 (consFloor p_108 (consFloor p_114 (consFloor p_116 (consFloor p_135 (consFloor p_139 (consFloor p_141 (consFloor p_142 (consFloor p_147 (consFloor p_149 (consFloor p_150 (consFloor p_154 (consFloor p_156 (consFloor p_163 (consFloor p_165 (consFloor p_166 (consFloor p_169 (consFloor p_170 (consFloor p_172 (consFloor p_178 (consFloor p_180 (consFloor p_197 (consFloor p_198 (consFloor p_201 (consFloor p_204 (consFloor p_210 (consFloor p_212 (P5ok))))))))))))))))))))))))))))))))))))))))))))))))))))
def G4 : List (ℕ × ℕ) := [(23, 5), (27, 4), (29, 4), (30, 5), (39, 4), (43, 5), (45, 4), (46, 4), (53, 4), (54, 5), (57, 4), (60, 4), (71, 4), (75, 4), (77, 5), (78, 4), (83, 5), (85, 5), (86, 7), (89, 5), (90, 5), (92, 5), (99, 4), (101, 4), (102, 4), (106, 4), (108, 4), (114, 5), (116, 5), (135, 4), (139, 4), (141, 4), (142, 4), (147, 4), (149, 4), (150, 5), (154, 4), (156, 4), (163, 5), (165, 4), (166, 5), (169, 5), (170, 5), (172, 4), (178, 5), (180, 4), (197, 4), (198, 4), (201, 4), (204, 4), (210, 4), (212, 5)] ++ G5
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma G4ok : ∀ e ∈ G4, HasGrade 1 e := consGrade g_23 (consGrade g_27 (consGrade g_29 (consGrade g_30 (consGrade g_39 (consGrade g_43 (consGrade g_45 (consGrade g_46 (consGrade g_53 (consGrade g_54 (consGrade g_57 (consGrade g_60 (consGrade g_71 (consGrade g_75 (consGrade g_77 (consGrade g_78 (consGrade g_83 (consGrade g_85 (consGrade g_86 (consGrade g_89 (consGrade g_90 (consGrade g_92 (consGrade g_99 (consGrade g_101 (consGrade g_102 (consGrade g_106 (consGrade g_108 (consGrade g_114 (consGrade g_116 (consGrade g_135 (consGrade g_139 (consGrade g_141 (consGrade g_142 (consGrade g_147 (consGrade g_149 (consGrade g_150 (consGrade g_154 (consGrade g_156 (consGrade g_163 (consGrade g_165 (consGrade g_166 (consGrade g_169 (consGrade g_170 (consGrade g_172 (consGrade g_178 (consGrade g_180 (consGrade g_197 (consGrade g_198 (consGrade g_201 (consGrade g_204 (consGrade g_210 (consGrade g_212 (G5ok))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_7 : Imp 7 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_7 : HasGrade 1 (7,7) := mkG p_7 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_11 : Imp 11 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_11 : HasGrade 1 (11,7) := mkG p_11 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_13 : Imp 13 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_13 : HasGrade 1 (13,7) := mkG p_13 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_14 : Imp 14 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_14 : HasGrade 1 (14,7) := mkG p_14 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_19 : Imp 19 6 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_19 : HasGrade 1 (19,6) := mkG p_19 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_21 : Imp 21 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_21 : HasGrade 1 (21,7) := mkG p_21 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_22 : Imp 22 8 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_22 : HasGrade 1 (22,8) := mkG p_22 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_25 : Imp 25 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_25 : HasGrade 1 (25,7) := mkG p_25 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_26 : Imp 26 6 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_26 : HasGrade 1 (26,6) := mkG p_26 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_28 : Imp 28 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_28 : HasGrade 1 (28,7) := mkG p_28 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_35 : Imp 35 6 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_35 : HasGrade 1 (35,6) := mkG p_35 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_37 : Imp 37 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_37 : HasGrade 1 (37,7) := mkG p_37 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_38 : Imp 38 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_38 : HasGrade 1 (38,7) := mkG p_38 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_41 : Imp 41 6 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_41 : HasGrade 1 (41,6) := mkG p_41 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_42 : Imp 42 6 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_42 : HasGrade 1 (42,6) := mkG p_42 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_44 : Imp 44 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_44 : HasGrade 1 (44,7) := mkG p_44 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_49 : Imp 49 5 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_49 : HasGrade 1 (49,5) := mkG p_49 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_50 : Imp 50 6 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_50 : HasGrade 1 (50,6) := mkG p_50 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_52 : Imp 52 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_52 : HasGrade 1 (52,7) := mkG p_52 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_56 : Imp 56 5 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_56 : HasGrade 1 (56,5) := mkG p_56 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_67 : Imp 67 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_67 : HasGrade 1 (67,7) := mkG p_67 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_69 : Imp 69 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_69 : HasGrade 1 (69,7) := mkG p_69 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_73 : Imp 73 6 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_73 : HasGrade 1 (73,6) := mkG p_73 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_74 : Imp 74 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_74 : HasGrade 1 (74,7) := mkG p_74 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_76 : Imp 76 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_76 : HasGrade 1 (76,7) := mkG p_76 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_81 : Imp 81 6 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_81 : HasGrade 1 (81,6) := mkG p_81 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_82 : Imp 82 8 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_82 : HasGrade 1 (82,8) := mkG p_82 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_84 : Imp 84 8 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_84 : HasGrade 1 (84,8) := mkG p_84 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_88 : Imp 88 6 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_88 : HasGrade 1 (88,6) := mkG p_88 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_97 : Imp 97 5 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_97 : HasGrade 1 (97,5) := mkG p_97 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_98 : Imp 98 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_98 : HasGrade 1 (98,7) := mkG p_98 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_100 : Imp 100 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_100 : HasGrade 1 (100,7) := mkG p_100 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_104 : Imp 104 5 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_104 : HasGrade 1 (104,5) := mkG p_104 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_131 : Imp 131 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_131 : HasGrade 1 (131,7) := mkG p_131 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_133 : Imp 133 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_133 : HasGrade 1 (133,7) := mkG p_133 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_134 : Imp 134 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_134 : HasGrade 1 (134,7) := mkG p_134 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_137 : Imp 137 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_137 : HasGrade 1 (137,7) := mkG p_137 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_138 : Imp 138 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_138 : HasGrade 1 (138,7) := mkG p_138 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_140 : Imp 140 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_140 : HasGrade 1 (140,7) := mkG p_140 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_145 : Imp 145 5 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_145 : HasGrade 1 (145,5) := mkG p_145 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_146 : Imp 146 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_146 : HasGrade 1 (146,7) := mkG p_146 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_148 : Imp 148 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_148 : HasGrade 1 (148,7) := mkG p_148 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_152 : Imp 152 5 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_152 : HasGrade 1 (152,5) := mkG p_152 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_161 : Imp 161 6 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_161 : HasGrade 1 (161,6) := mkG p_161 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_162 : Imp 162 8 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_162 : HasGrade 1 (162,8) := mkG p_162 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_164 : Imp 164 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_164 : HasGrade 1 (164,7) := mkG p_164 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_168 : Imp 168 6 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_168 : HasGrade 1 (168,6) := mkG p_168 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_193 : Imp 193 5 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_193 : HasGrade 1 (193,5) := mkG p_193 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_194 : Imp 194 6 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_194 : HasGrade 1 (194,6) := mkG p_194 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_196 : Imp 196 7 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_196 : HasGrade 1 (196,7) := mkG p_196 G4ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_200 : Imp 200 5 := mkP P4ok G4ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_200 : HasGrade 1 (200,5) := mkG p_200 G4ok (by decide +kernel)

def P3 : List (ℕ × ℕ) := [(7, 7), (11, 7), (13, 7), (14, 7), (19, 6), (21, 7), (22, 8), (25, 7), (26, 6), (28, 7), (35, 6), (37, 7), (38, 7), (41, 6), (42, 6), (44, 7), (49, 5), (50, 6), (52, 7), (56, 5), (67, 7), (69, 7), (73, 6), (74, 7), (76, 7), (81, 6), (82, 8), (84, 8), (88, 6), (97, 5), (98, 7), (100, 7), (104, 5), (131, 7), (133, 7), (134, 7), (137, 7), (138, 7), (140, 7), (145, 5), (146, 7), (148, 7), (152, 5), (161, 6), (162, 8), (164, 7), (168, 6), (193, 5), (194, 6), (196, 7), (200, 5)] ++ P4
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma P3ok : ∀ e ∈ P3, Imp e.1 e.2 := consFloor p_7 (consFloor p_11 (consFloor p_13 (consFloor p_14 (consFloor p_19 (consFloor p_21 (consFloor p_22 (consFloor p_25 (consFloor p_26 (consFloor p_28 (consFloor p_35 (consFloor p_37 (consFloor p_38 (consFloor p_41 (consFloor p_42 (consFloor p_44 (consFloor p_49 (consFloor p_50 (consFloor p_52 (consFloor p_56 (consFloor p_67 (consFloor p_69 (consFloor p_73 (consFloor p_74 (consFloor p_76 (consFloor p_81 (consFloor p_82 (consFloor p_84 (consFloor p_88 (consFloor p_97 (consFloor p_98 (consFloor p_100 (consFloor p_104 (consFloor p_131 (consFloor p_133 (consFloor p_134 (consFloor p_137 (consFloor p_138 (consFloor p_140 (consFloor p_145 (consFloor p_146 (consFloor p_148 (consFloor p_152 (consFloor p_161 (consFloor p_162 (consFloor p_164 (consFloor p_168 (consFloor p_193 (consFloor p_194 (consFloor p_196 (consFloor p_200 (P4ok)))))))))))))))))))))))))))))))))))))))))))))))))))
def G3 : List (ℕ × ℕ) := [(7, 7), (11, 7), (13, 7), (14, 7), (19, 6), (21, 7), (22, 8), (25, 7), (26, 6), (28, 7), (35, 6), (37, 7), (38, 7), (41, 6), (42, 6), (44, 7), (49, 5), (50, 6), (52, 7), (56, 5), (67, 7), (69, 7), (73, 6), (74, 7), (76, 7), (81, 6), (82, 8), (84, 8), (88, 6), (97, 5), (98, 7), (100, 7), (104, 5), (131, 7), (133, 7), (134, 7), (137, 7), (138, 7), (140, 7), (145, 5), (146, 7), (148, 7), (152, 5), (161, 6), (162, 8), (164, 7), (168, 6), (193, 5), (194, 6), (196, 7), (200, 5)] ++ G4
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma G3ok : ∀ e ∈ G3, HasGrade 1 e := consGrade g_7 (consGrade g_11 (consGrade g_13 (consGrade g_14 (consGrade g_19 (consGrade g_21 (consGrade g_22 (consGrade g_25 (consGrade g_26 (consGrade g_28 (consGrade g_35 (consGrade g_37 (consGrade g_38 (consGrade g_41 (consGrade g_42 (consGrade g_44 (consGrade g_49 (consGrade g_50 (consGrade g_52 (consGrade g_56 (consGrade g_67 (consGrade g_69 (consGrade g_73 (consGrade g_74 (consGrade g_76 (consGrade g_81 (consGrade g_82 (consGrade g_84 (consGrade g_88 (consGrade g_97 (consGrade g_98 (consGrade g_100 (consGrade g_104 (consGrade g_131 (consGrade g_133 (consGrade g_134 (consGrade g_137 (consGrade g_138 (consGrade g_140 (consGrade g_145 (consGrade g_146 (consGrade g_148 (consGrade g_152 (consGrade g_161 (consGrade g_162 (consGrade g_164 (consGrade g_168 (consGrade g_193 (consGrade g_194 (consGrade g_196 (consGrade g_200 (G4ok)))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_3 : Imp 3 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_3 : HasGrade 1 (3,9) := mkG p_3 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_5 : Imp 5 10 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_5 : HasGrade 1 (5,10) := mkG p_5 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_6 : Imp 6 10 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_6 : HasGrade 1 (6,10) := mkG p_6 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_9 : Imp 9 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_9 : HasGrade 1 (9,9) := mkG p_9 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_10 : Imp 10 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_10 : HasGrade 1 (10,9) := mkG p_10 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_12 : Imp 12 10 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_12 : HasGrade 1 (12,10) := mkG p_12 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_17 : Imp 17 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_17 : HasGrade 1 (17,9) := mkG p_17 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_18 : Imp 18 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_18 : HasGrade 1 (18,9) := mkG p_18 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_20 : Imp 20 10 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_20 : HasGrade 1 (20,10) := mkG p_20 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_24 : Imp 24 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_24 : HasGrade 1 (24,9) := mkG p_24 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_33 : Imp 33 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_33 : HasGrade 1 (33,9) := mkG p_33 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_34 : Imp 34 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_34 : HasGrade 1 (34,9) := mkG p_34 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_36 : Imp 36 10 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_36 : HasGrade 1 (36,10) := mkG p_36 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_40 : Imp 40 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_40 : HasGrade 1 (40,9) := mkG p_40 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_48 : Imp 48 8 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_48 : HasGrade 1 (48,8) := mkG p_48 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_65 : Imp 65 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_65 : HasGrade 1 (65,9) := mkG p_65 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_66 : Imp 66 10 := mkP P3ok G3ok (by decide +kernel)
def qG_66 : List (ℕ × ℕ) := [(86, 7), (98, 7), (74, 7), (67, 7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qG_66ok : ∀ e ∈ qG_66, HasGrade 1 e := consGrade g_86 (consGrade g_98 (consGrade g_74 (consGrade g_67 (G5ok))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_66 : HasGrade 1 (66,10) := mkGA p_66 qG_66ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_68 : Imp 68 10 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_68 : HasGrade 1 (68,10) := mkG p_68 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_72 : Imp 72 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_72 : HasGrade 1 (72,9) := mkG p_72 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_80 : Imp 80 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_80 : HasGrade 1 (80,9) := mkG p_80 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_96 : Imp 96 8 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_96 : HasGrade 1 (96,8) := mkG p_96 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_129 : Imp 129 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_129 : HasGrade 1 (129,9) := mkG p_129 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_130 : Imp 130 10 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_130 : HasGrade 1 (130,10) := mkG p_130 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_132 : Imp 132 10 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_132 : HasGrade 1 (132,10) := mkG p_132 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_136 : Imp 136 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_136 : HasGrade 1 (136,9) := mkG p_136 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_144 : Imp 144 8 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_144 : HasGrade 1 (144,8) := mkG p_144 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_160 : Imp 160 9 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_160 : HasGrade 1 (160,9) := mkG p_160 G3ok (by decide +kernel)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_192 : Imp 192 8 := mkP P3ok G3ok (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_192 : HasGrade 1 (192,8) := mkG p_192 G3ok (by decide +kernel)

def P2 : List (ℕ × ℕ) := [(3, 9), (5, 10), (6, 10), (9, 9), (10, 9), (12, 10), (17, 9), (18, 9), (20, 10), (24, 9), (33, 9), (34, 9), (36, 10), (40, 9), (48, 8), (65, 9), (66, 10), (68, 10), (72, 9), (80, 9), (96, 8), (129, 9), (130, 10), (132, 10), (136, 9), (144, 8), (160, 9), (192, 8)] ++ P3
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma P2ok : ∀ e ∈ P2, Imp e.1 e.2 := consFloor p_3 (consFloor p_5 (consFloor p_6 (consFloor p_9 (consFloor p_10 (consFloor p_12 (consFloor p_17 (consFloor p_18 (consFloor p_20 (consFloor p_24 (consFloor p_33 (consFloor p_34 (consFloor p_36 (consFloor p_40 (consFloor p_48 (consFloor p_65 (consFloor p_66 (consFloor p_68 (consFloor p_72 (consFloor p_80 (consFloor p_96 (consFloor p_129 (consFloor p_130 (consFloor p_132 (consFloor p_136 (consFloor p_144 (consFloor p_160 (consFloor p_192 (P3ok))))))))))))))))))))))))))))
def G2 : List (ℕ × ℕ) := [(3, 9), (5, 10), (6, 10), (9, 9), (10, 9), (12, 10), (17, 9), (18, 9), (20, 10), (24, 9), (33, 9), (34, 9), (36, 10), (40, 9), (48, 8), (65, 9), (66, 10), (68, 10), (72, 9), (80, 9), (96, 8), (129, 9), (130, 10), (132, 10), (136, 9), (144, 8), (160, 9), (192, 8)] ++ G3
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma G2ok : ∀ e ∈ G2, HasGrade 1 e := consGrade g_3 (consGrade g_5 (consGrade g_6 (consGrade g_9 (consGrade g_10 (consGrade g_12 (consGrade g_17 (consGrade g_18 (consGrade g_20 (consGrade g_24 (consGrade g_33 (consGrade g_34 (consGrade g_36 (consGrade g_40 (consGrade g_48 (consGrade g_65 (consGrade g_66 (consGrade g_68 (consGrade g_72 (consGrade g_80 (consGrade g_96 (consGrade g_129 (consGrade g_130 (consGrade g_132 (consGrade g_136 (consGrade g_144 (consGrade g_160 (consGrade g_192 (G3ok))))))))))))))))))))))))))))

def qP_1 : List (ℕ × ℕ) := [(137, 7), (67, 7), (25, 7), (11, 7), (129, 9), (65, 9), (33, 9), (17, 9), (9, 9), (5, 10), (3, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qP_1ok : ∀ e ∈ qP_1, Imp e.1 e.2 := consFloor p_137 (consFloor p_67 (consFloor p_25 (consFloor p_11 (consFloor p_129 (consFloor p_65 (consFloor p_33 (consFloor p_17 (consFloor p_9 (consFloor p_5 (consFloor p_3 (P5ok)))))))))))
def qPG_1 : List (ℕ × ℕ) := [(5, 10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qPG_1ok : ∀ e ∈ qPG_1, HasGrade 1 e := consGrade g_5 (G5ok)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_1 : Imp 1 12 := mkPA qP_1ok qPG_1ok (by decide +kernel)
def qG_1 : List (ℕ × ℕ) := [(137, 7), (131, 7), (67, 7), (25, 7), (11, 7), (129, 9), (65, 9), (33, 9), (17, 9), (9, 9), (5, 10), (3, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qG_1ok : ∀ e ∈ qG_1, HasGrade 1 e := consGrade g_137 (consGrade g_131 (consGrade g_67 (consGrade g_25 (consGrade g_11 (consGrade g_129 (consGrade g_65 (consGrade g_33 (consGrade g_17 (consGrade g_9 (consGrade g_5 (consGrade g_3 (G5ok))))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_1 : HasGrade 1 (1,12) := mkGA p_1 qG_1ok (by decide +kernel)

def qP_2 : List (ℕ × ℕ) := [(43, 5), (42, 6), (35, 6), (11, 7), (130, 10), (66, 10), (34, 9), (18, 9), (10, 9), (6, 10), (3, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qP_2ok : ∀ e ∈ qP_2, Imp e.1 e.2 := consFloor p_43 (consFloor p_42 (consFloor p_35 (consFloor p_11 (consFloor p_130 (consFloor p_66 (consFloor p_34 (consFloor p_18 (consFloor p_10 (consFloor p_6 (consFloor p_3 (P5ok)))))))))))
def qPG_2 : List (ℕ × ℕ) := [(6, 10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qPG_2ok : ∀ e ∈ qPG_2, HasGrade 1 e := consGrade g_6 (G5ok)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_2 : Imp 2 12 := mkPA qP_2ok qPG_2ok (by decide +kernel)
def qG_2 : List (ℕ × ℕ) := [(43, 5), (50, 6), (42, 6), (35, 6), (26, 6), (19, 6), (11, 7), (130, 10), (66, 10), (34, 9), (18, 9), (10, 9), (6, 10), (3, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qG_2ok : ∀ e ∈ qG_2, HasGrade 1 e := consGrade g_43 (consGrade g_50 (consGrade g_42 (consGrade g_35 (consGrade g_26 (consGrade g_19 (consGrade g_11 (consGrade g_130 (consGrade g_66 (consGrade g_34 (consGrade g_18 (consGrade g_10 (consGrade g_6 (consGrade g_3 (G5ok))))))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_2 : HasGrade 1 (2,12) := mkGA p_2 qG_2ok (by decide +kernel)

def qP_4 : List (ℕ × ℕ) := [(86, 7), (164, 7), (140, 7), (133, 7), (44, 7), (38, 7), (37, 7), (13, 7), (132, 10), (68, 10), (36, 10), (20, 10), (12, 10), (6, 10), (5, 10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qP_4ok : ∀ e ∈ qP_4, Imp e.1 e.2 := consFloor p_86 (consFloor p_164 (consFloor p_140 (consFloor p_133 (consFloor p_44 (consFloor p_38 (consFloor p_37 (consFloor p_13 (consFloor p_132 (consFloor p_68 (consFloor p_36 (consFloor p_20 (consFloor p_12 (consFloor p_6 (consFloor p_5 (P5ok)))))))))))))))
def qPG_4 : List (ℕ × ℕ) := [(132, 10), (68, 10), (36, 10), (20, 10), (12, 10), (6, 10), (5, 10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qPG_4ok : ∀ e ∈ qPG_4, HasGrade 1 e := consGrade g_132 (consGrade g_68 (consGrade g_36 (consGrade g_20 (consGrade g_12 (consGrade g_6 (consGrade g_5 (G5ok)))))))
noncomputable def p0Chk4 (p : ℕ × ℕ × ℕ × ℕ) : Bool := !chk false (qP_4) 4 12 0 p.1 p.2.1 p.2.2.1 p.2.2.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p0Pass4_0 : p0Chk4 ((1 <<< 41), 0, 0x20000000000000002a00000000000000220000002a00000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p0Pass4_1 : p0Chk4 ((1 <<< 41), 0, 0x300000001c0000003f00000015c000003ff000001dfc000015c0000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p0Pass4_2 : p0Chk4 (0x800000000000000200000000200000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p0Pass4_3 : p0Chk4 (0x20000000000000000200000000000000000000000002000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p0Pass4_4 : p0Chk4 (0x82000002000000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p0Pass4_5 : p0Chk4 (0x2080000000000000020000000880000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p0Pass4_6 : p0Chk4 (0x300000001c0000003f000000154000003ff0000015dc0000155d000000000, 1, FF, 1) = true := by decide +kernel
def p0Cases4 : List (ℕ × ℕ × ℕ × ℕ) := [((1 <<< 41), 0, 0x20000000000000002a00000000000000220000002a00000000000, 0), ((1 <<< 41), 0, 0x300000001c0000003f00000015c000003ff000001dfc000015c0000000000, 1), (0x800000000000000200000000200000000000, 0, FF, 1), (0x20000000000000000200000000000000000000000002000000000, 0, FF, 1), (0x82000002000000000000, 0, FF, 1), (0x2080000000000000020000000880000000000, 0, FF, 1), (0x300000001c0000003f000000154000003ff0000015dc0000155d000000000, 1, FF, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0Cover4 : mFull p0Cases4 = true := by decide +kernel
lemma p0All4 : ∀ p ∈ p0Cases4, p0Chk4 p = true := by
  intro p hp
  simp only [p0Cases4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p0Pass4_0
  · exact p0Pass4_1
  · exact p0Pass4_2
  · exact p0Pass4_3
  · exact p0Pass4_4
  · exact p0Pass4_5
  · exact p0Pass4_6
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT4_1 : chk true (qPG_4) 4 12 1 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT4_2 : chk false (qP_4) 4 12 2 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT4_3 : chk false (qP_4) 4 12 3 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT4_4 : chk false (qP_4) 4 12 4 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT4_5 : chk false (qP_4) 4 12 5 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT4_6 : chk false (qP_4) 4 12 6 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT4_7 : chk false (qP_4) 4 12 7 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT4_8 : chk false (qP_4) 4 12 8 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT4_9 : chk false (qP_4) 4 12 9 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT4_10 : chk false (qP_4) 4 12 10 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT4_11 : chk false (qP_4) 4 12 11 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT4_12 : chk false (qP_4) 4 12 12 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_4 : Imp 4 13 := by
  refine imp_of_g1 (Q := qP_4) (Q1 := qPG_4) (Z := 4) (L := 13) (by decide +kernel) (by decide +kernel) (by decide)
    qP_4ok qPG_4ok (Or.inr fun t ht => ?_)
  interval_cases t
  · simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨p0Cases4, p0Cover4, fun p hp => by simpa only [p0Chk4, Bool.not_eq_true'] using p0All4 p hp⟩
  · simp only [↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT4_1⟩
  · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT4_2⟩
  · simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT4_3⟩
  · simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT4_4⟩
  · simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT4_5⟩
  · simp only [show (6 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT4_6⟩
  · simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT4_7⟩
  · simp only [show (8 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT4_8⟩
  · simp only [show (9 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT4_9⟩
  · simp only [show (10 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT4_10⟩
  · simp only [show (11 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT4_11⟩
  · simp only [show (12 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT4_12⟩

def qG_4 : List (ℕ × ℕ) := [(86, 7), (196, 7), (164, 7), (140, 7), (134, 7), (133, 7), (100, 7), (76, 7), (69, 7), (44, 7), (38, 7), (37, 7), (14, 7), (13, 7), (7, 7), (132, 10), (68, 10), (36, 10), (20, 10), (12, 10), (6, 10), (5, 10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qG_4ok : ∀ e ∈ qG_4, HasGrade 1 e := consGrade g_86 (consGrade g_196 (consGrade g_164 (consGrade g_140 (consGrade g_134 (consGrade g_133 (consGrade g_100 (consGrade g_76 (consGrade g_69 (consGrade g_44 (consGrade g_38 (consGrade g_37 (consGrade g_14 (consGrade g_13 (consGrade g_7 (consGrade g_132 (consGrade g_68 (consGrade g_36 (consGrade g_20 (consGrade g_12 (consGrade g_6 (consGrade g_5 (G5ok))))))))))))))))))))))
noncomputable def testGrade4 (p : ℕ × ℕ × ℕ × ℕ) : Bool := !chk true (qG_4) 4 13 1 p.1 p.2.1 p.2.2.1 p.2.2.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_0 : testGrade4 ((1 <<< 37), 0, 0x2000000028000000000000002a000000000000002a2000002280000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_1 : testGrade4 ((1 <<< 37), 0, 0x10000000140000003f00000015c000003ff0000015dc00001d7c000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_2 : testGrade4 ((1 <<< 41), 0, 0x20000000000000000000000000000000020000000a00000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_3 : testGrade4 ((1 <<< 41), 0, 0x2a00000000000000200000002000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_4 : testGrade4 ((1 <<< 41), 0, 0x300000001c0000003f00000015c000003ff000001dfc000015c0000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_5 : testGrade4 ((1 <<< 45), 0, 0x2200000000000000202000002000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_6 : testGrade4 ((1 <<< 45), 0, 0x300000003c0000003f0000001dc000003ff000001fdc00001c00000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_7 : testGrade4 ((1 <<< 49), 0, 0x2000000028000000020000002a800000000000000aa000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_8 : testGrade4 ((1 <<< 49), 0, 0x10000000140000003d000000154000003ff00000355c00000000000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_9 : testGrade4 (0x80000000200000000000000000000000000000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_10 : testGrade4 (0x100000001400000035000000154000003ff00000155c00001d5d000000000, 1, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_11 : testGrade4 (0x82000000000000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_12 : testGrade4 (0x20000000000000002000000000000000000000000000000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_13 : testGrade4 (0x800000000000000020000000000000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_14 : testGrade4 (0x200000000080000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass4_15 : testGrade4 (0x2000000008000000020000000080000000000000008000000000000000000, 0, FF, 1) = true := by decide +kernel
def gCases4 : List (ℕ × ℕ × ℕ × ℕ) := [((1 <<< 37), 0, 0x2000000028000000000000002a000000000000002a2000002280000000000, 0), ((1 <<< 37), 0, 0x10000000140000003f00000015c000003ff0000015dc00001d7c000000000, 1), ((1 <<< 41), 0, 0x20000000000000000000000000000000020000000a00000000000, 0), ((1 <<< 41), 0, 0x2a00000000000000200000002000000000000, 0), ((1 <<< 41), 0, 0x300000001c0000003f00000015c000003ff000001dfc000015c0000000000, 1), ((1 <<< 45), 0, 0x2200000000000000202000002000000000000, 0), ((1 <<< 45), 0, 0x300000003c0000003f0000001dc000003ff000001fdc00001c00000000000, 1), ((1 <<< 49), 0, 0x2000000028000000020000002a800000000000000aa000000000000000000, 0), ((1 <<< 49), 0, 0x10000000140000003d000000154000003ff00000355c00000000000000000, 1), (0x80000000200000000000000000000000000000000000, 0, FF, 1), (0x100000001400000035000000154000003ff00000155c00001d5d000000000, 1, FF, 1), (0x82000000000000000000, 0, FF, 1), (0x20000000000000002000000000000000000000000000000000000, 0, FF, 1), (0x800000000000000020000000000000000000, 0, FF, 1), (0x200000000080000000000, 0, FF, 1), (0x2000000008000000020000000080000000000000008000000000000000000, 0, FF, 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cover4 : mFull gCases4 = true := by decide +kernel
lemma checked4 : ∀ p ∈ gCases4, testGrade4 p = true := by
  intro p hp
  simp only [gCases4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pass4_0
  · exact pass4_1
  · exact pass4_2
  · exact pass4_3
  · exact pass4_4
  · exact pass4_5
  · exact pass4_6
  · exact pass4_7
  · exact pass4_8
  · exact pass4_9
  · exact pass4_10
  · exact pass4_11
  · exact pass4_12
  · exact pass4_13
  · exact pass4_14
  · exact pass4_15
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma strong4 (floor : Imp 4 13) (prior : ∀ e ∈ qG_4, HasGrade 1 e) : HasGrade 1 (4,13) := by
  apply gradeFromFloor (t := 1) floor (by decide +kernel) (by decide +kernel)
  intro S sw hl
  refine rejectMinimum (Q := qG_4) (L := 14) (by decide +kernel) (by decide) (by decide) ?_ sw hl floor gCases4 cover4 ?_
  · intro e he
    exact prior e he
  · intro e he
    have h := checked4 e he
    simpa only [testGrade4, Bool.not_eq_true'] using h
lemma g_4 : HasGrade 1 (4,13) := strong4 p_4 qG_4ok

def qP_8 : List (ℕ × ℕ) := [(138, 7), (74, 7), (25, 7), (11, 7), (136, 9), (72, 9), (40, 9), (24, 9), (12, 10), (10, 9), (9, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qP_8ok : ∀ e ∈ qP_8, Imp e.1 e.2 := consFloor p_138 (consFloor p_74 (consFloor p_25 (consFloor p_11 (consFloor p_136 (consFloor p_72 (consFloor p_40 (consFloor p_24 (consFloor p_12 (consFloor p_10 (consFloor p_9 (P5ok)))))))))))
def qPG_8 : List (ℕ × ℕ) := [(12, 10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qPG_8ok : ∀ e ∈ qPG_8, HasGrade 1 e := consGrade g_12 (G5ok)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_8 : Imp 8 12 := mkPA qP_8ok qPG_8ok (by decide +kernel)
def qG_8 : List (ℕ × ℕ) := [(138, 7), (137, 7), (74, 7), (25, 7), (11, 7), (136, 9), (72, 9), (40, 9), (24, 9), (12, 10), (10, 9), (9, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qG_8ok : ∀ e ∈ qG_8, HasGrade 1 e := consGrade g_138 (consGrade g_137 (consGrade g_74 (consGrade g_25 (consGrade g_11 (consGrade g_136 (consGrade g_72 (consGrade g_40 (consGrade g_24 (consGrade g_12 (consGrade g_10 (consGrade g_9 (G5ok))))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma g_8 : HasGrade 1 (8,12) := mkGA p_8 qG_8ok (by decide +kernel)

def qP_16 : List (ℕ × ℕ) := [(146, 7), (82, 8), (25, 7), (21, 7), (48, 8), (24, 9), (20, 10), (17, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qP_16ok : ∀ e ∈ qP_16, Imp e.1 e.2 := consFloor p_146 (consFloor p_82 (consFloor p_25 (consFloor p_21 (consFloor p_48 (consFloor p_24 (consFloor p_20 (consFloor p_17 (P5ok))))))))
def qPG_16 : List (ℕ × ℕ) := [(20, 10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qPG_16ok : ∀ e ∈ qPG_16, HasGrade 1 e := consGrade g_20 (G5ok)
noncomputable def p0Chk16 (p : ℕ × ℕ × ℕ × ℕ) : Bool := !chk false (qP_16) 16 11 0 p.1 p.2.1 p.2.2.1 p.2.2.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p0Pass16_0 : p0Chk16 (0xa000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p0Pass16_1 : p0Chk16 (0x20000000000000000200000000000000000000002020000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p0Pass16_2 : p0Chk16 (0x2000000000200000002000000a00000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p0Pass16_3 : p0Chk16 (0x300000001c0000003f0000001dc000003fd000003fdc000015d5000000000, 1, FF, 1) = true := by decide +kernel
def p0Cases16 : List (ℕ × ℕ × ℕ × ℕ) := [(0xa000000000, 0, FF, 1), (0x20000000000000000200000000000000000000002020000000000, 0, FF, 1), (0x2000000000200000002000000a00000000000, 0, FF, 1), (0x300000001c0000003f0000001dc000003fd000003fdc000015d5000000000, 1, FF, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0Cover16 : mFull p0Cases16 = true := by decide +kernel
lemma p0All16 : ∀ p ∈ p0Cases16, p0Chk16 p = true := by
  intro p hp
  simp only [p0Cases16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact p0Pass16_0
  · exact p0Pass16_1
  · exact p0Pass16_2
  · exact p0Pass16_3
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT16_1 : chk true (qPG_16) 16 11 1 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT16_2 : chk false (qP_16) 16 11 2 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT16_3 : chk false (qP_16) 16 11 3 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT16_4 : chk false (qP_16) 16 11 4 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT16_5 : chk false (qP_16) 16 11 5 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT16_6 : chk false (qP_16) 16 11 6 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT16_7 : chk false (qP_16) 16 11 7 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT16_8 : chk false (qP_16) 16 11 8 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT16_9 : chk false (qP_16) 16 11 9 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT16_10 : chk false (qP_16) 16 11 10 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pT16_11 : chk false (qP_16) 16 11 11 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_16 : Imp 16 12 := by
  refine imp_of_g1 (Q := qP_16) (Q1 := qPG_16) (Z := 16) (L := 12) (by decide +kernel) (by decide +kernel) (by decide)
    qP_16ok qPG_16ok (Or.inr fun t ht => ?_)
  interval_cases t
  · simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨p0Cases16, p0Cover16, fun p hp => by simpa only [p0Chk16, Bool.not_eq_true'] using p0All16 p hp⟩
  · simp only [↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT16_1⟩
  · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT16_2⟩
  · simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT16_3⟩
  · simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT16_4⟩
  · simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT16_5⟩
  · simp only [show (6 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT16_6⟩
  · simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT16_7⟩
  · simp only [show (8 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT16_8⟩
  · simp only [show (9 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT16_9⟩
  · simp only [show (10 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT16_10⟩
  · simp only [show (11 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact pT16_11⟩

def qG_16 : List (ℕ × ℕ) := [(146, 7), (82, 8), (28, 7), (25, 7), (48, 8), (24, 9), (20, 10), (17, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qG_16ok : ∀ e ∈ qG_16, HasGrade 1 e := consGrade g_146 (consGrade g_82 (consGrade g_28 (consGrade g_25 (consGrade g_48 (consGrade g_24 (consGrade g_20 (consGrade g_17 (G5ok))))))))
noncomputable def testGrade16 (p : ℕ × ℕ × ℕ × ℕ) : Bool := !chk true (qG_16) 16 12 1 p.1 p.2.1 p.2.2.1 p.2.2.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass16_0 : testGrade16 ((1 <<< 37), 0, 0x2000000038000000000000002a4000003ff000003ffc00003ffc000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass16_1 : testGrade16 ((1 <<< 37), 0, 0x10000000040000003f0000001580000000000000000000000000000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass16_2 : testGrade16 ((1 <<< 39), 0, 0x2000000000000000000000002200000000000000002000002800000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass16_3 : testGrade16 ((1 <<< 39), 0, 0x100000003c0000003f0000001dc000003ff000003fdc000017f0000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass16_4 : testGrade16 (0x10000000040000003f00000015c000003fd000001ddc000017d5000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass16_5 : testGrade16 (0x8000000000000000000000000000000000000002000000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass16_6 : testGrade16 (0x800000000000000000000000820000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass16_7 : testGrade16 (0x2000000020000000000000000000000000200000000000000000000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass16_8 : testGrade16 (0x10000000000000000000000000000000222000000000000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass16_9 : testGrade16 (0x2200000000000000000000000000000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass16_10 : testGrade16 (0, 1, FF, 1) = true := by decide +kernel
def gCases16 : List (ℕ × ℕ × ℕ × ℕ) := [((1 <<< 37), 0, 0x2000000038000000000000002a4000003ff000003ffc00003ffc000000000, 0), ((1 <<< 37), 0, 0x10000000040000003f0000001580000000000000000000000000000000000, 1), ((1 <<< 39), 0, 0x2000000000000000000000002200000000000000002000002800000000000, 0), ((1 <<< 39), 0, 0x100000003c0000003f0000001dc000003ff000003fdc000017f0000000000, 1), (0x10000000040000003f00000015c000003fd000001ddc000017d5000000000, 0, FF, 1), (0x8000000000000000000000000000000000000002000000000000, 0, FF, 1), (0x800000000000000000000000820000000000, 0, FF, 1), (0x2000000020000000000000000000000000200000000000000000000000000, 0, FF, 1), (0x10000000000000000000000000000000222000000000000000000, 0, FF, 1), (0x2200000000000000000000000000000000000, 0, FF, 1), (0, 1, FF, 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cover16 : mFull gCases16 = true := by decide +kernel
lemma checked16 : ∀ p ∈ gCases16, testGrade16 p = true := by
  intro p hp
  simp only [gCases16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pass16_0
  · exact pass16_1
  · exact pass16_2
  · exact pass16_3
  · exact pass16_4
  · exact pass16_5
  · exact pass16_6
  · exact pass16_7
  · exact pass16_8
  · exact pass16_9
  · exact pass16_10
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma strong16 (floor : Imp 16 12) (prior : ∀ e ∈ qG_16, HasGrade 1 e) : HasGrade 1 (16,12) := by
  apply gradeFromFloor (t := 1) floor (by decide +kernel) (by decide +kernel)
  intro S sw hl
  refine rejectMinimum (Q := qG_16) (L := 13) (by decide +kernel) (by decide) (by decide) ?_ sw hl floor gCases16 cover16 ?_
  · intro e he
    exact prior e he
  · intro e he
    have h := checked16 e he
    simpa only [testGrade16, Bool.not_eq_true'] using h
lemma g_16 : HasGrade 1 (16,12) := strong16 p_16 qG_16ok

def qP_32 : List (ℕ × ℕ) := [(162, 8), (98, 7), (40, 9), (36, 10), (33, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qP_32ok : ∀ e ∈ qP_32, Imp e.1 e.2 := consFloor p_162 (consFloor p_98 (consFloor p_40 (consFloor p_36 (consFloor p_33 (P5ok)))))
def qPG_32 : List (ℕ × ℕ) := [(36, 10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qPG_32ok : ∀ e ∈ qPG_32, HasGrade 1 e := consGrade g_36 (G5ok)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_32 : Imp 32 12 := mkPA qP_32ok qPG_32ok (by decide +kernel)
def qG_32 : List (ℕ × ℕ) := [(162, 8), (98, 7), (48, 8), (40, 9), (36, 10), (33, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qG_32ok : ∀ e ∈ qG_32, HasGrade 1 e := consGrade g_162 (consGrade g_98 (consGrade g_48 (consGrade g_40 (consGrade g_36 (consGrade g_33 (G5ok))))))
noncomputable def testGrade32 (p : ℕ × ℕ × ℕ × ℕ) : Bool := !chk true (qG_32) 32 12 1 p.1 p.2.1 p.2.2.1 p.2.2.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass32_0 : testGrade32 (0x40000000800000000000000002000000820000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass32_1 : testGrade32 (0x2000000000000000280000002080000000000000000000002082000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass32_2 : testGrade32 (0x100000003c00000013000000174000003ff000003fdc0000175d000000000, 1, FF, 1) = true := by decide +kernel
def gCases32 : List (ℕ × ℕ × ℕ × ℕ) := [(0x40000000800000000000000002000000820000000000, 0, FF, 1), (0x2000000000000000280000002080000000000000000000002082000000000, 0, FF, 1), (0x100000003c00000013000000174000003ff000003fdc0000175d000000000, 1, FF, 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cover32 : mFull gCases32 = true := by decide +kernel
lemma checked32 : ∀ p ∈ gCases32, testGrade32 p = true := by
  intro p hp
  simp only [gCases32, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact pass32_0
  · exact pass32_1
  · exact pass32_2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma strong32 (floor : Imp 32 12) (prior : ∀ e ∈ qG_32, HasGrade 1 e) : HasGrade 1 (32,12) := by
  apply gradeFromFloor (t := 1) floor (by decide +kernel) (by decide +kernel)
  intro S sw hl
  refine rejectMinimum (Q := qG_32) (L := 13) (by decide +kernel) (by decide) (by decide) ?_ sw hl floor gCases32 cover32 ?_
  · intro e he
    exact prior e he
  · intro e he
    have h := checked32 e he
    simpa only [testGrade32, Bool.not_eq_true'] using h
lemma g_32 : HasGrade 1 (32,12) := strong32 p_32 qG_32ok

def qP_64 : List (ℕ × ℕ) := [(192, 8), (96, 8), (80, 9), (72, 9), (68, 10), (66, 10), (65, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qP_64ok : ∀ e ∈ qP_64, Imp e.1 e.2 := consFloor p_192 (consFloor p_96 (consFloor p_80 (consFloor p_72 (consFloor p_68 (consFloor p_66 (consFloor p_65 (P5ok)))))))
def qPG_64 : List (ℕ × ℕ) := [(66, 10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qPG_64ok : ∀ e ∈ qPG_64, HasGrade 1 e := consGrade g_66 (G5ok)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_64 : Imp 64 12 := mkPA qP_64ok qPG_64ok (by decide +kernel)
def qG_64 : List (ℕ × ℕ) := [(192, 8), (96, 8), (80, 9), (72, 9), (68, 10), (66, 10), (65, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qG_64ok : ∀ e ∈ qG_64, HasGrade 1 e := consGrade g_192 (consGrade g_96 (consGrade g_80 (consGrade g_72 (consGrade g_68 (consGrade g_66 (consGrade g_65 (G5ok)))))))
noncomputable def testGrade64 (p : ℕ × ℕ × ℕ × ℕ) : Bool := !chk true (qG_64) 64 12 1 p.1 p.2.1 p.2.2.1 p.2.2.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass64_0 : testGrade64 (0x200000000000000000000000200000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass64_1 : testGrade64 (0x2000000000000000000000002020000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass64_2 : testGrade64 (0x300000003c0000003f0000001dc000003ff000003ffc00001ddf000000000, 1, FF, 1) = true := by decide +kernel
def gCases64 : List (ℕ × ℕ × ℕ × ℕ) := [(0x200000000000000000000000200000000000, 0, FF, 1), (0x2000000000000000000000002020000000000, 0, FF, 1), (0x300000003c0000003f0000001dc000003ff000003ffc00001ddf000000000, 1, FF, 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cover64 : mFull gCases64 = true := by decide +kernel
lemma checked64 : ∀ p ∈ gCases64, testGrade64 p = true := by
  intro p hp
  simp only [gCases64, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact pass64_0
  · exact pass64_1
  · exact pass64_2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma strong64 (floor : Imp 64 12) (prior : ∀ e ∈ qG_64, HasGrade 1 e) : HasGrade 1 (64,12) := by
  apply gradeFromFloor (t := 1) floor (by decide +kernel) (by decide +kernel)
  intro S sw hl
  refine rejectMinimum (Q := qG_64) (L := 13) (by decide +kernel) (by decide) (by decide) ?_ sw hl floor gCases64 cover64 ?_
  · intro e he
    exact prior e he
  · intro e he
    have h := checked64 e he
    simpa only [testGrade64, Bool.not_eq_true'] using h
lemma g_64 : HasGrade 1 (64,12) := strong64 p_64 qG_64ok

def qP_128 : List (ℕ × ℕ) := [(137, 7), (192, 8), (160, 9), (136, 9), (132, 10), (130, 10), (129, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qP_128ok : ∀ e ∈ qP_128, Imp e.1 e.2 := consFloor p_137 (consFloor p_192 (consFloor p_160 (consFloor p_136 (consFloor p_132 (consFloor p_130 (consFloor p_129 (P5ok)))))))
def qPG_128 : List (ℕ × ℕ) := [(130, 10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qPG_128ok : ∀ e ∈ qPG_128, HasGrade 1 e := consGrade g_130 (G5ok)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma p_128 : Imp 128 12 := mkPA qP_128ok qPG_128ok (by decide +kernel)
def qG_128 : List (ℕ × ℕ) := [(137, 7), (192, 8), (160, 9), (144, 8), (136, 9), (132, 10), (130, 10), (129, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qG_128ok : ∀ e ∈ qG_128, HasGrade 1 e := consGrade g_137 (consGrade g_192 (consGrade g_160 (consGrade g_144 (consGrade g_136 (consGrade g_132 (consGrade g_130 (consGrade g_129 (G5ok))))))))
noncomputable def testGrade128 (p : ℕ × ℕ × ℕ × ℕ) : Bool := !chk true (qG_128) 128 12 1 p.1 p.2.1 p.2.2.1 p.2.2.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass128_0 : testGrade128 (0x40000000a80000000000000000000000aa0000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma pass128_1 : testGrade128 (0x300000003c0000003b000000354000003ff000003ffc0000355f000000000, 1, FF, 1) = true := by decide +kernel
def gCases128 : List (ℕ × ℕ × ℕ × ℕ) := [(0x40000000a80000000000000000000000aa0000000000, 0, FF, 1), (0x300000003c0000003b000000354000003ff000003ffc0000355f000000000, 1, FF, 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cover128 : mFull gCases128 = true := by decide +kernel
lemma checked128 : ∀ p ∈ gCases128, testGrade128 p = true := by
  intro p hp
  simp only [gCases128, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact pass128_0
  · exact pass128_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma strong128 (floor : Imp 128 12) (prior : ∀ e ∈ qG_128, HasGrade 1 e) : HasGrade 1 (128,12) := by
  apply gradeFromFloor (t := 1) floor (by decide +kernel) (by decide +kernel)
  intro S sw hl
  refine rejectMinimum (Q := qG_128) (L := 13) (by decide +kernel) (by decide) (by decide) ?_ sw hl floor gCases128 cover128 ?_
  · intro e he
    exact prior e he
  · intro e he
    have h := checked128 e he
    simpa only [testGrade128, Bool.not_eq_true'] using h
lemma g_128 : HasGrade 1 (128,12) := strong128 p_128 qG_128ok

def P1 : List (ℕ × ℕ) := [(1, 12), (2, 12), (4, 13), (8, 12), (16, 12), (32, 12), (64, 12), (128, 12)] ++ P2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma P1ok : ∀ e ∈ P1, Imp e.1 e.2 := consFloor p_1 (consFloor p_2 (consFloor p_4 (consFloor p_8 (consFloor p_16 (consFloor p_32 (consFloor p_64 (consFloor p_128 (P2ok))))))))
def G1 : List (ℕ × ℕ) := [(1, 12), (2, 12), (4, 13), (8, 12), (16, 12), (32, 12), (64, 12), (128, 12)] ++ G2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma G1ok : ∀ e ∈ G1, HasGrade 1 e := consGrade g_1 (consGrade g_2 (consGrade g_4 (consGrade g_8 (consGrade g_16 (consGrade g_32 (consGrade g_64 (consGrade g_128 (G2ok))))))))

def basePAct : List (ℕ × ℕ) := [(162, 8), (137, 7), (98, 7), (82, 8), (11, 7), (136, 9), (130, 10), (129, 9), (72, 9), (66, 10), (65, 9), (40, 9), (33, 9), (24, 9), (17, 9), (10, 9), (9, 9), (3, 9), (128, 12), (64, 12), (32, 12), (16, 12), (8, 12), (4, 13), (2, 12), (1, 12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma basePActok : ∀ e ∈ basePAct, Imp e.1 e.2 := consFloor p_162 (consFloor p_137 (consFloor p_98 (consFloor p_82 (consFloor p_11 (consFloor p_136 (consFloor p_130 (consFloor p_129 (consFloor p_72 (consFloor p_66 (consFloor p_65 (consFloor p_40 (consFloor p_33 (consFloor p_24 (consFloor p_17 (consFloor p_10 (consFloor p_9 (consFloor p_3 (consFloor p_128 (consFloor p_64 (consFloor p_32 (consFloor p_16 (consFloor p_8 (consFloor p_4 (consFloor p_2 (consFloor p_1 (P5ok))))))))))))))))))))))))))
def baseGAct : List (ℕ × ℕ) := [(4, 13)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseGActok : ∀ e ∈ baseGAct, HasGrade 1 e := consGrade g_4 (G5ok)
def rootGAct : List (ℕ × ℕ) := [(162, 8), (138, 7), (137, 7), (131, 7), (98, 7), (82, 8), (11, 7), (192, 8), (144, 8), (136, 9), (130, 10), (129, 9), (72, 9), (66, 10), (65, 9), (48, 8), (40, 9), (33, 9), (24, 9), (17, 9), (10, 9), (9, 9), (3, 9), (128, 12), (64, 12), (32, 12), (16, 12), (8, 12), (4, 13), (2, 12), (1, 12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootGActok : ∀ e ∈ rootGAct, HasGrade 1 e := consGrade g_162 (consGrade g_138 (consGrade g_137 (consGrade g_131 (consGrade g_98 (consGrade g_82 (consGrade g_11 (consGrade g_192 (consGrade g_144 (consGrade g_136 (consGrade g_130 (consGrade g_129 (consGrade g_72 (consGrade g_66 (consGrade g_65 (consGrade g_48 (consGrade g_40 (consGrade g_33 (consGrade g_24 (consGrade g_17 (consGrade g_10 (consGrade g_9 (consGrade g_3 (consGrade g_128 (consGrade g_64 (consGrade g_32 (consGrade g_16 (consGrade g_8 (consGrade g_4 (consGrade g_2 (consGrade g_1 (G5ok)))))))))))))))))))))))))))))))
noncomputable def baseChk0 (p : ℕ × ℕ × ℕ × ℕ) : Bool := !chk false (basePAct) 0 14 0 p.1 p.2.1 p.2.2.1 p.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_0 : baseChk0 ((1 <<< 37), 0, 0x10000000340000001d000000154000003ff0000015dc00003f7c000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_1 : baseChk0 ((1 <<< 37), 0, 0x222000000080000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_2 : baseChk0 ((1 <<< 37), 0, 0x2000000008000000220000002a80000000000000080000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_3 : baseChk0 ((1 <<< 37), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_4 : baseChk0 ((1 <<< 41), 0, 0x80000000800000000000000000000000200000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_5 : baseChk0 ((1 <<< 41), 0, 0x200000000000000000000002000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_6 : baseChk0 ((1 <<< 41), 0, 0x20000002000000000000000000000000800000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_7 : baseChk0 ((1 <<< 41), 0, 0x300000003c0000003500000015c000003ff000003ffc000015c0000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_8 : baseChk0 ((1 <<< 41), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_9 : baseChk0 ((1 <<< 43), 0, 0x2a00000000000000222000000800000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_10 : baseChk0 ((1 <<< 43), 0, 0x300000003c0000003f00000015c000003ff000001ddc00003700000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_11 : baseChk0 ((1 <<< 45), 0, 0x2000002000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_12 : baseChk0 ((1 <<< 45), 0, 0x2a80000000000000208000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_13 : baseChk0 ((1 <<< 45), 0, 0x300000003c0000003f000000154000003ff000001f5c00001c00000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_14 : baseChk0 ((1 <<< 47), 0, 0x2000000000000000000000002280000000000000022000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_15 : baseChk0 ((1 <<< 47), 0, 0x100000003c0000003f0000001d4000003ff000003ddc00003000000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_16 : baseChk0 ((1 <<< 49), 0, 0xa80000000000000022000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_17 : baseChk0 ((1 <<< 49), 0, 0x300000003c0000003f000000354000003ff000003ddc00000000000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_18 : baseChk0 ((1 <<< 73), 0, 0x20000000000000000000000022000000000000002a0000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_19 : baseChk0 ((1 <<< 73), 0, 0x100000003c0000003f0000001dc000003ff0000015c000000000000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_20 : baseChk0 ((1 <<< 141), 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_21 : baseChk0 (0x8000000000000000000000000000000020000000000000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_22 : baseChk0 (0x2080000000000000000000000000000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_23 : baseChk0 (0x800000000000000080000000000000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_24 : baseChk0 (0x208000000000000000000, 0, FF, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base0_25 : baseChk0 (0x30000000340000003f000000154000003ff00000155c0000155d000000000, 1, FF, 1) = true := by decide +kernel
def base0Cases : List (ℕ × ℕ × ℕ × ℕ) := [((1 <<< 37), 0, 0x10000000340000001d000000154000003ff0000015dc00003f7c000000000, 0), ((1 <<< 37), 0, 0x222000000080000000000, 0), ((1 <<< 37), 0, 0x2000000008000000220000002a80000000000000080000000000000000000, 0), ((1 <<< 37), 0, 0, 1), ((1 <<< 41), 0, 0x80000000800000000000000000000000200000000000, 0), ((1 <<< 41), 0, 0x200000000000000000000002000000000000, 0), ((1 <<< 41), 0, 0x20000002000000000000000000000000800000000000, 0), ((1 <<< 41), 0, 0x300000003c0000003500000015c000003ff000003ffc000015c0000000000, 0), ((1 <<< 41), 0, 0, 1), ((1 <<< 43), 0, 0x2a00000000000000222000000800000000000, 0), ((1 <<< 43), 0, 0x300000003c0000003f00000015c000003ff000001ddc00003700000000000, 1), ((1 <<< 45), 0, 0x2000002000000000000, 0), ((1 <<< 45), 0, 0x2a80000000000000208000000000000000000, 0), ((1 <<< 45), 0, 0x300000003c0000003f000000154000003ff000001f5c00001c00000000000, 1), ((1 <<< 47), 0, 0x2000000000000000000000002280000000000000022000000000000000000, 0), ((1 <<< 47), 0, 0x100000003c0000003f0000001d4000003ff000003ddc00003000000000000, 1), ((1 <<< 49), 0, 0xa80000000000000022000000000000000000, 0), ((1 <<< 49), 0, 0x300000003c0000003f000000354000003ff000003ddc00000000000000000, 1), ((1 <<< 73), 0, 0x20000000000000000000000022000000000000002a0000000000000000000, 0), ((1 <<< 73), 0, 0x100000003c0000003f0000001dc000003ff0000015c000000000000000000, 1), ((1 <<< 141), 0, FF, 1), (0x8000000000000000000000000000000020000000000000000000, 0, FF, 1), (0x2080000000000000000000000000000000000, 0, FF, 1), (0x800000000000000080000000000000000000, 0, FF, 1), (0x208000000000000000000, 0, FF, 1), (0x30000000340000003f000000154000003ff00000155c0000155d000000000, 1, FF, 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma base0Cover : mFull base0Cases = true := by decide +kernel
lemma base0All : ∀ p ∈ base0Cases, baseChk0 p = true := by
  intro p hp
  simp only [base0Cases, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact base0_22
  · exact base0_23
  · exact base0_24
  · exact base0_25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_1 : chk true (baseGAct) 0 14 1 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_2 : chk false (basePAct) 0 14 2 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_3 : chk false (basePAct) 0 14 3 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_4 : chk false (basePAct) 0 14 4 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_5 : chk false (basePAct) 0 14 5 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_6 : chk false (basePAct) 0 14 6 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_7 : chk false (basePAct) 0 14 7 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_8 : chk false (basePAct) 0 14 8 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_9 : chk false (basePAct) 0 14 9 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_10 : chk false (basePAct) 0 14 10 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_11 : chk false (basePAct) 0 14 11 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_12 : chk false (basePAct) 0 14 12 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_13 : chk false (basePAct) 0 14 13 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_14 : chk false (basePAct) 0 14 14 FF 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma baseFloor : Imp 0 15 := by
  refine imp_of_g1 (Q := basePAct) (Q1 := baseGAct) (Z := 0) (L := 15) (by decide +kernel) (by decide +kernel) (by decide)
    basePActok baseGActok (Or.inr fun t ht => ?_)
  interval_cases t
  · simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨base0Cases, base0Cover, fun p hp => by simpa only [baseChk0, Bool.not_eq_true'] using base0All p hp⟩
  · simp only [↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_1⟩
  · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_2⟩
  · simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_3⟩
  · simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_4⟩
  · simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_5⟩
  · simp only [show (6 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_6⟩
  · simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_7⟩
  · simp only [show (8 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_8⟩
  · simp only [show (9 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_9⟩
  · simp only [show (10 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_10⟩
  · simp only [show (11 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_11⟩
  · simp only [show (12 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_12⟩
  · simp only [show (13 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_13⟩
  · simp only [show (14 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ⟨[(FF, 1, FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact baseT_14⟩

noncomputable def rootCheck (p : ℕ × ℕ × ℕ × ℕ) : Bool := !chk true (rootGAct) 0 15 1 p.1 p.2.1 p.2.2.1 p.2.2.2

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_0 : rootCheck ((1 <<< 37), 0, (1 <<< 49), 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_1 : rootCheck ((1 <<< 37), 0, (1 <<< 45), 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_2 : rootCheck ((1 <<< 37), 0, 0x82000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_3 : rootCheck ((1 <<< 37), 0, 0x2000000000000000000000000000000000000000200000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_4 : rootCheck ((1 <<< 37), 0, 0x2000000000000000020000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_5 : rootCheck ((1 <<< 37), 0, 0x200000000000000000000000080000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_6 : rootCheck ((1 <<< 37), 0, 0x28000000000000000800000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_7 : rootCheck ((1 <<< 37), 0, 0x10000000140000003f00000015c000003ff0000015dc00001d7c000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_8 : rootCheck ((1 <<< 37), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_9 : rootCheck ((1 <<< 41), 0, (1 <<< 45), 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_10 : rootCheck ((1 <<< 41), 0, (1 <<< 49), 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_11 : rootCheck ((1 <<< 41), 0, (1 <<< 47), 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_12 : rootCheck ((1 <<< 41), 0, 0x20000000200000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_13 : rootCheck ((1 <<< 41), 0, 0x2000000000000000080000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_14 : rootCheck ((1 <<< 41), 0, 0x200000000800000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_15 : rootCheck ((1 <<< 41), 0, 0x2000000000000000000000000000000000000000200000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_16 : rootCheck ((1 <<< 41), 0, 0x100000001c0000001500000015c000003ff0000015fc000015c0000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_17 : rootCheck ((1 <<< 41), 0, 0x20000000080000000000000000000000020000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_18 : rootCheck ((1 <<< 41), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_19 : rootCheck ((1 <<< 43), 0, 0x2000000800000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_20 : rootCheck ((1 <<< 43), 0, 0x2200000000000000020000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_21 : rootCheck ((1 <<< 43), 0, 0x2000000028000000000000000800000000000000200000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_22 : rootCheck ((1 <<< 43), 0, 0x10000000140000003f00000015c000003ff000001ddc00003700000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_23 : rootCheck ((1 <<< 43), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_24 : rootCheck ((1 <<< 45), 0, (1 <<< 49), 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_25 : rootCheck ((1 <<< 45), 0, 0x80000000000000000000000002000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_26 : rootCheck ((1 <<< 45), 0, 0x20000000000000002000000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_27 : rootCheck ((1 <<< 45), 0, 0x2000000000000000000000000080000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_28 : rootCheck ((1 <<< 45), 0, 0x8000000000000000200000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_29 : rootCheck ((1 <<< 45), 0, 0x1000000014000000170000001d4000003ff00000375c00001c00000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_30 : rootCheck ((1 <<< 45), 0, 0x200000000000000000000000088000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_31 : rootCheck ((1 <<< 45), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_32 : rootCheck ((1 <<< 47), 0, 0x20000000000000000200000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_33 : rootCheck ((1 <<< 47), 0, 0x800000000000000002000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_34 : rootCheck ((1 <<< 47), 0, 0x2000000000000000000000002000000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_35 : rootCheck ((1 <<< 47), 0, 0x8000000000000000000000000000000020000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_36 : rootCheck ((1 <<< 47), 0, 0x20000000080000000000000208000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_37 : rootCheck ((1 <<< 47), 0, 0x10000000140000003d000000154000003ff000001d5c00003000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_38 : rootCheck ((1 <<< 47), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_39 : rootCheck ((1 <<< 49), 0, 0x100000001400000035000000174000003ff00000355c00000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_40 : rootCheck ((1 <<< 49), 0, 0x80000000000000000000000002000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_41 : rootCheck ((1 <<< 49), 0, 0x8000000000000000800000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_42 : rootCheck ((1 <<< 49), 0, 0x2000000000000000000000000000000000000000020000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_43 : rootCheck ((1 <<< 49), 0, 0x20000002080000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_44 : rootCheck ((1 <<< 49), 0, 0x20000000000000000000000000000000088000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_45 : rootCheck ((1 <<< 49), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_46 : rootCheck ((1 <<< 73), 0, 0x2000000000000000000000000000000000000000080000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_47 : rootCheck ((1 <<< 73), 0, 0x1000000014000000150000003d4000003ff0000017c000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_48 : rootCheck ((1 <<< 73), 0, 0x8000000020000000000000000000000200000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_49 : rootCheck ((1 <<< 73), 0, 0x20000000280000000280000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_50 : rootCheck ((1 <<< 73), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_51 : rootCheck ((1 <<< 75), 0, 0x2000000008000000000000002a00000000000000080000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_52 : rootCheck ((1 <<< 75), 0, 0x10000000340000003f00000015c000003ff00000370000000000000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_53 : rootCheck ((1 <<< 77), 0, 0x2000000000000000000000002000000000000000200000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_54 : rootCheck ((1 <<< 77), 0, 0x100000003c0000003f0000001fc000003ff000001c0000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_55 : rootCheck ((1 <<< 77), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_56 : rootCheck ((1 <<< 79), 0, 0x2000000028000000000000002280000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_57 : rootCheck ((1 <<< 79), 0, 0x10000000140000003f0000001d4000003ff00000300000000000000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_58 : rootCheck ((1 <<< 81), 0, 0x80000002a0000000a80000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_59 : rootCheck ((1 <<< 81), 0, 0x300000003400000015000000354000003ff00000000000000000000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_60 : rootCheck ((1 <<< 139), 0, 0x300000003c0000003f0000003f00000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_61 : rootCheck ((1 <<< 139), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_62 : rootCheck ((1 <<< 141), 0, (1 <<< 145), 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_63 : rootCheck ((1 <<< 141), 0, 0x2000000008000000000000000000000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_64 : rootCheck ((1 <<< 141), 0, 0x10000000340000003f0000001c00000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_65 : rootCheck ((1 <<< 141), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_66 : rootCheck ((1 <<< 143), 0, 0x2000000008000000000000000000000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_67 : rootCheck ((1 <<< 143), 0, 0x10000000340000003f0000003000000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_68 : rootCheck ((1 <<< 143), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_69 : rootCheck ((1 <<< 145), 0, 0x2000000008000000000000000000000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_70 : rootCheck ((1 <<< 145), 0, 0x10000000340000003f0000000000000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_71 : rootCheck ((1 <<< 145), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_72 : rootCheck ((1 <<< 173), 0, 0x300000003c0000003c0000000000000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_73 : rootCheck ((1 <<< 173), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_74 : rootCheck ((1 <<< 177), 0, 0x300000003c000000000000000000000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_75 : rootCheck ((1 <<< 177), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_76 : rootCheck ((1 <<< 207), 0, 0x3000000030000000000000000000000000000000000000000000000000000, 0) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_77 : rootCheck ((1 <<< 207), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_78 : rootCheck ((1 <<< 209), 0, 0x3000000000000000000000000000000000000000000000000000000000000, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_79 : rootCheck ((1 <<< 241), 0, 0, 1) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma case_80 : rootCheck (0x10000000140000001d000000154000003ff00000155c0000155d000000000, 1, FF, 1) = true := by decide +kernel
def firstCases : List (ℕ × ℕ × ℕ × ℕ) := [((1 <<< 37), 0, (1 <<< 49), 0), ((1 <<< 37), 0, (1 <<< 45), 0), ((1 <<< 37), 0, 0x82000000000000000000, 0), ((1 <<< 37), 0, 0x2000000000000000000000000000000000000000200000000000000000000, 0), ((1 <<< 37), 0, 0x2000000000000000020000000000000000000, 0), ((1 <<< 37), 0, 0x200000000000000000000000080000000000, 0), ((1 <<< 37), 0, 0x28000000000000000800000000000000000000000000000000000, 0), ((1 <<< 37), 0, 0x10000000140000003f00000015c000003ff0000015dc00001d7c000000000, 0), ((1 <<< 37), 0, 0, 1), ((1 <<< 41), 0, (1 <<< 45), 0), ((1 <<< 41), 0, (1 <<< 49), 0), ((1 <<< 41), 0, (1 <<< 47), 0), ((1 <<< 41), 0, 0x20000000200000000000000000000000000000000000, 0), ((1 <<< 41), 0, 0x2000000000000000080000000000000000000, 0), ((1 <<< 41), 0, 0x200000000800000000000000000000000000000000000, 0), ((1 <<< 41), 0, 0x2000000000000000000000000000000000000000200000000000000000000, 0), ((1 <<< 41), 0, 0x100000001c0000001500000015c000003ff0000015fc000015c0000000000, 0), ((1 <<< 41), 0, 0x20000000080000000000000000000000020000000000000000000, 0), ((1 <<< 41), 0, 0, 1), ((1 <<< 43), 0, 0x2000000800000000000, 0), ((1 <<< 43), 0, 0x2200000000000000020000000000000000000, 0), ((1 <<< 43), 0, 0x2000000028000000000000000800000000000000200000000000000000000, 0), ((1 <<< 43), 0, 0x10000000140000003f00000015c000003ff000001ddc00003700000000000, 0), ((1 <<< 43), 0, 0, 1), ((1 <<< 45), 0, (1 <<< 49), 0), ((1 <<< 45), 0, 0x80000000000000000000000002000000000000000000, 0), ((1 <<< 45), 0, 0x20000000000000002000000000000000000000000000000000000, 0), ((1 <<< 45), 0, 0x2000000000000000000000000080000000000000000000000000000000000, 0), ((1 <<< 45), 0, 0x8000000000000000200000000000000000000000000000000000, 0), ((1 <<< 45), 0, 0x1000000014000000170000001d4000003ff00000375c00001c00000000000, 0), ((1 <<< 45), 0, 0x200000000000000000000000088000000000000000000, 0), ((1 <<< 45), 0, 0, 1), ((1 <<< 47), 0, 0x20000000000000000200000000000000000000000000000000000, 0), ((1 <<< 47), 0, 0x800000000000000002000000000000000000, 0), ((1 <<< 47), 0, 0x2000000000000000000000002000000000000000000000000000000000000, 0), ((1 <<< 47), 0, 0x8000000000000000000000000000000020000000000000000000, 0), ((1 <<< 47), 0, 0x20000000080000000000000208000000000000000000, 0), ((1 <<< 47), 0, 0x10000000140000003d000000154000003ff000001d5c00003000000000000, 0), ((1 <<< 47), 0, 0, 1), ((1 <<< 49), 0, 0x100000001400000035000000174000003ff00000355c00000000000000000, 0), ((1 <<< 49), 0, 0x80000000000000000000000002000000000000000000, 0), ((1 <<< 49), 0, 0x8000000000000000800000000000000000000000000000000000, 0), ((1 <<< 49), 0, 0x2000000000000000000000000000000000000000020000000000000000000, 0), ((1 <<< 49), 0, 0x20000002080000000000000000000000000000000000, 0), ((1 <<< 49), 0, 0x20000000000000000000000000000000088000000000000000000, 0), ((1 <<< 49), 0, 0, 1), ((1 <<< 73), 0, 0x2000000000000000000000000000000000000000080000000000000000000, 0), ((1 <<< 73), 0, 0x1000000014000000150000003d4000003ff0000017c000000000000000000, 0), ((1 <<< 73), 0, 0x8000000020000000000000000000000200000000000000000000, 0), ((1 <<< 73), 0, 0x20000000280000000280000000000000000000000000000000000, 0), ((1 <<< 73), 0, 0, 1), ((1 <<< 75), 0, 0x2000000008000000000000002a00000000000000080000000000000000000, 0), ((1 <<< 75), 0, 0x10000000340000003f00000015c000003ff00000370000000000000000000, 1), ((1 <<< 77), 0, 0x2000000000000000000000002000000000000000200000000000000000000, 0), ((1 <<< 77), 0, 0x100000003c0000003f0000001fc000003ff000001c0000000000000000000, 0), ((1 <<< 77), 0, 0, 1), ((1 <<< 79), 0, 0x2000000028000000000000002280000000000000000000000000000000000, 0), ((1 <<< 79), 0, 0x10000000140000003f0000001d4000003ff00000300000000000000000000, 1), ((1 <<< 81), 0, 0x80000002a0000000a80000000000000000000000000000000000, 0), ((1 <<< 81), 0, 0x300000003400000015000000354000003ff00000000000000000000000000, 1), ((1 <<< 139), 0, 0x300000003c0000003f0000003f00000000000000000000000000000000000, 0), ((1 <<< 139), 0, 0, 1), ((1 <<< 141), 0, (1 <<< 145), 0), ((1 <<< 141), 0, 0x2000000008000000000000000000000000000000000000000000000000000, 0), ((1 <<< 141), 0, 0x10000000340000003f0000001c00000000000000000000000000000000000, 0), ((1 <<< 141), 0, 0, 1), ((1 <<< 143), 0, 0x2000000008000000000000000000000000000000000000000000000000000, 0), ((1 <<< 143), 0, 0x10000000340000003f0000003000000000000000000000000000000000000, 0), ((1 <<< 143), 0, 0, 1), ((1 <<< 145), 0, 0x2000000008000000000000000000000000000000000000000000000000000, 0), ((1 <<< 145), 0, 0x10000000340000003f0000000000000000000000000000000000000000000, 0), ((1 <<< 145), 0, 0, 1), ((1 <<< 173), 0, 0x300000003c0000003c0000000000000000000000000000000000000000000, 0), ((1 <<< 173), 0, 0, 1), ((1 <<< 177), 0, 0x300000003c000000000000000000000000000000000000000000000000000, 0), ((1 <<< 177), 0, 0, 1), ((1 <<< 207), 0, 0x3000000030000000000000000000000000000000000000000000000000000, 0), ((1 <<< 207), 0, 0, 1), ((1 <<< 209), 0, 0x3000000000000000000000000000000000000000000000000000000000000, 1), ((1 <<< 241), 0, 0, 1), (0x10000000140000001d000000154000003ff00000155c0000155d000000000, 1, FF, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma casesCover : mFull firstCases = true := by decide +kernel
lemma allFirst : ∀ p ∈ firstCases, rootCheck p = true := by
  intro p hp
  simp only [firstCases, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50
  · exact case_51
  · exact case_52
  · exact case_53
  · exact case_54
  · exact case_55
  · exact case_56
  · exact case_57
  · exact case_58
  · exact case_59
  · exact case_60
  · exact case_61
  · exact case_62
  · exact case_63
  · exact case_64
  · exact case_65
  · exact case_66
  · exact case_67
  · exact case_68
  · exact case_69
  · exact case_70
  · exact case_71
  · exact case_72
  · exact case_73
  · exact case_74
  · exact case_75
  · exact case_76
  · exact case_77
  · exact case_78
  · exact case_79
  · exact case_80

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma signedImpossible (S : Finset ℕ) (sw : (S : Set ℕ) ⊆ WZ 0) (hl : Live Z0 (mz 0) (tz 0) 15 1 S) : False := by
  refine rejectMinimum (Q := rootGAct) (L := 16) (by decide +kernel) (by decide) (by decide) ?_ sw hl baseFloor firstCases casesCover ?_
  · intro e he
    exact rootGActok e he
  · intro e he
    have hc := allFirst e he
    simpa only [rootCheck, Bool.not_eq_true'] using hc

end PEqualNP.Outside.L_meta_60029

open PEqualNP.Outside.L_meta_60029 in
theorem PEqualNP.Outside.L_meta_60029 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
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
