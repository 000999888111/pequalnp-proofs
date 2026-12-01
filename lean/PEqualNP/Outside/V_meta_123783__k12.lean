import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123783__k12_aux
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
def AA : Nat := 0x1ffefff7ffbffdffefff7ffbffdffefff7ffbffdffefffbffefffbffefffbffefffbffefffbffefffbffe
def HX : Nat := 0x1000400100040010004001000400100040010004000
def HY : Nat := 0x2001000800400200100080040020010008004002000000000000000000000000000000000000000000000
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
def segsX : List (ℕ × ℕ) := [(0, 14), (14, 28), (28, 42), (42, 56), (56, 70), (70, 84), (84, 98), (98, 112), (112, 126), (126, 140), (140, 154), (154, 168)]
def segsY : List (ℕ × ℕ) := [(168, 181), (181, 194), (194, 207), (207, 220), (220, 233), (233, 246), (246, 259), (259, 272), (272, 285), (285, 298), (298, 311), (311, 324), (324, 337)]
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
  have : Std.Symm (fun a c : V_meta_123783__k12_aux.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
    {go : (V_meta_123783__k12_aux.X → V_meta_123783__k12_aux.X → Bool) → List V_meta_123783__k12_aux.X → Bool}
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
    {go : (V_meta_123783__k12_aux.X → V_meta_123783__k12_aux.X → Bool) → List V_meta_123783__k12_aux.X → Bool}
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
        have : a.s = c.s := congrArg V_meta_123783__k12_aux.X.s e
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
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (V_meta_123783__k12_aux.X → V_meta_123783__k12_aux.X → Bool) → List V_meta_123783__k12_aux.X → Bool,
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
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg V_meta_123783__k12_aux.X.s e))
end sound
def rawP : List ℕ := [0x1ffefff7ff800e003800e003800e003800e003800e003800e0038006003001800c006003001800c006003001800c00600000000000000000000000000000000000fffbffe, 0x7ffbffc000000000003000c003000c003000c003000c003000c003000c003801c00e007003801c00e007003801c00e00700380000000000000000000000003ffefffbffe0000000, 0x3ffdffefff000000000000000001c007001c007001c007001c007001c007001c007000c006003001800c006003001800c006003001800c0000000000000000003ffefff800000000000000000, 0xfff7ff8000000000000000000000000006001800600180060018006001800600180060018007003801c00e007003801c00e007003801c00e007000000000fffbffefff8000000000000000000000000, 0x7ffbffdffe000000000000000000000000000000003800e003800e003800e003800e003800e003800e001800c006003001800c006003001800c006003001800fffbffe00000000000000000000000000000000000, 0x1ffe000000000000000000000000000007ff88022008802200880220088022008802200880220081480a405202901480a405202901480a4052029014800000000000000fff8000fff80000003ffe0000000, 0x3ffc0000000000000000fff0000000000000000104041010404101040410104041010404101040410021210908484242121090848424212109084842421200000000003ffe00000000000000fff80000003ffe, 0x7ff8001ffe000000000000000000002800a002800a002800a002800a002800a002800a008244122091048824412209104882441220910488240003ffe000000000000000003ffe0000000fff8000, 0x3ffc000fff0000014005001400500140050014005001400500140051480a405202901480a405202901480a405202901480fff8000fff80000003ffe000000000000000000000, 0x7ff8000000fff0003ffc0000007ff8001ffe000000252894a252894a252894a252894a252894a252894a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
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
    have : Std.Symm (fun a b : V_meta_123783__k12_aux.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg V_meta_123783__k12_aux.X.s e)) hpb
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

def inputs : List ℕ := rawP.map (· &&& mz 0)
def question (i : Fin 5) (j : Fin 5) : List Bool := PEqualNP.Represents.oneEach i j
def answer (i : Fin 5) (j : Fin 5) : Bool := (12952806 : ℕ).testBit (5 * i.val + j.val)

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
  startv (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (pL (Q.map fun e => 16 + (K - e.2)))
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

def q_551 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_551 : Imp [] 551 4 :=
  imp_okE (e := (551,4)) (E := []) (Q := q_551) (Or.inl rfl) (by decide +kernel) (by simp [q_551])
def q_583 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_583 : Imp [] 583 4 :=
  imp_okE (e := (583,4)) (E := []) (Q := q_583) (Or.inl rfl) (by decide +kernel) (by simp [q_583])
def q_587 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_587 : Imp [] 587 4 :=
  imp_okE (e := (587,4)) (E := []) (Q := q_587) (Or.inl rfl) (by decide +kernel) (by simp [q_587])
def q_557 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_557 : Imp [] 557 4 :=
  imp_okE (e := (557,4)) (E := []) (Q := q_557) (Or.inl rfl) (by decide +kernel) (by simp [q_557])
def q_565 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_565 : Imp [] 565 4 :=
  imp_okE (e := (565,4)) (E := []) (Q := q_565) (Or.inl rfl) (by decide +kernel) (by simp [q_565])
def q_569 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_569 : Imp [] 569 4 :=
  imp_okE (e := (569,4)) (E := []) (Q := q_569) (Or.inl rfl) (by decide +kernel) (by simp [q_569])
def q_597 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_597 : Imp [] 597 4 :=
  imp_okE (e := (597,4)) (E := []) (Q := q_597) (Or.inl rfl) (by decide +kernel) (by simp [q_597])
def q_653 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_653 : Imp [] 653 4 :=
  imp_okE (e := (653,4)) (E := []) (Q := q_653) (Or.inl rfl) (by decide +kernel) (by simp [q_653])
def q_665 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_665 : Imp [] 665 4 :=
  imp_okE (e := (665,4)) (E := []) (Q := q_665) (Or.inl rfl) (by decide +kernel) (by simp [q_665])
def q_677 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_677 : Imp [] 677 4 :=
  imp_okE (e := (677,4)) (E := []) (Q := q_677) (Or.inl rfl) (by decide +kernel) (by simp [q_677])
def q_775 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_775 : Imp [] 775 4 :=
  imp_okE (e := (775,4)) (E := []) (Q := q_775) (Or.inl rfl) (by decide +kernel) (by simp [q_775])
def q_805 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_805 : Imp [] 805 4 :=
  imp_okE (e := (805,4)) (E := []) (Q := q_805) (Or.inl rfl) (by decide +kernel) (by simp [q_805])
def q_835 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_835 : Imp [] 835 4 :=
  imp_okE (e := (835,4)) (E := []) (Q := q_835) (Or.inl rfl) (by decide +kernel) (by simp [q_835])
def q_558 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_558 : Imp [] 558 4 :=
  imp_okE (e := (558,4)) (E := []) (Q := q_558) (Or.inl rfl) (by decide +kernel) (by simp [q_558])
def q_566 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_566 : Imp [] 566 4 :=
  imp_okE (e := (566,4)) (E := []) (Q := q_566) (Or.inl rfl) (by decide +kernel) (by simp [q_566])
def q_666 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_666 : Imp [] 666 4 :=
  imp_okE (e := (666,4)) (E := []) (Q := q_666) (Or.inl rfl) (by decide +kernel) (by simp [q_666])
def q_678 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_678 : Imp [] 678 4 :=
  imp_okE (e := (678,4)) (E := []) (Q := q_678) (Or.inl rfl) (by decide +kernel) (by simp [q_678])
def q_682 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_682 : Imp [] 682 4 :=
  imp_okE (e := (682,4)) (E := []) (Q := q_682) (Or.inl rfl) (by decide +kernel) (by simp [q_682])
def q_589 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_589 : Imp [] 589 4 :=
  imp_okE (e := (589,4)) (E := []) (Q := q_589) (Or.inl rfl) (by decide +kernel) (by simp [q_589])
def q_790 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_790 : Imp [] 790 4 :=
  imp_okE (e := (790,4)) (E := []) (Q := q_790) (Or.inl rfl) (by decide +kernel) (by simp [q_790])
def q_794 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_794 : Imp [] 794 4 :=
  imp_okE (e := (794,4)) (E := []) (Q := q_794) (Or.inl rfl) (by decide +kernel) (by simp [q_794])
def q_841 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_841 : Imp [] 841 4 :=
  imp_okE (e := (841,4)) (E := []) (Q := q_841) (Or.inl rfl) (by decide +kernel) (by simp [q_841])
def q_842 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_842 : Imp [] 842 4 :=
  imp_okE (e := (842,4)) (E := []) (Q := q_842) (Or.inl rfl) (by decide +kernel) (by simp [q_842])
def q_689 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_689 : Imp [] 689 4 :=
  imp_okE (e := (689,4)) (E := []) (Q := q_689) (Or.inl rfl) (by decide +kernel) (by simp [q_689])
def q_850 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_850 : Imp [] 850 4 :=
  imp_okE (e := (850,4)) (E := []) (Q := q_850) (Or.inl rfl) (by decide +kernel) (by simp [q_850])
def q_617 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_617 : Imp [] 617 4 :=
  imp_okE (e := (617,4)) (E := []) (Q := q_617) (Or.inl rfl) (by decide +kernel) (by simp [q_617])
def q_681 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_681 : Imp [] 681 4 :=
  imp_okE (e := (681,4)) (E := []) (Q := q_681) (Or.inl rfl) (by decide +kernel) (by simp [q_681])
def q_625 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_625 : Imp [] 625 4 :=
  imp_okE (e := (625,4)) (E := []) (Q := q_625) (Or.inl rfl) (by decide +kernel) (by simp [q_625])
def q_598 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_598 : Imp [] 598 4 :=
  imp_okE (e := (598,4)) (E := []) (Q := q_598) (Or.inl rfl) (by decide +kernel) (by simp [q_598])
def q_614 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_614 : Imp [] 614 4 :=
  imp_okE (e := (614,4)) (E := []) (Q := q_614) (Or.inl rfl) (by decide +kernel) (by simp [q_614])
def q_806 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_806 : Imp [] 806 4 :=
  imp_okE (e := (806,4)) (E := []) (Q := q_806) (Or.inl rfl) (by decide +kernel) (by simp [q_806])
def q_628 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_628 : Imp [] 628 4 :=
  imp_okE (e := (628,4)) (E := []) (Q := q_628) (Or.inl rfl) (by decide +kernel) (by simp [q_628])
def q_570 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_570 : Imp [] 570 4 :=
  imp_okE (e := (570,4)) (E := []) (Q := q_570) (Or.inl rfl) (by decide +kernel) (by simp [q_570])
def q_626 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_626 : Imp [] 626 4 :=
  imp_okE (e := (626,4)) (E := []) (Q := q_626) (Or.inl rfl) (by decide +kernel) (by simp [q_626])
def q_601 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_601 : Imp [] 601 4 :=
  imp_okE (e := (601,4)) (E := []) (Q := q_601) (Or.inl rfl) (by decide +kernel) (by simp [q_601])
def q_602 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_602 : Imp [] 602 4 :=
  imp_okE (e := (602,4)) (E := []) (Q := q_602) (Or.inl rfl) (by decide +kernel) (by simp [q_602])
def q_632 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_632 : Imp [] 632 4 :=
  imp_okE (e := (632,4)) (E := []) (Q := q_632) (Or.inl rfl) (by decide +kernel) (by simp [q_632])
def q_696 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_696 : Imp [] 696 4 :=
  imp_okE (e := (696,4)) (E := []) (Q := q_696) (Or.inl rfl) (by decide +kernel) (by simp [q_696])
def q_618 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_618 : Imp [] 618 4 :=
  imp_okE (e := (618,4)) (E := []) (Q := q_618) (Or.inl rfl) (by decide +kernel) (by simp [q_618])
def q_771 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_771 : Imp [] 771 6 :=
  imp_okE (e := (771,6)) (E := []) (Q := q_771) (Or.inl rfl) (by decide +kernel) (by simp [q_771])
def q_519 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_519 : Imp [] 519 5 :=
  imp_okE (e := (519,5)) (E := []) (Q := q_519) (Or.inl rfl) (by decide +kernel) (by simp [q_519])
def q_579 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_579 : Imp [] 579 5 :=
  imp_okE (e := (579,5)) (E := []) (Q := q_579) (Or.inl rfl) (by decide +kernel) (by simp [q_579])
def q_553 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_553 : Imp [] 553 6 :=
  imp_okE (e := (553,6)) (E := []) (Q := q_553) (Or.inl rfl) (by decide +kernel) (by simp [q_553])
def q_585 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_585 : Imp [] 585 6 :=
  imp_okE (e := (585,6)) (E := []) (Q := q_585) (Or.inl rfl) (by decide +kernel) (by simp [q_585])
def q_649 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_649 : Imp [] 649 6 :=
  imp_okE (e := (649,6)) (E := []) (Q := q_649) (Or.inl rfl) (by decide +kernel) (by simp [q_649])
def q_525 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_525 : Imp [] 525 5 :=
  imp_okE (e := (525,5)) (E := []) (Q := q_525) (Or.inl rfl) (by decide +kernel) (by simp [q_525])
def q_537 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_537 : Imp [] 537 5 :=
  imp_okE (e := (537,5)) (E := []) (Q := q_537) (Or.inl rfl) (by decide +kernel) (by simp [q_537])
def q_561 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_561 : Imp [] 561 6 :=
  imp_okE (e := (561,6)) (E := []) (Q := q_561) (Or.inl rfl) (by decide +kernel) (by simp [q_561])
def q_593 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_593 : Imp [] 593 5 :=
  imp_okE (e := (593,5)) (E := []) (Q := q_593) (Or.inl rfl) (by decide +kernel) (by simp [q_593])
def q_549 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_549 : Imp [] 549 6 :=
  imp_okE (e := (549,6)) (E := []) (Q := q_549) (Or.inl rfl) (by decide +kernel) (by simp [q_549])
def q_609 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_609 : Imp [] 609 5 :=
  imp_okE (e := (609,5)) (E := []) (Q := q_609) (Or.inl rfl) (by decide +kernel) (by simp [q_609])
def q_673 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_673 : Imp [] 673 5 :=
  imp_okE (e := (673,5)) (E := []) (Q := q_673) (Or.inl rfl) (by decide +kernel) (by simp [q_673])
def q_645 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_645 : Imp [] 645 5 :=
  imp_okE (e := (645,5)) (E := []) (Q := q_645) (Or.inl rfl) (by decide +kernel) (by simp [q_645])
def q_773 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_773 : Imp [] 773 5 :=
  imp_okE (e := (773,5)) (E := []) (Q := q_773) (Or.inl rfl) (by decide +kernel) (by simp [q_773])
def q_833 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_833 : Imp [] 833 5 :=
  imp_okE (e := (833,5)) (E := []) (Q := q_833) (Or.inl rfl) (by decide +kernel) (by simp [q_833])
def q_581 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_581 : Imp [] 581 6 :=
  imp_okE (e := (581,6)) (E := []) (Q := q_581) (Or.inl rfl) (by decide +kernel) (by simp [q_581])
def q_554 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_554 : Imp [] 554 6 :=
  imp_okE (e := (554,6)) (E := []) (Q := q_554) (Or.inl rfl) (by decide +kernel) (by simp [q_554])
def q_586 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_586 : Imp [] 586 6 :=
  imp_okE (e := (586,6)) (E := []) (Q := q_586) (Or.inl rfl) (by decide +kernel) (by simp [q_586])
def q_650 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_650 : Imp [] 650 6 :=
  imp_okE (e := (650,6)) (E := []) (Q := q_650) (Or.inl rfl) (by decide +kernel) (by simp [q_650])
def q_778 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_778 : Imp [] 778 6 :=
  imp_okE (e := (778,6)) (E := []) (Q := q_778) (Or.inl rfl) (by decide +kernel) (by simp [q_778])
def q_538 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_538 : Imp [] 538 5 :=
  imp_okE (e := (538,5)) (E := []) (Q := q_538) (Or.inl rfl) (by decide +kernel) (by simp [q_538])
def q_774 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_774 : Imp [] 774 6 :=
  imp_okE (e := (774,6)) (E := []) (Q := q_774) (Or.inl rfl) (by decide +kernel) (by simp [q_774])
def q_786 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_786 : Imp [] 786 6 :=
  imp_okE (e := (786,6)) (E := []) (Q := q_786) (Or.inl rfl) (by decide +kernel) (by simp [q_786])
def q_834 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_834 : Imp [] 834 5 :=
  imp_okE (e := (834,5)) (E := []) (Q := q_834) (Or.inl rfl) (by decide +kernel) (by simp [q_834])
def q_550 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_550 : Imp [] 550 6 :=
  imp_okE (e := (550,6)) (E := []) (Q := q_550) (Or.inl rfl) (by decide +kernel) (by simp [q_550])
def q_582 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_582 : Imp [] 582 6 :=
  imp_okE (e := (582,6)) (E := []) (Q := q_582) (Or.inl rfl) (by decide +kernel) (by simp [q_582])
def q_534 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_534 : Imp [] 534 5 :=
  imp_okE (e := (534,5)) (E := []) (Q := q_534) (Or.inl rfl) (by decide +kernel) (by simp [q_534])
def q_562 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_562 : Imp [] 562 6 :=
  imp_okE (e := (562,6)) (E := []) (Q := q_562) (Or.inl rfl) (by decide +kernel) (by simp [q_562])
def q_658 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_658 : Imp [] 658 5 :=
  imp_okE (e := (658,5)) (E := []) (Q := q_658) (Or.inl rfl) (by decide +kernel) (by simp [q_658])
def q_610 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_610 : Imp [] 610 5 :=
  imp_okE (e := (610,5)) (E := []) (Q := q_610) (Or.inl rfl) (by decide +kernel) (by simp [q_610])
def q_674 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_674 : Imp [] 674 5 :=
  imp_okE (e := (674,5)) (E := []) (Q := q_674) (Or.inl rfl) (by decide +kernel) (by simp [q_674])
def q_652 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_652 : Imp [] 652 6 :=
  imp_okE (e := (652,6)) (E := []) (Q := q_652) (Or.inl rfl) (by decide +kernel) (by simp [q_652])
def q_556 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_556 : Imp [] 556 5 :=
  imp_okE (e := (556,5)) (E := []) (Q := q_556) (Or.inl rfl) (by decide +kernel) (by simp [q_556])
def q_596 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_596 : Imp [] 596 6 :=
  imp_okE (e := (596,6)) (E := []) (Q := q_596) (Or.inl rfl) (by decide +kernel) (by simp [q_596])
def q_564 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_564 : Imp [] 564 5 :=
  imp_okE (e := (564,5)) (E := []) (Q := q_564) (Or.inl rfl) (by decide +kernel) (by simp [q_564])
def q_612 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_612 : Imp [] 612 5 :=
  imp_okE (e := (612,5)) (E := []) (Q := q_612) (Or.inl rfl) (by decide +kernel) (by simp [q_612])
def q_836 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_836 : Imp [] 836 5 :=
  imp_okE (e := (836,5)) (E := []) (Q := q_836) (Or.inl rfl) (by decide +kernel) (by simp [q_836])
def q_676 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_676 : Imp [] 676 5 :=
  imp_okE (e := (676,5)) (E := []) (Q := q_676) (Or.inl rfl) (by decide +kernel) (by simp [q_676])
def q_664 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_664 : Imp [] 664 6 :=
  imp_okE (e := (664,6)) (E := []) (Q := q_664) (Or.inl rfl) (by decide +kernel) (by simp [q_664])
def q_680 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_680 : Imp [] 680 5 :=
  imp_okE (e := (680,5)) (E := []) (Q := q_680) (Or.inl rfl) (by decide +kernel) (by simp [q_680])
def q_600 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_600 : Imp [] 600 6 :=
  imp_okE (e := (600,6)) (E := []) (Q := q_600) (Or.inl rfl) (by decide +kernel) (by simp [q_600])
def q_792 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_792 : Imp [] 792 5 :=
  imp_okE (e := (792,5)) (E := []) (Q := q_792) (Or.inl rfl) (by decide +kernel) (by simp [q_792])
def q_616 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_616 : Imp [] 616 5 :=
  imp_okE (e := (616,5)) (E := []) (Q := q_616) (Or.inl rfl) (by decide +kernel) (by simp [q_616])
def q_840 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_840 : Imp [] 840 5 :=
  imp_okE (e := (840,5)) (E := []) (Q := q_840) (Or.inl rfl) (by decide +kernel) (by simp [q_840])
def q_624 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_624 : Imp [] 624 5 :=
  imp_okE (e := (624,5)) (E := []) (Q := q_624) (Or.inl rfl) (by decide +kernel) (by simp [q_624])
def q_688 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_688 : Imp [] 688 5 :=
  imp_okE (e := (688,5)) (E := []) (Q := q_688) (Or.inl rfl) (by decide +kernel) (by simp [q_688])
def q_848 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_848 : Imp [] 848 5 :=
  imp_okE (e := (848,5)) (E := []) (Q := q_848) (Or.inl rfl) (by decide +kernel) (by simp [q_848])
def q_105 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_105 : Imp [] 105 5 :=
  imp_okE (e := (105,5)) (E := []) (Q := q_105) (Or.inl rfl) (by decide +kernel) (by simp [q_105])
def q_297 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_297 : Imp [] 297 4 :=
  imp_okE (e := (297,4)) (E := []) (Q := q_297) (Or.inl rfl) (by decide +kernel) (by simp [q_297])
def q_201 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_201 : Imp [] 201 5 :=
  imp_okE (e := (201,5)) (E := []) (Q := q_201) (Or.inl rfl) (by decide +kernel) (by simp [q_201])
def q_329 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_329 : Imp [] 329 5 :=
  imp_okE (e := (329,5)) (E := []) (Q := q_329) (Or.inl rfl) (by decide +kernel) (by simp [q_329])
def q_393 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_393 : Imp [] 393 4 :=
  imp_okE (e := (393,4)) (E := []) (Q := q_393) (Or.inl rfl) (by decide +kernel) (by simp [q_393])
def q_177 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_177 : Imp [] 177 5 :=
  imp_okE (e := (177,5)) (E := []) (Q := q_177) (Or.inl rfl) (by decide +kernel) (by simp [q_177])
def q_305 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_305 : Imp [] 305 4 :=
  imp_okE (e := (305,4)) (E := []) (Q := q_305) (Or.inl rfl) (by decide +kernel) (by simp [q_305])
def q_101 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_101 : Imp [] 101 5 :=
  imp_okE (e := (101,5)) (E := []) (Q := q_101) (Or.inl rfl) (by decide +kernel) (by simp [q_101])
def q_165 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_165 : Imp [] 165 5 :=
  imp_okE (e := (165,5)) (E := []) (Q := q_165) (Or.inl rfl) (by decide +kernel) (by simp [q_165])
def q_293 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_293 : Imp [] 293 5 :=
  imp_okE (e := (293,5)) (E := []) (Q := q_293) (Or.inl rfl) (by decide +kernel) (by simp [q_293])
def q_197 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_197 : Imp [] 197 5 :=
  imp_okE (e := (197,5)) (E := []) (Q := q_197) (Or.inl rfl) (by decide +kernel) (by simp [q_197])
def q_325 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_325 : Imp [] 325 5 :=
  imp_okE (e := (325,5)) (E := []) (Q := q_325) (Or.inl rfl) (by decide +kernel) (by simp [q_325])
def q_102 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_102 : Imp [] 102 5 :=
  imp_okE (e := (102,5)) (E := []) (Q := q_102) (Or.inl rfl) (by decide +kernel) (by simp [q_102])
def q_166 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_166 : Imp [] 166 5 :=
  imp_okE (e := (166,5)) (E := []) (Q := q_166) (Or.inl rfl) (by decide +kernel) (by simp [q_166])
def q_294 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_294 : Imp [] 294 5 :=
  imp_okE (e := (294,5)) (E := []) (Q := q_294) (Or.inl rfl) (by decide +kernel) (by simp [q_294])
def q_198 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_198 : Imp [] 198 4 :=
  imp_okE (e := (198,4)) (E := []) (Q := q_198) (Or.inl rfl) (by decide +kernel) (by simp [q_198])
def q_390 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_390 : Imp [] 390 4 :=
  imp_okE (e := (390,4)) (E := []) (Q := q_390) (Or.inl rfl) (by decide +kernel) (by simp [q_390])
def q_340 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_340 : Imp [] 340 5 :=
  imp_okE (e := (340,5)) (E := []) (Q := q_340) (Or.inl rfl) (by decide +kernel) (by simp [q_340])
def q_212 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_212 : Imp [] 212 4 :=
  imp_okE (e := (212,4)) (E := []) (Q := q_212) (Or.inl rfl) (by decide +kernel) (by simp [q_212])
def q_178 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_178 : Imp [] 178 5 :=
  imp_okE (e := (178,5)) (E := []) (Q := q_178) (Or.inl rfl) (by decide +kernel) (by simp [q_178])
def q_306 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_306 : Imp [] 306 4 :=
  imp_okE (e := (306,4)) (E := []) (Q := q_306) (Or.inl rfl) (by decide +kernel) (by simp [q_306])
def q_402 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_402 : Imp [] 402 5 :=
  imp_okE (e := (402,5)) (E := []) (Q := q_402) (Or.inl rfl) (by decide +kernel) (by simp [q_402])
def q_344 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_344 : Imp [] 344 5 :=
  imp_okE (e := (344,5)) (E := []) (Q := q_344) (Or.inl rfl) (by decide +kernel) (by simp [q_344])
def q_216 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_216 : Imp [] 216 4 :=
  imp_okE (e := (216,4)) (E := []) (Q := q_216) (Or.inl rfl) (by decide +kernel) (by simp [q_216])
def q_408 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_408 : Imp [] 408 5 :=
  imp_okE (e := (408,5)) (E := []) (Q := q_408) (Or.inl rfl) (by decide +kernel) (by simp [q_408])
def q_106 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_106 : Imp [] 106 5 :=
  imp_okE (e := (106,5)) (E := []) (Q := q_106) (Or.inl rfl) (by decide +kernel) (by simp [q_106])
def q_298 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_298 : Imp [] 298 4 :=
  imp_okE (e := (298,4)) (E := []) (Q := q_298) (Or.inl rfl) (by decide +kernel) (by simp [q_298])
def q_202 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_202 : Imp [] 202 4 :=
  imp_okE (e := (202,4)) (E := []) (Q := q_202) (Or.inl rfl) (by decide +kernel) (by simp [q_202])
def q_515 : List (ℕ × ℕ) := [(771, 6), (519, 5), (579, 5), (551, 4), (583, 4), (587, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_515 : Imp [] 515 7 :=
  imp_okE (e := (515,7)) (E := []) (Q := q_515) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_515, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_771
    · exact rect_519
    · exact rect_579
    · exact rect_551
    · exact rect_583
    · exact rect_587)
def q_521 : List (ℕ × ℕ) := [(553, 6), (585, 6), (649, 6), (525, 5), (537, 5), (557, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_521 : Imp [] 521 7 :=
  imp_okE (e := (521,7)) (E := []) (Q := q_521) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_521, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_553
    · exact rect_585
    · exact rect_649
    · exact rect_525
    · exact rect_537
    · exact rect_557)
def q_529 : List (ℕ × ℕ) := [(561, 6), (537, 5), (593, 5), (565, 4), (569, 4), (597, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_529 : Imp [] 529 7 :=
  imp_okE (e := (529,7)) (E := []) (Q := q_529) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_529, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_561
    · exact rect_537
    · exact rect_593
    · exact rect_565
    · exact rect_569
    · exact rect_597)
def q_545 : List (ℕ × ℕ) := [(549, 6), (553, 6), (561, 6), (609, 5), (673, 5), (551, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_545 : Imp [] 545 7 :=
  imp_okE (e := (545,7)) (E := []) (Q := q_545) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_545, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_549
    · exact rect_553
    · exact rect_561
    · exact rect_609
    · exact rect_673
    · exact rect_551)
def q_641 : List (ℕ × ℕ) := [(649, 6), (645, 5), (673, 5), (653, 4), (665, 4), (677, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_641 : Imp [] 641 7 :=
  imp_okE (e := (641,7)) (E := []) (Q := q_641) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_641, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_649
    · exact rect_645
    · exact rect_673
    · exact rect_653
    · exact rect_665
    · exact rect_677)
def q_769 : List (ℕ × ℕ) := [(771, 6), (773, 5), (833, 5), (775, 4), (805, 4), (835, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_769 : Imp [] 769 7 :=
  imp_okE (e := (769,7)) (E := []) (Q := q_769) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_769, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_771
    · exact rect_773
    · exact rect_833
    · exact rect_775
    · exact rect_805
    · exact rect_835)
def q_522 : List (ℕ × ℕ) := [(554, 6), (586, 6), (650, 6), (778, 6), (538, 5), (558, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_522_0_0 : chk [] q_522 522 7 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_522_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_522_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_522 522 7 0 p.1 p.2 = false := by
  refine ⟨m_522_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_522_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_522_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_522_1_0 : chk [] q_522 522 7 1 24966884300385210971437533886328546806494691907120805972291457442 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_522_1_1 : chk [] q_522 522 7 1 1361188616754085703041973034589061273229081943016471841286286941 1 = false := by decide +kernel
def m_522_1 : List (ℕ × ℕ) := [(24966884300385210971437533886328546806494691907120805972291457442, 0), (1361188616754085703041973034589061273229081943016471841286286941, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_522_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_522 522 7 1 p.1 p.2 = false := by
  refine ⟨m_522_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_522_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_522_1_0
  · exact chk_522_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_522_2_0 : chk [] q_522 522 7 2 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_522_2 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_522_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_522 522 7 2 p.1 p.2 = false := by
  refine ⟨m_522_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_522_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_522_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_522_3_0 : chk [] q_522 522 7 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_522_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_522_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_522 522 7 3 p.1 p.2 = false := by
  refine ⟨m_522_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_522_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_522_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_522_4_0 : chk [] q_522 522 7 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_522_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_522_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_522 522 7 4 p.1 p.2 = false := by
  refine ⟨m_522_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_522_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_522_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_522_5_0 : chk [] q_522 522 7 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_522_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_522_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_522 522 7 5 p.1 p.2 = false := by
  refine ⟨m_522_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_522_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_522_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_522_6_0 : chk [] q_522 522 7 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_522_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_522_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_522 522 7 6 p.1 p.2 = false := by
  refine ⟨m_522_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_522_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_522_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_522_7_0 : chk [] q_522 522 7 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_522_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_522_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_522 522 7 7 p.1 p.2 = false := by
  refine ⟨m_522_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_522_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_522_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_522 : Imp [] 522 8 := by
  apply imp_of (Q := q_522) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_522, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_554
    · exact rect_586
    · exact rect_650
    · exact rect_778
    · exact rect_538
    · exact rect_558)
  right
  intro t ht
  interval_cases t
  · exact grade_522_0
  · exact grade_522_1
  · exact grade_522_2
  · exact grade_522_3
  · exact grade_522_4
  · exact grade_522_5
  · exact grade_522_6
  · exact grade_522_7
def q_770 : List (ℕ × ℕ) := [(771, 6), (774, 6), (778, 6), (786, 6), (834, 5), (775, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_770_0_0 : chk [] q_770 770 7 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_770_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_770_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_770 770 7 0 p.1 p.2 = false := by
  refine ⟨m_770_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_770_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_770_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_770_1_0 : chk [] q_770 770 7 1 5534050796789025704012253995813535083779022063423479744254046895 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_770_1_1 : chk [] q_770 770 7 1 20794022120350270970467252925104072995944751786713798069323697488 1 = false := by decide +kernel
def m_770_1 : List (ℕ × ℕ) := [(5534050796789025704012253995813535083779022063423479744254046895, 0), (20794022120350270970467252925104072995944751786713798069323697488, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_770_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_770 770 7 1 p.1 p.2 = false := by
  refine ⟨m_770_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_770_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_770_1_0
  · exact chk_770_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_770_2_0 : chk [] q_770 770 7 2 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_770_2 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_770_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_770 770 7 2 p.1 p.2 = false := by
  refine ⟨m_770_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_770_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_770_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_770_3_0 : chk [] q_770 770 7 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_770_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_770_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_770 770 7 3 p.1 p.2 = false := by
  refine ⟨m_770_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_770_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_770_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_770_4_0 : chk [] q_770 770 7 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_770_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_770_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_770 770 7 4 p.1 p.2 = false := by
  refine ⟨m_770_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_770_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_770_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_770_5_0 : chk [] q_770 770 7 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_770_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_770_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_770 770 7 5 p.1 p.2 = false := by
  refine ⟨m_770_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_770_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_770_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_770_6_0 : chk [] q_770 770 7 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_770_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_770_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_770 770 7 6 p.1 p.2 = false := by
  refine ⟨m_770_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_770_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_770_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_770_7_0 : chk [] q_770 770 7 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_770_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_770_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_770 770 7 7 p.1 p.2 = false := by
  refine ⟨m_770_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_770_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_770_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_770 : Imp [] 770 8 := by
  apply imp_of (Q := q_770) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_770, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_771
    · exact rect_774
    · exact rect_778
    · exact rect_786
    · exact rect_834
    · exact rect_775)
  right
  intro t ht
  interval_cases t
  · exact grade_770_0
  · exact grade_770_1
  · exact grade_770_2
  · exact grade_770_3
  · exact grade_770_4
  · exact grade_770_5
  · exact grade_770_6
  · exact grade_770_7
def q_518 : List (ℕ × ℕ) := [(550, 6), (582, 6), (774, 6), (519, 5), (534, 5), (551, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_518 : Imp [] 518 7 :=
  imp_okE (e := (518,7)) (E := []) (Q := q_518) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_518, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_550
    · exact rect_582
    · exact rect_774
    · exact rect_519
    · exact rect_534
    · exact rect_551)
def q_530 : List (ℕ × ℕ) := [(562, 6), (786, 6), (534, 5), (538, 5), (658, 5), (566, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_530 : Imp [] 530 7 :=
  imp_okE (e := (530,7)) (E := []) (Q := q_530) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_530, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_562
    · exact rect_786
    · exact rect_534
    · exact rect_538
    · exact rect_658
    · exact rect_566)
def q_546 : List (ℕ × ℕ) := [(550, 6), (554, 6), (562, 6), (610, 5), (674, 5), (551, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_546 : Imp [] 546 7 :=
  imp_okE (e := (546,7)) (E := []) (Q := q_546) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_546, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_550
    · exact rect_554
    · exact rect_562
    · exact rect_610
    · exact rect_674
    · exact rect_551)
def q_578 : List (ℕ × ℕ) := [(582, 6), (586, 6), (579, 5), (610, 5), (834, 5), (583, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_578 : Imp [] 578 7 :=
  imp_okE (e := (578,7)) (E := []) (Q := q_578) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_578, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_582
    · exact rect_586
    · exact rect_579
    · exact rect_610
    · exact rect_834
    · exact rect_583)
def q_642 : List (ℕ × ℕ) := [(650, 6), (658, 5), (674, 5), (666, 4), (678, 4), (682, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_642 : Imp [] 642 7 :=
  imp_okE (e := (642,7)) (E := []) (Q := q_642) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_642, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_650
    · exact rect_658
    · exact rect_674
    · exact rect_666
    · exact rect_678
    · exact rect_682)
def q_524 : List (ℕ × ℕ) := [(652, 6), (525, 5), (556, 5), (557, 4), (558, 4), (589, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_524 : Imp [] 524 7 :=
  imp_okE (e := (524,7)) (E := []) (Q := q_524) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_524, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_652
    · exact rect_525
    · exact rect_556
    · exact rect_557
    · exact rect_558
    · exact rect_589)
def q_532 : List (ℕ × ℕ) := [(596, 6), (534, 5), (564, 5), (565, 4), (566, 4), (597, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_532 : Imp [] 532 7 :=
  imp_okE (e := (532,7)) (E := []) (Q := q_532) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_532, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_596
    · exact rect_534
    · exact rect_564
    · exact rect_565
    · exact rect_566
    · exact rect_597)
def q_580 : List (ℕ × ℕ) := [(581, 6), (582, 6), (596, 6), (612, 5), (836, 5), (583, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_580 : Imp [] 580 7 :=
  imp_okE (e := (580,7)) (E := []) (Q := q_580) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_580, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_581
    · exact rect_582
    · exact rect_596
    · exact rect_612
    · exact rect_836
    · exact rect_583)
def q_644 : List (ℕ × ℕ) := [(652, 6), (645, 5), (676, 5), (653, 4), (677, 4), (678, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_644 : Imp [] 644 7 :=
  imp_okE (e := (644,7)) (E := []) (Q := q_644) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_644, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_652
    · exact rect_645
    · exact rect_676
    · exact rect_653
    · exact rect_677
    · exact rect_678)
def q_772 : List (ℕ × ℕ) := [(774, 6), (773, 5), (836, 5), (775, 4), (790, 4), (805, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_772 : Imp [] 772 7 :=
  imp_okE (e := (772,7)) (E := []) (Q := q_772) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_772, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_774
    · exact rect_773
    · exact rect_836
    · exact rect_775
    · exact rect_790
    · exact rect_805)
def q_648 : List (ℕ × ℕ) := [(649, 6), (650, 6), (652, 6), (664, 6), (680, 5), (653, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_648_0_0 : chk [] q_648 648 7 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_648_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_648_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_648 648 7 0 p.1 p.2 = false := by
  refine ⟨m_648_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_648_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_648_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_648_1_0 : chk [] q_648 648 7 1 11847912213911315261095690697588259101565897873207418070758513260 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_648_1_1 : chk [] q_648 648 7 1 14480160703227981413383816223329348978157875976929859742819231123 1 = false := by decide +kernel
def m_648_1 : List (ℕ × ℕ) := [(11847912213911315261095690697588259101565897873207418070758513260, 0), (14480160703227981413383816223329348978157875976929859742819231123, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_648_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_648 648 7 1 p.1 p.2 = false := by
  refine ⟨m_648_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_648_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_648_1_0
  · exact chk_648_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_648_2_0 : chk [] q_648 648 7 2 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_648_2 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_648_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_648 648 7 2 p.1 p.2 = false := by
  refine ⟨m_648_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_648_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_648_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_648_3_0 : chk [] q_648 648 7 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_648_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_648_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_648 648 7 3 p.1 p.2 = false := by
  refine ⟨m_648_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_648_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_648_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_648_4_0 : chk [] q_648 648 7 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_648_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_648_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_648 648 7 4 p.1 p.2 = false := by
  refine ⟨m_648_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_648_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_648_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_648_5_0 : chk [] q_648 648 7 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_648_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_648_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_648 648 7 5 p.1 p.2 = false := by
  refine ⟨m_648_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_648_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_648_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_648_6_0 : chk [] q_648 648 7 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_648_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_648_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_648 648 7 6 p.1 p.2 = false := by
  refine ⟨m_648_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_648_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_648_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_648_7_0 : chk [] q_648 648 7 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_648_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_648_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_648 648 7 7 p.1 p.2 = false := by
  refine ⟨m_648_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_648_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_648_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_648 : Imp [] 648 8 := by
  apply imp_of (Q := q_648) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_648, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_649
    · exact rect_650
    · exact rect_652
    · exact rect_664
    · exact rect_680
    · exact rect_653)
  right
  intro t ht
  interval_cases t
  · exact grade_648_0
  · exact grade_648_1
  · exact grade_648_2
  · exact grade_648_3
  · exact grade_648_4
  · exact grade_648_5
  · exact grade_648_6
  · exact grade_648_7
def q_536 : List (ℕ × ℕ) := [(600, 6), (664, 6), (537, 5), (538, 5), (792, 5), (569, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_536 : Imp [] 536 7 :=
  imp_okE (e := (536,7)) (E := []) (Q := q_536) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_536, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_600
    · exact rect_664
    · exact rect_537
    · exact rect_538
    · exact rect_792
    · exact rect_569)
def q_552 : List (ℕ × ℕ) := [(553, 6), (554, 6), (556, 5), (616, 5), (680, 5), (557, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_552 : Imp [] 552 7 :=
  imp_okE (e := (552,7)) (E := []) (Q := q_552) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_552, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_553
    · exact rect_554
    · exact rect_556
    · exact rect_616
    · exact rect_680
    · exact rect_557)
def q_584 : List (ℕ × ℕ) := [(585, 6), (586, 6), (600, 6), (616, 5), (840, 5), (587, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_584 : Imp [] 584 7 :=
  imp_okE (e := (584,7)) (E := []) (Q := q_584) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_584, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_585
    · exact rect_586
    · exact rect_600
    · exact rect_616
    · exact rect_840
    · exact rect_587)
def q_776 : List (ℕ × ℕ) := [(778, 6), (792, 5), (840, 5), (794, 4), (841, 4), (842, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_776 : Imp [] 776 7 :=
  imp_okE (e := (776,7)) (E := []) (Q := q_776) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_776, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_778
    · exact rect_792
    · exact rect_840
    · exact rect_794
    · exact rect_841
    · exact rect_842)
def q_560 : List (ℕ × ℕ) := [(561, 6), (562, 6), (564, 5), (624, 5), (688, 5), (565, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_560 : Imp [] 560 7 :=
  imp_okE (e := (560,7)) (E := []) (Q := q_560) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_560, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_561
    · exact rect_562
    · exact rect_564
    · exact rect_624
    · exact rect_688
    · exact rect_565)
def q_592 : List (ℕ × ℕ) := [(596, 6), (600, 6), (593, 5), (624, 5), (848, 5), (597, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_592 : Imp [] 592 7 :=
  imp_okE (e := (592,7)) (E := []) (Q := q_592) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_592, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_596
    · exact rect_600
    · exact rect_593
    · exact rect_624
    · exact rect_848
    · exact rect_597)
def q_656 : List (ℕ × ℕ) := [(664, 6), (658, 5), (688, 5), (665, 4), (666, 4), (689, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_656 : Imp [] 656 7 :=
  imp_okE (e := (656,7)) (E := []) (Q := q_656) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_656, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_664
    · exact rect_658
    · exact rect_688
    · exact rect_665
    · exact rect_666
    · exact rect_689)
def q_784 : List (ℕ × ℕ) := [(786, 6), (792, 5), (848, 5), (790, 4), (794, 4), (850, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_784 : Imp [] 784 7 :=
  imp_okE (e := (784,7)) (E := []) (Q := q_784) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_784, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_786
    · exact rect_792
    · exact rect_848
    · exact rect_790
    · exact rect_794
    · exact rect_850)
def q_672 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_672 : Imp [] 672 6 :=
  imp_okE (e := (672,6)) (E := []) (Q := q_672) (Or.inl rfl) (by decide +kernel) (by simp [q_672])
def q_704 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_704 : Imp [] 704 5 :=
  imp_okE (e := (704,5)) (E := []) (Q := q_704) (Or.inl rfl) (by decide +kernel) (by simp [q_704])
def q_896 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_896 : Imp [] 896 5 :=
  imp_okE (e := (896,5)) (E := []) (Q := q_896) (Or.inl rfl) (by decide +kernel) (by simp [q_896])
def q_832 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_832 : Imp [] 832 6 :=
  imp_okE (e := (832,6)) (E := []) (Q := q_832) (Or.inl rfl) (by decide +kernel) (by simp [q_832])
def q_800 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_800 : Imp [] 800 5 :=
  imp_okE (e := (800,5)) (E := []) (Q := q_800) (Or.inl rfl) (by decide +kernel) (by simp [q_800])
def q_608 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_608 : Imp [] 608 6 :=
  imp_okE (e := (608,6)) (E := []) (Q := q_608) (Or.inl rfl) (by decide +kernel) (by simp [q_608])
def q_41 : List (ℕ × ℕ) := [(553, 6), (105, 5), (297, 4), (557, 4), (569, 4), (617, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_41 : Imp [] 41 7 :=
  imp_okE (e := (41,7)) (E := []) (Q := q_41) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_41, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_553
    · exact rect_105
    · exact rect_297
    · exact rect_557
    · exact rect_569
    · exact rect_617)
def q_73 : List (ℕ × ℕ) := [(585, 6), (105, 5), (201, 5), (329, 5), (587, 4), (589, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_73 : Imp [] 73 7 :=
  imp_okE (e := (73,7)) (E := []) (Q := q_73) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_73, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_585
    · exact rect_105
    · exact rect_201
    · exact rect_329
    · exact rect_587
    · exact rect_589)
def q_137 : List (ℕ × ℕ) := [(649, 6), (201, 5), (393, 4), (653, 4), (665, 4), (681, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_137 : Imp [] 137 7 :=
  imp_okE (e := (137,7)) (E := []) (Q := q_137) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_137, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_649
    · exact rect_201
    · exact rect_393
    · exact rect_653
    · exact rect_665
    · exact rect_681)
def q_265 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_265 : Imp [] 265 6 :=
  imp_okE (e := (265,6)) (E := []) (Q := q_265) (Or.inl rfl) (by decide +kernel) (by simp [q_265])
def q_49 : List (ℕ × ℕ) := [(561, 6), (177, 5), (305, 4), (565, 4), (569, 4), (625, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_49 : Imp [] 49 7 :=
  imp_okE (e := (49,7)) (E := []) (Q := q_49) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_49, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_561
    · exact rect_177
    · exact rect_305
    · exact rect_565
    · exact rect_569
    · exact rect_625)
def q_21 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_21 : Imp [] 21 5 :=
  imp_okE (e := (21,5)) (E := []) (Q := q_21) (Or.inl rfl) (by decide +kernel) (by simp [q_21])
def q_273 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_273 : Imp [] 273 5 :=
  imp_okE (e := (273,5)) (E := []) (Q := q_273) (Or.inl rfl) (by decide +kernel) (by simp [q_273])
def q_37 : List (ℕ × ℕ) := [(549, 6), (101, 5), (165, 5), (293, 5), (551, 4), (557, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_37 : Imp [] 37 7 :=
  imp_okE (e := (37,7)) (E := []) (Q := q_37) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_37, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_549
    · exact rect_101
    · exact rect_165
    · exact rect_293
    · exact rect_551
    · exact rect_557)
def q_133 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_133 : Imp [] 133 6 :=
  imp_okE (e := (133,6)) (E := []) (Q := q_133) (Or.inl rfl) (by decide +kernel) (by simp [q_133])
def q_131 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_131 : Imp [] 131 5 :=
  imp_okE (e := (131,5)) (E := []) (Q := q_131) (Or.inl rfl) (by decide +kernel) (by simp [q_131])
def q_261 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_261 : Imp [] 261 6 :=
  imp_okE (e := (261,6)) (E := []) (Q := q_261) (Or.inl rfl) (by decide +kernel) (by simp [q_261])
def q_69 : List (ℕ × ℕ) := [(581, 6), (101, 5), (197, 5), (325, 5), (583, 4), (589, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_69 : Imp [] 69 7 :=
  imp_okE (e := (69,7)) (E := []) (Q := q_69) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_69, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_581
    · exact rect_101
    · exact rect_197
    · exact rect_325
    · exact rect_583
    · exact rect_589)
def q_38 : List (ℕ × ℕ) := [(550, 6), (102, 5), (166, 5), (294, 5), (551, 4), (558, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_38 : Imp [] 38 7 :=
  imp_okE (e := (38,7)) (E := []) (Q := q_38) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_38, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_550
    · exact rect_102
    · exact rect_166
    · exact rect_294
    · exact rect_551
    · exact rect_558)
def q_70 : List (ℕ × ℕ) := [(582, 6), (102, 5), (198, 4), (583, 4), (598, 4), (614, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_70 : Imp [] 70 7 :=
  imp_okE (e := (70,7)) (E := []) (Q := q_70) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_70, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_582
    · exact rect_102
    · exact rect_198
    · exact rect_583
    · exact rect_598
    · exact rect_614)
def q_262 : List (ℕ × ℕ) := [(774, 6), (294, 5), (390, 4), (775, 4), (790, 4), (806, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_262 : Imp [] 262 7 :=
  imp_okE (e := (262,7)) (E := []) (Q := q_262) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_262, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_774
    · exact rect_294
    · exact rect_390
    · exact rect_775
    · exact rect_790
    · exact rect_806)
def q_134 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_134 : Imp [] 134 6 :=
  imp_okE (e := (134,6)) (E := []) (Q := q_134) (Or.inl rfl) (by decide +kernel) (by simp [q_134])
def q_84 : List (ℕ × ℕ) := [(596, 6), (340, 5), (212, 4), (597, 4), (598, 4), (628, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_84 : Imp [] 84 7 :=
  imp_okE (e := (84,7)) (E := []) (Q := q_84) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_84, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_596
    · exact rect_340
    · exact rect_212
    · exact rect_597
    · exact rect_598
    · exact rect_628)
def q_148 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_148 : Imp [] 148 5 :=
  imp_okE (e := (148,5)) (E := []) (Q := q_148) (Or.inl rfl) (by decide +kernel) (by simp [q_148])
def q_268 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_268 : Imp [] 268 5 :=
  imp_okE (e := (268,5)) (E := []) (Q := q_268) (Or.inl rfl) (by decide +kernel) (by simp [q_268])
def q_50 : List (ℕ × ℕ) := [(562, 6), (178, 5), (306, 4), (566, 4), (570, 4), (626, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_50 : Imp [] 50 7 :=
  imp_okE (e := (50,7)) (E := []) (Q := q_50) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_50, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_562
    · exact rect_178
    · exact rect_306
    · exact rect_566
    · exact rect_570
    · exact rect_626)
def q_274 : List (ℕ × ℕ) := [(786, 6), (402, 5), (306, 4), (790, 4), (794, 4), (850, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_274 : Imp [] 274 7 :=
  imp_okE (e := (274,7)) (E := []) (Q := q_274) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_274, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_786
    · exact rect_402
    · exact rect_306
    · exact rect_790
    · exact rect_794
    · exact rect_850)
def q_146 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_146 : Imp [] 146 6 :=
  imp_okE (e := (146,6)) (E := []) (Q := q_146) (Or.inl rfl) (by decide +kernel) (by simp [q_146])
def q_88 : List (ℕ × ℕ) := [(600, 6), (344, 5), (216, 4), (601, 4), (602, 4), (632, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_88 : Imp [] 88 7 :=
  imp_okE (e := (88,7)) (E := []) (Q := q_88) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_88, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_600
    · exact rect_344
    · exact rect_216
    · exact rect_601
    · exact rect_602
    · exact rect_632)
def q_152 : List (ℕ × ℕ) := [(664, 6), (408, 5), (216, 4), (665, 4), (666, 4), (696, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_152 : Imp [] 152 7 :=
  imp_okE (e := (152,7)) (E := []) (Q := q_152) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_152, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_664
    · exact rect_408
    · exact rect_216
    · exact rect_665
    · exact rect_666
    · exact rect_696)
def q_280 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_280 : Imp [] 280 6 :=
  imp_okE (e := (280,6)) (E := []) (Q := q_280) (Or.inl rfl) (by decide +kernel) (by simp [q_280])
def q_56 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_56 : Imp [] 56 5 :=
  imp_okE (e := (56,5)) (E := []) (Q := q_56) (Or.inl rfl) (by decide +kernel) (by simp [q_56])
def q_82 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_82 : Imp [] 82 5 :=
  imp_okE (e := (82,5)) (E := []) (Q := q_82) (Or.inl rfl) (by decide +kernel) (by simp [q_82])
def q_42 : List (ℕ × ℕ) := [(554, 6), (106, 5), (298, 4), (558, 4), (570, 4), (618, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_42 : Imp [] 42 7 :=
  imp_okE (e := (42,7)) (E := []) (Q := q_42) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_42, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_554
    · exact rect_106
    · exact rect_298
    · exact rect_558
    · exact rect_570
    · exact rect_618)
def q_74 : List (ℕ × ℕ) := [(586, 6), (106, 5), (202, 4), (587, 4), (602, 4), (618, 4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_74 : Imp [] 74 7 :=
  imp_okE (e := (74,7)) (E := []) (Q := q_74) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_74, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_586
    · exact rect_106
    · exact rect_202
    · exact rect_587
    · exact rect_602
    · exact rect_618)
def q_513 : List (ℕ × ℕ) := [(515, 7), (521, 7), (529, 7), (545, 7), (641, 7), (769, 7), (549, 6), (553, 6), (561, 6), (581, 6), (585, 6), (649, 6), (771, 6), (519, 5), (525, 5), (537, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_513_0_0 : chk [] q_513 513 8 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_513_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_513_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_513 513 8 0 p.1 p.2 = false := by
  refine ⟨m_513_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_513_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_513_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_513_1_0 : chk [] q_513 513 8 1 25634403372145788842309134183669953207849477963960990557423590686 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_513_1_1 : chk [] q_513 513 8 1 693669544993507832170372737247654871874295886176287256154153697 1 = false := by decide +kernel
def m_513_1 : List (ℕ × ℕ) := [(25634403372145788842309134183669953207849477963960990557423590686, 0), (693669544993507832170372737247654871874295886176287256154153697, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_513_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_513 513 8 1 p.1 p.2 = false := by
  refine ⟨m_513_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_513_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_513_1_0
  · exact chk_513_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_513_2_0 : chk [] q_513 513 8 2 3631449693491014834700067322953574600076516671093945491559709118 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_513_2_1 : chk [] q_513 513 8 2 22696623223648281839779439597964033479647257179043332322018035265 0 = false := by decide +kernel
def m_513_2 : List (ℕ × ℕ) := [(3631449693491014834700067322953574600076516671093945491559709118, 1), (22696623223648281839779439597964033479647257179043332322018035265, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_513_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_513 513 8 2 p.1 p.2 = false := by
  refine ⟨m_513_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_513_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_513_2_0
  · exact chk_513_2_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_513_3_0 : chk [] q_513 513 8 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_513_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_513_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_513 513 8 3 p.1 p.2 = false := by
  refine ⟨m_513_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_513_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_513_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_513_4_0 : chk [] q_513 513 8 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_513_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_513_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_513 513 8 4 p.1 p.2 = false := by
  refine ⟨m_513_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_513_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_513_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_513_5_0 : chk [] q_513 513 8 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_513_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_513_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_513 513 8 5 p.1 p.2 = false := by
  refine ⟨m_513_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_513_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_513_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_513_6_0 : chk [] q_513 513 8 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_513_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_513_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_513 513 8 6 p.1 p.2 = false := by
  refine ⟨m_513_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_513_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_513_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_513_7_0 : chk [] q_513 513 8 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_513_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_513_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_513 513 8 7 p.1 p.2 = false := by
  refine ⟨m_513_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_513_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_513_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_513_8_0 : chk [] q_513 513 8 8 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_513_8 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_513_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_513 513 8 8 p.1 p.2 = false := by
  refine ⟨m_513_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_513_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_513_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_513 : Imp [] 513 9 := by
  apply imp_of (Q := q_513) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_513, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_515
    · exact rect_521
    · exact rect_529
    · exact rect_545
    · exact rect_641
    · exact rect_769
    · exact rect_549
    · exact rect_553
    · exact rect_561
    · exact rect_581
    · exact rect_585
    · exact rect_649
    · exact rect_771
    · exact rect_519
    · exact rect_525
    · exact rect_537)
  right
  intro t ht
  interval_cases t
  · exact grade_513_0
  · exact grade_513_1
  · exact grade_513_2
  · exact grade_513_3
  · exact grade_513_4
  · exact grade_513_5
  · exact grade_513_6
  · exact grade_513_7
  · exact grade_513_8
def q_514 : List (ℕ × ℕ) := [(522, 8), (770, 8), (515, 7), (518, 7), (530, 7), (546, 7), (578, 7), (642, 7), (550, 6), (554, 6), (562, 6), (582, 6), (586, 6), (650, 6), (771, 6), (774, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_514 : Imp [] 514 9 :=
  imp_okE (e := (514,9)) (E := []) (Q := q_514) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_514, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_522
    · exact rect_770
    · exact rect_515
    · exact rect_518
    · exact rect_530
    · exact rect_546
    · exact rect_578
    · exact rect_642
    · exact rect_550
    · exact rect_554
    · exact rect_562
    · exact rect_582
    · exact rect_586
    · exact rect_650
    · exact rect_771
    · exact rect_774)
def q_516 : List (ℕ × ℕ) := [(518, 7), (524, 7), (532, 7), (580, 7), (644, 7), (772, 7), (549, 6), (550, 6), (581, 6), (582, 6), (596, 6), (652, 6), (774, 6), (519, 5), (525, 5), (534, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_516_0_0 : chk [] q_516 516 8 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_516_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_516_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_516 516 8 0 p.1 p.2 = false := by
  refine ⟨m_516_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_516_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_516_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_516_1_0 : chk [] q_516 516 8 1 503135569999504287455681822626517404734901525919390519223271606 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_516_1_1 : chk [] q_516 516 8 1 25824937347139792387023825098291090674988872324217887294354472777 1 = false := by decide +kernel
def m_516_1 : List (ℕ × ℕ) := [(503135569999504287455681822626517404734901525919390519223271606, 0), (25824937347139792387023825098291090674988872324217887294354472777, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_516_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_516 516 8 1 p.1 p.2 = false := by
  refine ⟨m_516_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_516_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_516_1_0
  · exact chk_516_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_516_2_0 : chk [] q_516 516 8 2 20724507857907613822548917169844706051577348057175766076933066426 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_516_2_1 : chk [] q_516 516 8 2 5603565059231682851930589751072902028146425792961511736644677957 0 = false := by decide +kernel
def m_516_2 : List (ℕ × ℕ) := [(20724507857907613822548917169844706051577348057175766076933066426, 1), (5603565059231682851930589751072902028146425792961511736644677957, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_516_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_516 516 8 2 p.1 p.2 = false := by
  refine ⟨m_516_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_516_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_516_2_0
  · exact chk_516_2_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_516_3_0 : chk [] q_516 516 8 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_516_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_516_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_516 516 8 3 p.1 p.2 = false := by
  refine ⟨m_516_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_516_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_516_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_516_4_0 : chk [] q_516 516 8 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_516_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_516_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_516 516 8 4 p.1 p.2 = false := by
  refine ⟨m_516_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_516_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_516_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_516_5_0 : chk [] q_516 516 8 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_516_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_516_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_516 516 8 5 p.1 p.2 = false := by
  refine ⟨m_516_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_516_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_516_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_516_6_0 : chk [] q_516 516 8 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_516_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_516_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_516 516 8 6 p.1 p.2 = false := by
  refine ⟨m_516_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_516_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_516_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_516_7_0 : chk [] q_516 516 8 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_516_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_516_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_516 516 8 7 p.1 p.2 = false := by
  refine ⟨m_516_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_516_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_516_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_516_8_0 : chk [] q_516 516 8 8 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_516_8 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_516_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_516 516 8 8 p.1 p.2 = false := by
  refine ⟨m_516_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_516_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_516_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_516 : Imp [] 516 9 := by
  apply imp_of (Q := q_516) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_516, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_518
    · exact rect_524
    · exact rect_532
    · exact rect_580
    · exact rect_644
    · exact rect_772
    · exact rect_549
    · exact rect_550
    · exact rect_581
    · exact rect_582
    · exact rect_596
    · exact rect_652
    · exact rect_774
    · exact rect_519
    · exact rect_525
    · exact rect_534)
  right
  intro t ht
  interval_cases t
  · exact grade_516_0
  · exact grade_516_1
  · exact grade_516_2
  · exact grade_516_3
  · exact grade_516_4
  · exact grade_516_5
  · exact grade_516_6
  · exact grade_516_7
  · exact grade_516_8
def q_520 : List (ℕ × ℕ) := [(522, 8), (648, 8), (521, 7), (524, 7), (536, 7), (552, 7), (584, 7), (776, 7), (553, 6), (554, 6), (585, 6), (586, 6), (600, 6), (649, 6), (650, 6), (652, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_520 : Imp [] 520 9 :=
  imp_okE (e := (520,9)) (E := []) (Q := q_520) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_520, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_522
    · exact rect_648
    · exact rect_521
    · exact rect_524
    · exact rect_536
    · exact rect_552
    · exact rect_584
    · exact rect_776
    · exact rect_553
    · exact rect_554
    · exact rect_585
    · exact rect_586
    · exact rect_600
    · exact rect_649
    · exact rect_650
    · exact rect_652)
def q_528 : List (ℕ × ℕ) := [(529, 7), (530, 7), (532, 7), (536, 7), (560, 7), (592, 7), (656, 7), (784, 7), (561, 6), (562, 6), (596, 6), (600, 6), (664, 6), (786, 6), (534, 5), (537, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_528_0_0 : chk [] q_528 528 8 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_528_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_528_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_528 528 8 0 p.1 p.2 = false := by
  refine ⟨m_528_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_528_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_528_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_528_1_0 : chk [] q_528 528 8 1 2250212533570978153986765610024905131106290660764508230634348670 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_528_1_1 : chk [] q_528 528 8 1 24077860383568318520492741310892702948617483189372769582943395713 0 = false := by decide +kernel
def m_528_1 : List (ℕ × ℕ) := [(2250212533570978153986765610024905131106290660764508230634348670, 1), (24077860383568318520492741310892702948617483189372769582943395713, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_528_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_528 528 8 1 p.1 p.2 = false := by
  refine ⟨m_528_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_528_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_528_1_0
  · exact chk_528_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_528_2_0 : chk [] q_528 528 8 2 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_528_2 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_528_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_528 528 8 2 p.1 p.2 = false := by
  refine ⟨m_528_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_528_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_528_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_528_3_0 : chk [] q_528 528 8 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_528_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_528_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_528 528 8 3 p.1 p.2 = false := by
  refine ⟨m_528_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_528_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_528_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_528_4_0 : chk [] q_528 528 8 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_528_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_528_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_528 528 8 4 p.1 p.2 = false := by
  refine ⟨m_528_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_528_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_528_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_528_5_0 : chk [] q_528 528 8 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_528_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_528_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_528 528 8 5 p.1 p.2 = false := by
  refine ⟨m_528_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_528_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_528_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_528_6_0 : chk [] q_528 528 8 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_528_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_528_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_528 528 8 6 p.1 p.2 = false := by
  refine ⟨m_528_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_528_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_528_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_528_7_0 : chk [] q_528 528 8 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_528_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_528_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_528 528 8 7 p.1 p.2 = false := by
  refine ⟨m_528_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_528_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_528_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_528_8_0 : chk [] q_528 528 8 8 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_528_8 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_528_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_528 528 8 8 p.1 p.2 = false := by
  refine ⟨m_528_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_528_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_528_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_528 : Imp [] 528 9 := by
  apply imp_of (Q := q_528) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_528, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_529
    · exact rect_530
    · exact rect_532
    · exact rect_536
    · exact rect_560
    · exact rect_592
    · exact rect_656
    · exact rect_784
    · exact rect_561
    · exact rect_562
    · exact rect_596
    · exact rect_600
    · exact rect_664
    · exact rect_786
    · exact rect_534
    · exact rect_537)
  right
  intro t ht
  interval_cases t
  · exact grade_528_0
  · exact grade_528_1
  · exact grade_528_2
  · exact grade_528_3
  · exact grade_528_4
  · exact grade_528_5
  · exact grade_528_6
  · exact grade_528_7
  · exact grade_528_8
def q_640 : List (ℕ × ℕ) := [(648, 8), (641, 7), (642, 7), (644, 7), (656, 7), (672, 6), (649, 6), (650, 6), (652, 6), (664, 6), (704, 5), (896, 5), (645, 5), (658, 5), (673, 5), (674, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_640_0_0 : chk [] q_640 640 8 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_640_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_640_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_640 640 8 0 p.1 p.2 = false := by
  refine ⟨m_640_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_640_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_640_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_640_1_0 : chk [] q_640 640 8 1 19576198534956822506378903792150603864518650022326707105705935182 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_640_1_1 : chk [] q_640 640 8 1 6751874382182474168100603128767004215205123827810570707871809201 1 = false := by decide +kernel
def m_640_1 : List (ℕ × ℕ) := [(19576198534956822506378903792150603864518650022326707105705935182, 0), (6751874382182474168100603128767004215205123827810570707871809201, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_640_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_640 640 8 1 p.1 p.2 = false := by
  refine ⟨m_640_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_640_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_640_1_0
  · exact chk_640_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_640_2_0 : chk [] q_640 640 8 2 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_640_2 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_640_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_640 640 8 2 p.1 p.2 = false := by
  refine ⟨m_640_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_640_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_640_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_640_3_0 : chk [] q_640 640 8 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_640_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_640_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_640 640 8 3 p.1 p.2 = false := by
  refine ⟨m_640_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_640_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_640_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_640_4_0 : chk [] q_640 640 8 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_640_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_640_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_640 640 8 4 p.1 p.2 = false := by
  refine ⟨m_640_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_640_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_640_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_640_5_0 : chk [] q_640 640 8 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_640_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_640_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_640 640 8 5 p.1 p.2 = false := by
  refine ⟨m_640_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_640_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_640_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_640_6_0 : chk [] q_640 640 8 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_640_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_640_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_640 640 8 6 p.1 p.2 = false := by
  refine ⟨m_640_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_640_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_640_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_640_7_0 : chk [] q_640 640 8 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_640_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_640_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_640 640 8 7 p.1 p.2 = false := by
  refine ⟨m_640_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_640_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_640_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_640_8_0 : chk [] q_640 640 8 8 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_640_8 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_640_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_640 640 8 8 p.1 p.2 = false := by
  refine ⟨m_640_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_640_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_640_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_640 : Imp [] 640 9 := by
  apply imp_of (Q := q_640) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_640, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_648
    · exact rect_641
    · exact rect_642
    · exact rect_644
    · exact rect_656
    · exact rect_672
    · exact rect_649
    · exact rect_650
    · exact rect_652
    · exact rect_664
    · exact rect_704
    · exact rect_896
    · exact rect_645
    · exact rect_658
    · exact rect_673
    · exact rect_674)
  right
  intro t ht
  interval_cases t
  · exact grade_640_0
  · exact grade_640_1
  · exact grade_640_2
  · exact grade_640_3
  · exact grade_640_4
  · exact grade_640_5
  · exact grade_640_6
  · exact grade_640_7
  · exact grade_640_8
def q_768 : List (ℕ × ℕ) := [(770, 8), (769, 7), (772, 7), (776, 7), (784, 7), (832, 6), (771, 6), (774, 6), (778, 6), (786, 6), (800, 5), (896, 5), (773, 5), (792, 5), (833, 5), (834, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_768_0_0 : chk [] q_768 768 8 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_768_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_768_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_768 768 8 0 p.1 p.2 = false := by
  refine ⟨m_768_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_768_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_768_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_768_1_0 : chk [] q_768 768 8 1 17772169980127554856070709263629371443827271242678837522060497799 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_768_1_1 : chk [] q_768 768 8 1 8555902937011741818408797657288236635896502607458440291517246584 1 = false := by decide +kernel
def m_768_1 : List (ℕ × ℕ) := [(17772169980127554856070709263629371443827271242678837522060497799, 0), (8555902937011741818408797657288236635896502607458440291517246584, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_768_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_768 768 8 1 p.1 p.2 = false := by
  refine ⟨m_768_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_768_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_768_1_0
  · exact chk_768_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_768_2_0 : chk [] q_768 768 8 2 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_768_2 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_768_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_768 768 8 2 p.1 p.2 = false := by
  refine ⟨m_768_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_768_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_768_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_768_3_0 : chk [] q_768 768 8 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_768_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_768_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_768 768 8 3 p.1 p.2 = false := by
  refine ⟨m_768_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_768_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_768_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_768_4_0 : chk [] q_768 768 8 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_768_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_768_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_768 768 8 4 p.1 p.2 = false := by
  refine ⟨m_768_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_768_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_768_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_768_5_0 : chk [] q_768 768 8 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_768_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_768_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_768 768 8 5 p.1 p.2 = false := by
  refine ⟨m_768_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_768_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_768_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_768_6_0 : chk [] q_768 768 8 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_768_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_768_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_768 768 8 6 p.1 p.2 = false := by
  refine ⟨m_768_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_768_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_768_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_768_7_0 : chk [] q_768 768 8 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_768_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_768_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_768 768 8 7 p.1 p.2 = false := by
  refine ⟨m_768_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_768_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_768_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_768_8_0 : chk [] q_768 768 8 8 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_768_8 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_768_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_768 768 8 8 p.1 p.2 = false := by
  refine ⟨m_768_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_768_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_768_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_768 : Imp [] 768 9 := by
  apply imp_of (Q := q_768) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_768, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_770
    · exact rect_769
    · exact rect_772
    · exact rect_776
    · exact rect_784
    · exact rect_832
    · exact rect_771
    · exact rect_774
    · exact rect_778
    · exact rect_786
    · exact rect_800
    · exact rect_896
    · exact rect_773
    · exact rect_792
    · exact rect_833
    · exact rect_834)
  right
  intro t ht
  interval_cases t
  · exact grade_768_0
  · exact grade_768_1
  · exact grade_768_2
  · exact grade_768_3
  · exact grade_768_4
  · exact grade_768_5
  · exact grade_768_6
  · exact grade_768_7
  · exact grade_768_8
def q_544 : List (ℕ × ℕ) := [(545, 7), (546, 7), (552, 7), (560, 7), (608, 6), (672, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_544 : Imp [] 544 8 :=
  imp_okE (e := (544,8)) (E := []) (Q := q_544) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_544, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_545
    · exact rect_546
    · exact rect_552
    · exact rect_560
    · exact rect_608
    · exact rect_672)
def q_576 : List (ℕ × ℕ) := [(578, 7), (580, 7), (584, 7), (592, 7), (608, 6), (832, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_576 : Imp [] 576 8 :=
  imp_okE (e := (576,8)) (E := []) (Q := q_576) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_576, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_578
    · exact rect_580
    · exact rect_584
    · exact rect_592
    · exact rect_608
    · exact rect_832)
def q_9 : List (ℕ × ℕ) := [(41, 7), (73, 7), (137, 7), (521, 7), (265, 6), (553, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_9 : Imp [] 9 8 :=
  imp_okE (e := (9,8)) (E := []) (Q := q_9) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_9, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_41
    · exact rect_73
    · exact rect_137
    · exact rect_521
    · exact rect_265
    · exact rect_553)
def q_17 : List (ℕ × ℕ) := [(49, 7), (529, 7), (561, 6), (21, 5), (273, 5), (177, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_17 : Imp [] 17 8 :=
  imp_okE (e := (17,8)) (E := []) (Q := q_17) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_17, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_49
    · exact rect_529
    · exact rect_561
    · exact rect_21
    · exact rect_273
    · exact rect_177)
def q_33 : List (ℕ × ℕ) := [(37, 7), (41, 7), (49, 7), (545, 7), (549, 6), (553, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_33 : Imp [] 33 8 :=
  imp_okE (e := (33,8)) (E := []) (Q := q_33) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_33, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_37
    · exact rect_41
    · exact rect_49
    · exact rect_545
    · exact rect_549
    · exact rect_553)
def q_129 : List (ℕ × ℕ) := [(137, 7), (641, 7), (133, 6), (649, 6), (131, 5), (165, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_129 : Imp [] 129 8 :=
  imp_okE (e := (129,8)) (E := []) (Q := q_129) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_129, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_137
    · exact rect_641
    · exact rect_133
    · exact rect_649
    · exact rect_131
    · exact rect_165)
def q_257 : List (ℕ × ℕ) := [(769, 7), (261, 6), (265, 6), (771, 6), (273, 5), (293, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_257 : Imp [] 257 8 :=
  imp_okE (e := (257,8)) (E := []) (Q := q_257) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_257, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_769
    · exact rect_261
    · exact rect_265
    · exact rect_771
    · exact rect_273
    · exact rect_293)
def q_6 : List (ℕ × ℕ) := [(38, 7), (70, 7), (262, 7), (518, 7), (134, 6), (550, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_6 : Imp [] 6 8 :=
  imp_okE (e := (6,8)) (E := []) (Q := q_6) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_6, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_38
    · exact rect_70
    · exact rect_262
    · exact rect_518
    · exact rect_134
    · exact rect_550)
def q_20 : List (ℕ × ℕ) := [(84, 7), (532, 7), (596, 6), (21, 5), (148, 5), (340, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_20 : Imp [] 20 8 :=
  imp_okE (e := (20,8)) (E := []) (Q := q_20) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_20, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_84
    · exact rect_532
    · exact rect_596
    · exact rect_21
    · exact rect_148
    · exact rect_340)
def q_68 : List (ℕ × ℕ) := [(69, 7), (70, 7), (84, 7), (580, 7), (581, 6), (582, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_68 : Imp [] 68 8 :=
  imp_okE (e := (68,8)) (E := []) (Q := q_68) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_68, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_69
    · exact rect_70
    · exact rect_84
    · exact rect_580
    · exact rect_581
    · exact rect_582)
def q_132 : List (ℕ × ℕ) := [(644, 7), (133, 6), (134, 6), (652, 6), (148, 5), (165, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_132 : Imp [] 132 8 :=
  imp_okE (e := (132,8)) (E := []) (Q := q_132) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_132, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_644
    · exact rect_133
    · exact rect_134
    · exact rect_652
    · exact rect_148
    · exact rect_165)
def q_260 : List (ℕ × ℕ) := [(262, 7), (772, 7), (261, 6), (774, 6), (268, 5), (293, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_260 : Imp [] 260 8 :=
  imp_okE (e := (260,8)) (E := []) (Q := q_260) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_260, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_262
    · exact rect_772
    · exact rect_261
    · exact rect_774
    · exact rect_268
    · exact rect_293)
def q_18 : List (ℕ × ℕ) := [(50, 7), (274, 7), (530, 7), (146, 6), (562, 6), (786, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_18 : Imp [] 18 8 :=
  imp_okE (e := (18,8)) (E := []) (Q := q_18) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_18, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_50
    · exact rect_274
    · exact rect_530
    · exact rect_146
    · exact rect_562
    · exact rect_786)
def q_24 : List (ℕ × ℕ) := [(88, 7), (152, 7), (536, 7), (280, 6), (600, 6), (664, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_24 : Imp [] 24 8 :=
  imp_okE (e := (24,8)) (E := []) (Q := q_24) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_24, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_88
    · exact rect_152
    · exact rect_536
    · exact rect_280
    · exact rect_600
    · exact rect_664)
def q_48 : List (ℕ × ℕ) := [(49, 7), (50, 7), (560, 7), (561, 6), (562, 6), (56, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_48 : Imp [] 48 8 :=
  imp_okE (e := (48,8)) (E := []) (Q := q_48) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_48, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_49
    · exact rect_50
    · exact rect_560
    · exact rect_561
    · exact rect_562
    · exact rect_56)
def q_80 : List (ℕ × ℕ) := [(84, 7), (88, 7), (592, 7), (596, 6), (600, 6), (82, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_80 : Imp [] 80 8 :=
  imp_okE (e := (80,8)) (E := []) (Q := q_80) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_80, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_84
    · exact rect_88
    · exact rect_592
    · exact rect_596
    · exact rect_600
    · exact rect_82)
def q_144 : List (ℕ × ℕ) := [(152, 7), (656, 7), (146, 6), (664, 6), (148, 5), (177, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_144 : Imp [] 144 8 :=
  imp_okE (e := (144,8)) (E := []) (Q := q_144) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_144, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_152
    · exact rect_656
    · exact rect_146
    · exact rect_664
    · exact rect_148
    · exact rect_177)
def q_272 : List (ℕ × ℕ) := [(274, 7), (784, 7), (280, 6), (786, 6), (273, 5), (340, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_272 : Imp [] 272 8 :=
  imp_okE (e := (272,8)) (E := []) (Q := q_272) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_272, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_274
    · exact rect_784
    · exact rect_280
    · exact rect_786
    · exact rect_273
    · exact rect_340)
def q_130 : List (ℕ × ℕ) := [(642, 7), (134, 6), (146, 6), (650, 6), (131, 5), (166, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_130 : Imp [] 130 8 :=
  imp_okE (e := (130,8)) (E := []) (Q := q_130) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_130, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_642
    · exact rect_134
    · exact rect_146
    · exact rect_650
    · exact rect_131
    · exact rect_166)
def q_192 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_192 : Imp [] 192 6 :=
  imp_okE (e := (192,6)) (E := []) (Q := q_192) (Or.inl rfl) (by decide +kernel) (by simp [q_192])
def q_384 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_384 : Imp [] 384 6 :=
  imp_okE (e := (384,6)) (E := []) (Q := q_384) (Or.inl rfl) (by decide +kernel) (by simp [q_384])
def q_264 : List (ℕ × ℕ) := [(776, 7), (265, 6), (280, 6), (778, 6), (268, 5), (329, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_264 : Imp [] 264 8 :=
  imp_okE (e := (264,8)) (E := []) (Q := q_264) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_264, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_776
    · exact rect_265
    · exact rect_280
    · exact rect_778
    · exact rect_268
    · exact rect_329)
def q_288 : List (ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_288 : Imp [] 288 6 :=
  imp_okE (e := (288,6)) (E := []) (Q := q_288) (Or.inl rfl) (by decide +kernel) (by simp [q_288])
def q_34 : List (ℕ × ℕ) := [(38, 7), (42, 7), (50, 7), (546, 7), (550, 6), (554, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_34 : Imp [] 34 8 :=
  imp_okE (e := (34,8)) (E := []) (Q := q_34) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_34, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_38
    · exact rect_42
    · exact rect_50
    · exact rect_546
    · exact rect_550
    · exact rect_554)
def q_40 : List (ℕ × ℕ) := [(41, 7), (42, 7), (552, 7), (553, 6), (554, 6), (56, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_40 : Imp [] 40 8 :=
  imp_okE (e := (40,8)) (E := []) (Q := q_40) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_40, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_41
    · exact rect_42
    · exact rect_552
    · exact rect_553
    · exact rect_554
    · exact rect_56)
def q_66 : List (ℕ × ℕ) := [(70, 7), (74, 7), (578, 7), (582, 6), (586, 6), (82, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_66 : Imp [] 66 8 :=
  imp_okE (e := (66,8)) (E := []) (Q := q_66) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_66, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_70
    · exact rect_74
    · exact rect_578
    · exact rect_582
    · exact rect_586
    · exact rect_82)
def q_72 : List (ℕ × ℕ) := [(73, 7), (74, 7), (88, 7), (584, 7), (585, 6), (586, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_72 : Imp [] 72 8 :=
  imp_okE (e := (72,8)) (E := []) (Q := q_72) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_72, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_73
    · exact rect_74
    · exact rect_88
    · exact rect_584
    · exact rect_585
    · exact rect_586)
def q_512 : List (ℕ × ℕ) := [(513, 9), (514, 9), (516, 9), (520, 9), (528, 9), (640, 9), (768, 9), (544, 8), (576, 8), (522, 8), (648, 8), (770, 8), (515, 7), (518, 7), (521, 7), (524, 7), (529, 7), (530, 7), (532, 7), (536, 7), (545, 7), (546, 7), (552, 7), (560, 7), (578, 7), (580, 7), (584, 7), (592, 7), (641, 7), (642, 7), (644, 7), (656, 7), (769, 7), (772, 7), (776, 7), (784, 7), (608, 6), (672, 6), (832, 6), (549, 6), (550, 6), (553, 6), (554, 6), (561, 6), (562, 6), (581, 6), (582, 6), (585, 6), (586, 6), (596, 6), (600, 6), (649, 6), (650, 6), (652, 6), (664, 6), (771, 6), (774, 6), (778, 6), (786, 6), (704, 5), (800, 5), (896, 5), (519, 5), (525, 5), (534, 5), (537, 5), (538, 5), (556, 5), (564, 5), (579, 5), (593, 5), (609, 5), (610, 5), (612, 5), (616, 5), (624, 5), (645, 5), (658, 5), (673, 5), (674, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_0_0 : chk [] q_512 512 10 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_512_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_512_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_512 512 10 0 p.1 p.2 = false := by
  refine ⟨m_512_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_512_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_512_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_0_0 : component q_512 512 10 1 1024 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_0_1 : component q_512 512 10 1 1024 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_0_2 : component q_512 512 10 1 1024 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_0_3 : component q_512 512 10 1 1024 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_0_4 : component q_512 512 10 1 1024 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_0_5 : component q_512 512 10 1 1024 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_0_6 : component q_512 512 10 1 1024 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_0_7 : component q_512 512 10 1 1024 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_0_8 : component q_512 512 10 1 1024 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_0_9 : component q_512 512 10 1 1024 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_0_10 : component q_512 512 10 1 1024 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_0 : chk [] q_512 512 10 1 1024 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_512_1_0_0
  · exact chk_512_1_0_1
  · exact chk_512_1_0_2
  · exact chk_512_1_0_3
  · exact chk_512_1_0_4
  · exact chk_512_1_0_5
  · exact chk_512_1_0_6
  · exact chk_512_1_0_7
  · exact chk_512_1_0_8
  · exact chk_512_1_0_9
  · exact chk_512_1_0_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_1_0 : component q_512 512 10 1 65536 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_1_1 : component q_512 512 10 1 65536 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_1_2 : component q_512 512 10 1 65536 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_1_3 : component q_512 512 10 1 65536 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_1_4 : component q_512 512 10 1 65536 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_1_5 : component q_512 512 10 1 65536 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_1_6 : component q_512 512 10 1 65536 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_1_7 : component q_512 512 10 1 65536 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_1_8 : component q_512 512 10 1 65536 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_1_9 : component q_512 512 10 1 65536 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_1_10 : component q_512 512 10 1 65536 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_1 : chk [] q_512 512 10 1 65536 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_512_1_1_0
  · exact chk_512_1_1_1
  · exact chk_512_1_1_2
  · exact chk_512_1_1_3
  · exact chk_512_1_1_4
  · exact chk_512_1_1_5
  · exact chk_512_1_1_6
  · exact chk_512_1_1_7
  · exact chk_512_1_1_8
  · exact chk_512_1_1_9
  · exact chk_512_1_1_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_2_0 : component q_512 512 10 1 4503599627370496 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_2_1 : component q_512 512 10 1 4503599627370496 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_2_2 : component q_512 512 10 1 4503599627370496 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_2_3 : component q_512 512 10 1 4503599627370496 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_2_4 : component q_512 512 10 1 4503599627370496 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_2_5 : component q_512 512 10 1 4503599627370496 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_2_6 : component q_512 512 10 1 4503599627370496 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_2_7 : component q_512 512 10 1 4503599627370496 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_2_8 : component q_512 512 10 1 4503599627370496 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_2_9 : component q_512 512 10 1 4503599627370496 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_2_10 : component q_512 512 10 1 4503599627370496 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_2 : chk [] q_512 512 10 1 4503599627370496 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_512_1_2_0
  · exact chk_512_1_2_1
  · exact chk_512_1_2_2
  · exact chk_512_1_2_3
  · exact chk_512_1_2_4
  · exact chk_512_1_2_5
  · exact chk_512_1_2_6
  · exact chk_512_1_2_7
  · exact chk_512_1_2_8
  · exact chk_512_1_2_9
  · exact chk_512_1_2_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_3_0 : component q_512 512 10 1 324518553658426726783156020576256 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_3_1 : component q_512 512 10 1 324518553658426726783156020576256 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_3_2 : component q_512 512 10 1 324518553658426726783156020576256 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_3_3 : component q_512 512 10 1 324518553658426726783156020576256 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_3_4 : component q_512 512 10 1 324518553658426726783156020576256 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_3_5 : component q_512 512 10 1 324518553658426726783156020576256 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_3_6 : component q_512 512 10 1 324518553658426726783156020576256 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_3_7 : component q_512 512 10 1 324518553658426726783156020576256 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_3_8 : component q_512 512 10 1 324518553658426726783156020576256 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_3_9 : component q_512 512 10 1 324518553658426726783156020576256 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_3_10 : component q_512 512 10 1 324518553658426726783156020576256 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_3 : chk [] q_512 512 10 1 324518553658426726783156020576256 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_512_1_3_0
  · exact chk_512_1_3_1
  · exact chk_512_1_3_2
  · exact chk_512_1_3_3
  · exact chk_512_1_3_4
  · exact chk_512_1_3_5
  · exact chk_512_1_3_6
  · exact chk_512_1_3_7
  · exact chk_512_1_3_8
  · exact chk_512_1_3_9
  · exact chk_512_1_3_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_4_0 : component q_512 512 10 1 392318858461667547739736838950479151006397215279002157056 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_4_1 : component q_512 512 10 1 392318858461667547739736838950479151006397215279002157056 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_4_2 : component q_512 512 10 1 392318858461667547739736838950479151006397215279002157056 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_4_3 : component q_512 512 10 1 392318858461667547739736838950479151006397215279002157056 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_4_4 : component q_512 512 10 1 392318858461667547739736838950479151006397215279002157056 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_4_5 : component q_512 512 10 1 392318858461667547739736838950479151006397215279002157056 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_4_6 : component q_512 512 10 1 392318858461667547739736838950479151006397215279002157056 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_4_7 : component q_512 512 10 1 392318858461667547739736838950479151006397215279002157056 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_4_8 : component q_512 512 10 1 392318858461667547739736838950479151006397215279002157056 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_4_9 : component q_512 512 10 1 392318858461667547739736838950479151006397215279002157056 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_4_10 : component q_512 512 10 1 392318858461667547739736838950479151006397215279002157056 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_4 : chk [] q_512 512 10 1 392318858461667547739736838950479151006397215279002157056 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_512_1_4_0
  · exact chk_512_1_4_1
  · exact chk_512_1_4_2
  · exact chk_512_1_4_3
  · exact chk_512_1_4_4
  · exact chk_512_1_4_5
  · exact chk_512_1_4_6
  · exact chk_512_1_4_7
  · exact chk_512_1_4_8
  · exact chk_512_1_4_9
  · exact chk_512_1_4_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_5_0 : component q_512 512 10 1 1645504557321206042154969182557350504982735865633579863348609024 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_5_1 : component q_512 512 10 1 1645504557321206042154969182557350504982735865633579863348609024 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_5_2 : component q_512 512 10 1 1645504557321206042154969182557350504982735865633579863348609024 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_5_3 : component q_512 512 10 1 1645504557321206042154969182557350504982735865633579863348609024 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_5_4 : component q_512 512 10 1 1645504557321206042154969182557350504982735865633579863348609024 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_5_5 : component q_512 512 10 1 1645504557321206042154969182557350504982735865633579863348609024 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_5_6 : component q_512 512 10 1 1645504557321206042154969182557350504982735865633579863348609024 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_5_7 : component q_512 512 10 1 1645504557321206042154969182557350504982735865633579863348609024 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_5_8 : component q_512 512 10 1 1645504557321206042154969182557350504982735865633579863348609024 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_5_9 : component q_512 512 10 1 1645504557321206042154969182557350504982735865633579863348609024 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_5_10 : component q_512 512 10 1 1645504557321206042154969182557350504982735865633579863348609024 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_5 : chk [] q_512 512 10 1 1645504557321206042154969182557350504982735865633579863348609024 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_512_1_5_0
  · exact chk_512_1_5_1
  · exact chk_512_1_5_2
  · exact chk_512_1_5_3
  · exact chk_512_1_5_4
  · exact chk_512_1_5_5
  · exact chk_512_1_5_6
  · exact chk_512_1_5_7
  · exact chk_512_1_5_8
  · exact chk_512_1_5_9
  · exact chk_512_1_5_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_6_0 : component q_512 512 10 1 332306998946228968225951765070086144 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_6_1 : component q_512 512 10 1 332306998946228968225951765070086144 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_6_2 : component q_512 512 10 1 332306998946228968225951765070086144 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_6_3 : component q_512 512 10 1 332306998946228968225951765070086144 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_6_4 : component q_512 512 10 1 332306998946228968225951765070086144 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_6_5 : component q_512 512 10 1 332306998946228968225951765070086144 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_6_6 : component q_512 512 10 1 332306998946228968225951765070086144 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_6_7 : component q_512 512 10 1 332306998946228968225951765070086144 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_6_8 : component q_512 512 10 1 332306998946228968225951765070086144 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_6_9 : component q_512 512 10 1 332306998946228968225951765070086144 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_6_10 : component q_512 512 10 1 332306998946228968225951765070086144 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_6 : chk [] q_512 512 10 1 332306998946228968225951765070086144 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_512_1_6_0
  · exact chk_512_1_6_1
  · exact chk_512_1_6_2
  · exact chk_512_1_6_3
  · exact chk_512_1_6_4
  · exact chk_512_1_6_5
  · exact chk_512_1_6_6
  · exact chk_512_1_6_7
  · exact chk_512_1_6_8
  · exact chk_512_1_6_9
  · exact chk_512_1_6_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_7_0 : component q_512 512 10 1 1361129467683753853853498429727072845824 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_7_1 : component q_512 512 10 1 1361129467683753853853498429727072845824 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_7_2 : component q_512 512 10 1 1361129467683753853853498429727072845824 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_7_3 : component q_512 512 10 1 1361129467683753853853498429727072845824 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_7_4 : component q_512 512 10 1 1361129467683753853853498429727072845824 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_7_5 : component q_512 512 10 1 1361129467683753853853498429727072845824 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_7_6 : component q_512 512 10 1 1361129467683753853853498429727072845824 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_7_7 : component q_512 512 10 1 1361129467683753853853498429727072845824 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_7_8 : component q_512 512 10 1 1361129467683753853853498429727072845824 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_7_9 : component q_512 512 10 1 1361129467683753853853498429727072845824 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_7_10 : component q_512 512 10 1 1361129467683753853853498429727072845824 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_7 : chk [] q_512 512 10 1 1361129467683753853853498429727072845824 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_512_1_7_0
  · exact chk_512_1_7_1
  · exact chk_512_1_7_2
  · exact chk_512_1_7_3
  · exact chk_512_1_7_4
  · exact chk_512_1_7_5
  · exact chk_512_1_7_6
  · exact chk_512_1_7_7
  · exact chk_512_1_7_8
  · exact chk_512_1_7_9
  · exact chk_512_1_7_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_8_0 : component q_512 512 10 1 22300745198530623141535718272648361505980416 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_8_1 : component q_512 512 10 1 22300745198530623141535718272648361505980416 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_8_2 : component q_512 512 10 1 22300745198530623141535718272648361505980416 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_8_3 : component q_512 512 10 1 22300745198530623141535718272648361505980416 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_8_4 : component q_512 512 10 1 22300745198530623141535718272648361505980416 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_8_5 : component q_512 512 10 1 22300745198530623141535718272648361505980416 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_8_6 : component q_512 512 10 1 22300745198530623141535718272648361505980416 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_8_7 : component q_512 512 10 1 22300745198530623141535718272648361505980416 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_8_8 : component q_512 512 10 1 22300745198530623141535718272648361505980416 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_8_9 : component q_512 512 10 1 22300745198530623141535718272648361505980416 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_8_10 : component q_512 512 10 1 22300745198530623141535718272648361505980416 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_8 : chk [] q_512 512 10 1 22300745198530623141535718272648361505980416 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_512_1_8_0
  · exact chk_512_1_8_1
  · exact chk_512_1_8_2
  · exact chk_512_1_8_3
  · exact chk_512_1_8_4
  · exact chk_512_1_8_5
  · exact chk_512_1_8_6
  · exact chk_512_1_8_7
  · exact chk_512_1_8_8
  · exact chk_512_1_8_9
  · exact chk_512_1_8_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_9_0 : component q_512 512 10 1 16384 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_9_1 : component q_512 512 10 1 16384 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_9_2 : component q_512 512 10 1 16384 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_9_3 : component q_512 512 10 1 16384 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_9_4 : component q_512 512 10 1 16384 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_9_5 : component q_512 512 10 1 16384 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_9_6 : component q_512 512 10 1 16384 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_9_7 : component q_512 512 10 1 16384 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_9_8 : component q_512 512 10 1 16384 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_9_9 : component q_512 512 10 1 16384 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_9_10 : component q_512 512 10 1 16384 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_9 : chk [] q_512 512 10 1 16384 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_512_1_9_0
  · exact chk_512_1_9_1
  · exact chk_512_1_9_2
  · exact chk_512_1_9_3
  · exact chk_512_1_9_4
  · exact chk_512_1_9_5
  · exact chk_512_1_9_6
  · exact chk_512_1_9_7
  · exact chk_512_1_9_8
  · exact chk_512_1_9_9
  · exact chk_512_1_9_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_10 : chk [] q_512 512 10 1 302231454903657293676544 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_11 : chk [] q_512 512 10 1 18446744073709551616 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_12 : chk [] q_512 512 10 1 401734511064747568885490523085290650630550748445698208825344 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_13 : chk [] q_512 512 10 1 4194304 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_14 : chk [] q_512 512 10 1 4398046511104 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_15 : chk [] q_512 512 10 1 87112285931760246646623899502532662132736 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_16 : chk [] q_512 512 10 1 72057594037927936 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_17 : chk [] q_512 512 10 1 67108864 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_18 : chk [] q_512 512 10 1 4835703278458516698824704 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_19 : chk [] q_512 512 10 1 5846006549323611672814739330865132078623730171904 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_20 : chk [] q_512 512 10 1 374144419156711147060143317175368453031918731001856 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_21 : chk [] q_512 512 10 1 309485009821345068724781056 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_22 : chk [] q_512 512 10 1 274877906944 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_23 : chk [] q_512 512 10 1 2658466142678153887078789800402094080 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_24 : chk [] q_512 512 10 1 784642206667784046479727873605027173612271896726654156800 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_25 : chk [] q_512 512 10 1 98116404152565054301890211756485646725765922210543829568 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_26 : chk [] q_512 512 10 1 1613227405958977914979789378038475986345514836915363854168064 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_27 : chk [] q_512 512 10 1 1029444876165723634489695785561642402897412369066164650770561 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_28 : chk [] q_512 512 10 1 6684964267020599585526139673814556564821775401108816116218102018 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_29 : chk [] q_512 512 10 1 417803916027266856435506877381387002805042517532734496505331712 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_30 : chk [] q_512 512 10 1 50218352414658912927190537181197904686389086813932434227232 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_31 : chk [] q_512 512 10 1 54639032103565311289752690100719140033199853324910877825040388 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_32 : chk [] q_512 512 10 1 848463336408615868775820053475613086118190741040898928531210248 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_33 : chk [] q_512 512 10 1 12557268742509168802244509255712965295347197770099989938192 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_34 : chk [] q_512 512 10 1 218543770561775793882180511930646337912791197028508570608467968 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_1_35 : chk [] q_512 512 10 1 16455045580204071326750309743205528125457005041428550416920084480 0 = false := by decide +kernel
def m_512_1 : List (ℕ × ℕ) := [(1024, 0), (65536, 0), (4503599627370496, 0), (324518553658426726783156020576256, 0), (392318858461667547739736838950479151006397215279002157056, 0), (1645504557321206042154969182557350504982735865633579863348609024, 0), (332306998946228968225951765070086144, 0), (1361129467683753853853498429727072845824, 0), (22300745198530623141535718272648361505980416, 0), (16384, 0), (302231454903657293676544, 0), (18446744073709551616, 0), (401734511064747568885490523085290650630550748445698208825344, 0), (4194304, 0), (4398046511104, 0), (87112285931760246646623899502532662132736, 0), (72057594037927936, 0), (67108864, 0), (4835703278458516698824704, 0), (5846006549323611672814739330865132078623730171904, 0), (374144419156711147060143317175368453031918731001856, 0), (309485009821345068724781056, 0), (274877906944, 0), (2658466142678153887078789800402094080, 1), (784642206667784046479727873605027173612271896726654156800, 0), (98116404152565054301890211756485646725765922210543829568, 0), (1613227405958977914979789378038475986345514836915363854168064, 0), (1029444876165723634489695785561642402897412369066164650770561, 0), (6684964267020599585526139673814556564821775401108816116218102018, 0), (417803916027266856435506877381387002805042517532734496505331712, 0), (50218352414658912927190537181197904686389086813932434227232, 0), (54639032103565311289752690100719140033199853324910877825040388, 0), (848463336408615868775820053475613086118190741040898928531210248, 0), (12557268742509168802244509255712965295347197770099989938192, 0), (218543770561775793882180511930646337912791197028508570608467968, 0), (16455045580204071326750309743205528125457005041428550416920084480, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_512_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_512 512 10 1 p.1 p.2 = false := by
  refine ⟨m_512_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_512_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk_512_1_0
  · exact chk_512_1_1
  · exact chk_512_1_2
  · exact chk_512_1_3
  · exact chk_512_1_4
  · exact chk_512_1_5
  · exact chk_512_1_6
  · exact chk_512_1_7
  · exact chk_512_1_8
  · exact chk_512_1_9
  · exact chk_512_1_10
  · exact chk_512_1_11
  · exact chk_512_1_12
  · exact chk_512_1_13
  · exact chk_512_1_14
  · exact chk_512_1_15
  · exact chk_512_1_16
  · exact chk_512_1_17
  · exact chk_512_1_18
  · exact chk_512_1_19
  · exact chk_512_1_20
  · exact chk_512_1_21
  · exact chk_512_1_22
  · exact chk_512_1_23
  · exact chk_512_1_24
  · exact chk_512_1_25
  · exact chk_512_1_26
  · exact chk_512_1_27
  · exact chk_512_1_28
  · exact chk_512_1_29
  · exact chk_512_1_30
  · exact chk_512_1_31
  · exact chk_512_1_32
  · exact chk_512_1_33
  · exact chk_512_1_34
  · exact chk_512_1_35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_0_0 : component q_512 512 10 2 65536 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_0_1 : component q_512 512 10 2 65536 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_0_2 : component q_512 512 10 2 65536 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_0_3 : component q_512 512 10 2 65536 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_0_4 : component q_512 512 10 2 65536 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_0_5 : component q_512 512 10 2 65536 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_0_6 : component q_512 512 10 2 65536 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_0_7 : component q_512 512 10 2 65536 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_0_8 : component q_512 512 10 2 65536 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_0_9 : component q_512 512 10 2 65536 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_0_10 : component q_512 512 10 2 65536 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_0 : chk [] q_512 512 10 2 65536 0 = false := by
  apply components (n := 11) (by decide)
  intro i hi
  interval_cases i
  · exact chk_512_2_0_0
  · exact chk_512_2_0_1
  · exact chk_512_2_0_2
  · exact chk_512_2_0_3
  · exact chk_512_2_0_4
  · exact chk_512_2_0_5
  · exact chk_512_2_0_6
  · exact chk_512_2_0_7
  · exact chk_512_2_0_8
  · exact chk_512_2_0_9
  · exact chk_512_2_0_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_1 : chk [] q_512 512 10 2 6427764442987342332705807452086743881993644758079957544997124 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_2 : chk [] q_512 512 10 2 258770478570538556716421571909695873563521903322864651004281856 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_3 : chk [] q_512 512 10 2 6582024752067744288493620397215289966896654435656174317283574272 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_4 : chk [] q_512 512 10 2 3291009513294968865040752885371871353244154457883137073437745154 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_5 : chk [] q_512 512 10 2 16043669459935679734968447223651934758643714009299063977504147480 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_6 : chk [] q_512 512 10 2 38680288620854263955139466887900653054673993459926586192035904 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_7 : chk [] q_512 512 10 2 401734511064747568972645676701044909932211019774895893643296 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_8 : chk [] q_512 512 10 2 107088925695455949523373405418287271452132266609468717043564672 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_2_9 : chk [] q_512 512 10 2 2925880073517333840414076996928128787637673689089 1 = false := by decide +kernel
def m_512_2 : List (ℕ × ℕ) := [(65536, 0), (6427764442987342332705807452086743881993644758079957544997124, 0), (258770478570538556716421571909695873563521903322864651004281856, 0), (6582024752067744288493620397215289966896654435656174317283574272, 0), (3291009513294968865040752885371871353244154457883137073437745154, 0), (16043669459935679734968447223651934758643714009299063977504147480, 0), (38680288620854263955139466887900653054673993459926586192035904, 0), (401734511064747568972645676701044909932211019774895893643296, 0), (107088925695455949523373405418287271452132266609468717043564672, 0), (2925880073517333840414076996928128787637673689089, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_512_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_512 512 10 2 p.1 p.2 = false := by
  refine ⟨m_512_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_512_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk_512_2_0
  · exact chk_512_2_1
  · exact chk_512_2_2
  · exact chk_512_2_3
  · exact chk_512_2_4
  · exact chk_512_2_5
  · exact chk_512_2_6
  · exact chk_512_2_7
  · exact chk_512_2_8
  · exact chk_512_2_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_3_0 : chk [] q_512 512 10 3 13521605689787922302458249013069754687742273610615550859684274753 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_3_1 : chk [] q_512 512 10 3 12806467227351374372021257907847853391981500239521726953893469630 0 = false := by decide +kernel
def m_512_3 : List (ℕ × ℕ) := [(13521605689787922302458249013069754687742273610615550859684274753, 1), (12806467227351374372021257907847853391981500239521726953893469630, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_512_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_512 512 10 3 p.1 p.2 = false := by
  refine ⟨m_512_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_512_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_512_3_0
  · exact chk_512_3_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_4_0 : chk [] q_512 512 10 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_512_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_512_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_512 512 10 4 p.1 p.2 = false := by
  refine ⟨m_512_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_512_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_512_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_5_0 : chk [] q_512 512 10 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_512_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_512_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_512 512 10 5 p.1 p.2 = false := by
  refine ⟨m_512_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_512_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_512_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_6_0 : chk [] q_512 512 10 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_512_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_512_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_512 512 10 6 p.1 p.2 = false := by
  refine ⟨m_512_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_512_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_512_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_7_0 : chk [] q_512 512 10 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_512_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_512_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_512 512 10 7 p.1 p.2 = false := by
  refine ⟨m_512_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_512_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_512_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_8_0 : chk [] q_512 512 10 8 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_512_8 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_512_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_512 512 10 8 p.1 p.2 = false := by
  refine ⟨m_512_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_512_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_512_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_9_0 : chk [] q_512 512 10 9 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_512_9 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_512_9 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_512 512 10 9 p.1 p.2 = false := by
  refine ⟨m_512_9, by decide +kernel, ?_⟩
  intro p h
  simp only [m_512_9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_512_9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_512_10_0 : chk [] q_512 512 10 10 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_512_10 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_512_10 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_512 512 10 10 p.1 p.2 = false := by
  refine ⟨m_512_10, by decide +kernel, ?_⟩
  intro p h
  simp only [m_512_10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_512_10_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_512 : Imp [] 512 11 := by
  apply imp_of (Q := q_512) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_512, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_513
    · exact rect_514
    · exact rect_516
    · exact rect_520
    · exact rect_528
    · exact rect_640
    · exact rect_768
    · exact rect_544
    · exact rect_576
    · exact rect_522
    · exact rect_648
    · exact rect_770
    · exact rect_515
    · exact rect_518
    · exact rect_521
    · exact rect_524
    · exact rect_529
    · exact rect_530
    · exact rect_532
    · exact rect_536
    · exact rect_545
    · exact rect_546
    · exact rect_552
    · exact rect_560
    · exact rect_578
    · exact rect_580
    · exact rect_584
    · exact rect_592
    · exact rect_641
    · exact rect_642
    · exact rect_644
    · exact rect_656
    · exact rect_769
    · exact rect_772
    · exact rect_776
    · exact rect_784
    · exact rect_608
    · exact rect_672
    · exact rect_832
    · exact rect_549
    · exact rect_550
    · exact rect_553
    · exact rect_554
    · exact rect_561
    · exact rect_562
    · exact rect_581
    · exact rect_582
    · exact rect_585
    · exact rect_586
    · exact rect_596
    · exact rect_600
    · exact rect_649
    · exact rect_650
    · exact rect_652
    · exact rect_664
    · exact rect_771
    · exact rect_774
    · exact rect_778
    · exact rect_786
    · exact rect_704
    · exact rect_800
    · exact rect_896
    · exact rect_519
    · exact rect_525
    · exact rect_534
    · exact rect_537
    · exact rect_538
    · exact rect_556
    · exact rect_564
    · exact rect_579
    · exact rect_593
    · exact rect_609
    · exact rect_610
    · exact rect_612
    · exact rect_616
    · exact rect_624
    · exact rect_645
    · exact rect_658
    · exact rect_673
    · exact rect_674)
  right
  intro t ht
  interval_cases t
  · exact grade_512_0
  · exact grade_512_1
  · exact grade_512_2
  · exact grade_512_3
  · exact grade_512_4
  · exact grade_512_5
  · exact grade_512_6
  · exact grade_512_7
  · exact grade_512_8
  · exact grade_512_9
  · exact grade_512_10
def q_1 : List (ℕ × ℕ) := [(513, 9), (9, 8), (17, 8), (33, 8), (129, 8), (257, 8), (37, 7), (41, 7), (49, 7), (69, 7), (73, 7), (137, 7), (515, 7), (521, 7), (529, 7), (545, 7), (641, 7), (769, 7), (133, 6), (261, 6), (265, 6), (549, 6), (553, 6), (561, 6), (581, 6), (585, 6), (649, 6), (771, 6), (21, 5), (131, 5), (273, 5), (101, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_1 : Imp [] 1 10 :=
  imp_okE (e := (1,10)) (E := []) (Q := q_1) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_1, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_513
    · exact rect_9
    · exact rect_17
    · exact rect_33
    · exact rect_129
    · exact rect_257
    · exact rect_37
    · exact rect_41
    · exact rect_49
    · exact rect_69
    · exact rect_73
    · exact rect_137
    · exact rect_515
    · exact rect_521
    · exact rect_529
    · exact rect_545
    · exact rect_641
    · exact rect_769
    · exact rect_133
    · exact rect_261
    · exact rect_265
    · exact rect_549
    · exact rect_553
    · exact rect_561
    · exact rect_581
    · exact rect_585
    · exact rect_649
    · exact rect_771
    · exact rect_21
    · exact rect_131
    · exact rect_273
    · exact rect_101)
def q_4 : List (ℕ × ℕ) := [(516, 9), (6, 8), (20, 8), (68, 8), (132, 8), (260, 8), (37, 7), (38, 7), (69, 7), (70, 7), (84, 7), (262, 7), (518, 7), (524, 7), (532, 7), (580, 7), (644, 7), (772, 7), (133, 6), (134, 6), (261, 6), (549, 6), (550, 6), (581, 6), (582, 6), (596, 6), (652, 6), (774, 6), (21, 5), (148, 5), (268, 5), (101, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_4 : Imp [] 4 10 :=
  imp_okE (e := (4,10)) (E := []) (Q := q_4) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_4, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_516
    · exact rect_6
    · exact rect_20
    · exact rect_68
    · exact rect_132
    · exact rect_260
    · exact rect_37
    · exact rect_38
    · exact rect_69
    · exact rect_70
    · exact rect_84
    · exact rect_262
    · exact rect_518
    · exact rect_524
    · exact rect_532
    · exact rect_580
    · exact rect_644
    · exact rect_772
    · exact rect_133
    · exact rect_134
    · exact rect_261
    · exact rect_549
    · exact rect_550
    · exact rect_581
    · exact rect_582
    · exact rect_596
    · exact rect_652
    · exact rect_774
    · exact rect_21
    · exact rect_148
    · exact rect_268
    · exact rect_101)
def q_16 : List (ℕ × ℕ) := [(528, 9), (17, 8), (18, 8), (20, 8), (24, 8), (48, 8), (80, 8), (144, 8), (272, 8), (49, 7), (50, 7), (84, 7), (88, 7), (152, 7), (274, 7), (529, 7), (530, 7), (532, 7), (536, 7), (560, 7), (592, 7), (656, 7), (784, 7), (146, 6), (280, 6), (561, 6), (562, 6), (596, 6), (600, 6), (664, 6), (786, 6), (21, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_16 : Imp [] 16 10 :=
  imp_okE (e := (16,10)) (E := []) (Q := q_16) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_16, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_528
    · exact rect_17
    · exact rect_18
    · exact rect_20
    · exact rect_24
    · exact rect_48
    · exact rect_80
    · exact rect_144
    · exact rect_272
    · exact rect_49
    · exact rect_50
    · exact rect_84
    · exact rect_88
    · exact rect_152
    · exact rect_274
    · exact rect_529
    · exact rect_530
    · exact rect_532
    · exact rect_536
    · exact rect_560
    · exact rect_592
    · exact rect_656
    · exact rect_784
    · exact rect_146
    · exact rect_280
    · exact rect_561
    · exact rect_562
    · exact rect_596
    · exact rect_600
    · exact rect_664
    · exact rect_786
    · exact rect_21)
def q_128 : List (ℕ × ℕ) := [(640, 9), (129, 8), (130, 8), (132, 8), (144, 8), (648, 8), (137, 7), (152, 7), (641, 7), (642, 7), (644, 7), (656, 7), (192, 6), (384, 6), (133, 6), (134, 6), (146, 6), (672, 6), (649, 6), (650, 6), (652, 6), (664, 6), (131, 5), (148, 5), (704, 5), (896, 5), (165, 5), (166, 5), (177, 5), (178, 5), (197, 5), (201, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_128_0_0 : chk [] q_128 128 9 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_128_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_128_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_128 128 9 0 p.1 p.2 = false := by
  refine ⟨m_128_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_128_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_128_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_128_1_0 : chk [] q_128 128 9 1 23531630069408004113323447352310386466130072150059009324588298479 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_128_1_1 : chk [] q_128 128 9 1 2796442847731292561156059568607221613593701700078268488989445904 1 = false := by decide +kernel
def m_128_1 : List (ℕ × ℕ) := [(23531630069408004113323447352310386466130072150059009324588298479, 0), (2796442847731292561156059568607221613593701700078268488989445904, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_128_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_128 128 9 1 p.1 p.2 = false := by
  refine ⟨m_128_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_128_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_128_1_0
  · exact chk_128_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_128_2_0 : chk [] q_128 128 9 2 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_128_2 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_128_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_128 128 9 2 p.1 p.2 = false := by
  refine ⟨m_128_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_128_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_128_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_128_3_0 : chk [] q_128 128 9 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_128_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_128_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_128 128 9 3 p.1 p.2 = false := by
  refine ⟨m_128_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_128_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_128_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_128_4_0 : chk [] q_128 128 9 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_128_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_128_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_128 128 9 4 p.1 p.2 = false := by
  refine ⟨m_128_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_128_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_128_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_128_5_0 : chk [] q_128 128 9 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_128_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_128_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_128 128 9 5 p.1 p.2 = false := by
  refine ⟨m_128_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_128_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_128_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_128_6_0 : chk [] q_128 128 9 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_128_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_128_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_128 128 9 6 p.1 p.2 = false := by
  refine ⟨m_128_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_128_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_128_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_128_7_0 : chk [] q_128 128 9 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_128_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_128_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_128 128 9 7 p.1 p.2 = false := by
  refine ⟨m_128_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_128_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_128_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_128_8_0 : chk [] q_128 128 9 8 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_128_8 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_128_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_128 128 9 8 p.1 p.2 = false := by
  refine ⟨m_128_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_128_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_128_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_128_9_0 : chk [] q_128 128 9 9 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_128_9 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_128_9 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_128 128 9 9 p.1 p.2 = false := by
  refine ⟨m_128_9, by decide +kernel, ?_⟩
  intro p h
  simp only [m_128_9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_128_9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_128 : Imp [] 128 10 := by
  apply imp_of (Q := q_128) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_128, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_640
    · exact rect_129
    · exact rect_130
    · exact rect_132
    · exact rect_144
    · exact rect_648
    · exact rect_137
    · exact rect_152
    · exact rect_641
    · exact rect_642
    · exact rect_644
    · exact rect_656
    · exact rect_192
    · exact rect_384
    · exact rect_133
    · exact rect_134
    · exact rect_146
    · exact rect_672
    · exact rect_649
    · exact rect_650
    · exact rect_652
    · exact rect_664
    · exact rect_131
    · exact rect_148
    · exact rect_704
    · exact rect_896
    · exact rect_165
    · exact rect_166
    · exact rect_177
    · exact rect_178
    · exact rect_197
    · exact rect_201)
  right
  intro t ht
  interval_cases t
  · exact grade_128_0
  · exact grade_128_1
  · exact grade_128_2
  · exact grade_128_3
  · exact grade_128_4
  · exact grade_128_5
  · exact grade_128_6
  · exact grade_128_7
  · exact grade_128_8
  · exact grade_128_9
def q_256 : List (ℕ × ℕ) := [(768, 9), (257, 8), (260, 8), (264, 8), (272, 8), (770, 8), (262, 7), (274, 7), (769, 7), (772, 7), (776, 7), (784, 7), (288, 6), (384, 6), (261, 6), (265, 6), (280, 6), (832, 6), (771, 6), (774, 6), (778, 6), (786, 6), (268, 5), (273, 5), (800, 5), (896, 5), (293, 5), (294, 5), (325, 5), (329, 5), (340, 5), (344, 5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_0_0 : chk [] q_256 256 9 0 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_256_0 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 9 0 p.1 p.2 = false := by
  refine ⟨m_256_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_0 : chk [] q_256 256 9 1 1521375367129863555455922903560383820879321372953739565126005068 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_1_1 : chk [] q_256 256 9 1 24806697550009433119023584017357224258844452477183538248451739315 1 = false := by decide +kernel
def m_256_1 : List (ℕ × ℕ) := [(1521375367129863555455922903560383820879321372953739565126005068, 0), (24806697550009433119023584017357224258844452477183538248451739315, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 9 1 p.1 p.2 = false := by
  refine ⟨m_256_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact chk_256_1_0
  · exact chk_256_1_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_2_0 : chk [] q_256 256 9 2 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_256_2 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 9 2 p.1 p.2 = false := by
  refine ⟨m_256_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_3_0 : chk [] q_256 256 9 3 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_256_3 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 9 3 p.1 p.2 = false := by
  refine ⟨m_256_3, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_4_0 : chk [] q_256 256 9 4 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_256_4 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 9 4 p.1 p.2 = false := by
  refine ⟨m_256_4, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_5_0 : chk [] q_256 256 9 5 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_256_5 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 9 5 p.1 p.2 = false := by
  refine ⟨m_256_5, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_6_0 : chk [] q_256 256 9 6 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_256_6 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 9 6 p.1 p.2 = false := by
  refine ⟨m_256_6, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_7_0 : chk [] q_256 256 9 7 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_256_7 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 9 7 p.1 p.2 = false := by
  refine ⟨m_256_7, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_8_0 : chk [] q_256 256 9 8 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_256_8 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 9 8 p.1 p.2 = false := by
  refine ⟨m_256_8, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_256_9_0 : chk [] q_256 256 9 9 26328072917139296674479506920917608079723773850137277813577744383 1 = false := by decide +kernel
def m_256_9 : List (ℕ × ℕ) := [(26328072917139296674479506920917608079723773850137277813577744383, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_256_9 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_256 256 9 9 p.1 p.2 = false := by
  refine ⟨m_256_9, by decide +kernel, ?_⟩
  intro p h
  simp only [m_256_9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact chk_256_9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_256 : Imp [] 256 10 := by
  apply imp_of (Q := q_256) (Or.inl rfl) (by decide +kernel) (by decide) (by
    intro e he
    simp only [q_256, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_768
    · exact rect_257
    · exact rect_260
    · exact rect_264
    · exact rect_272
    · exact rect_770
    · exact rect_262
    · exact rect_274
    · exact rect_769
    · exact rect_772
    · exact rect_776
    · exact rect_784
    · exact rect_288
    · exact rect_384
    · exact rect_261
    · exact rect_265
    · exact rect_280
    · exact rect_832
    · exact rect_771
    · exact rect_774
    · exact rect_778
    · exact rect_786
    · exact rect_268
    · exact rect_273
    · exact rect_800
    · exact rect_896
    · exact rect_293
    · exact rect_294
    · exact rect_325
    · exact rect_329
    · exact rect_340
    · exact rect_344)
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
def q_32 : List (ℕ × ℕ) := [(33, 8), (34, 8), (40, 8), (48, 8), (544, 8), (37, 7), (38, 7), (41, 7), (42, 7), (49, 7), (50, 7), (545, 7), (546, 7), (552, 7), (560, 7), (288, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_32 : Imp [] 32 9 :=
  imp_okE (e := (32,9)) (E := []) (Q := q_32) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_32, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_33
    · exact rect_34
    · exact rect_40
    · exact rect_48
    · exact rect_544
    · exact rect_37
    · exact rect_38
    · exact rect_41
    · exact rect_42
    · exact rect_49
    · exact rect_50
    · exact rect_545
    · exact rect_546
    · exact rect_552
    · exact rect_560
    · exact rect_288)
def q_64 : List (ℕ × ℕ) := [(66, 8), (68, 8), (72, 8), (80, 8), (576, 8), (69, 7), (70, 7), (73, 7), (74, 7), (84, 7), (88, 7), (578, 7), (580, 7), (584, 7), (592, 7), (192, 6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rect_64 : Imp [] 64 9 :=
  imp_okE (e := (64,9)) (E := []) (Q := q_64) (Or.inl rfl) (by decide +kernel) (by
    intro e he
    simp only [q_64, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_66
    · exact rect_68
    · exact rect_72
    · exact rect_80
    · exact rect_576
    · exact rect_69
    · exact rect_70
    · exact rect_73
    · exact rect_74
    · exact rect_84
    · exact rect_88
    · exact rect_578
    · exact rect_580
    · exact rect_584
    · exact rect_592
    · exact rect_192)
def q_0 : List (ℕ × ℕ) := [(512, 11), (1, 10), (4, 10), (16, 10), (128, 10), (256, 10), (32, 9), (64, 9), (513, 9), (514, 9), (516, 9), (520, 9), (528, 9), (640, 9), (768, 9), (6, 8), (9, 8), (17, 8), (18, 8), (20, 8), (24, 8), (33, 8), (34, 8), (40, 8), (48, 8), (66, 8), (68, 8), (72, 8), (80, 8), (129, 8), (130, 8), (132, 8), (144, 8), (257, 8), (260, 8), (264, 8), (272, 8), (544, 8), (576, 8), (522, 8), (648, 8), (770, 8), (37, 7), (38, 7), (41, 7), (42, 7), (49, 7), (50, 7), (69, 7), (70, 7), (73, 7), (74, 7), (84, 7), (88, 7), (137, 7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_0_0 : chk [] q_0 0 11 0 1152921504606846976 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_0_1 : chk [] q_0 0 11 0 17983641915571354895923161163921126715337329473923746285183141019 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_0_2 : chk [] q_0 0 11 0 8344431001567941778556345756996481364386444375060610023787756388 0 = false := by decide +kernel
def m_0_0 : List (ℕ × ℕ) := [(1152921504606846976, 0), (17983641915571354895923161163921126715337329473923746285183141019, 1), (8344431001567941778556345756996481364386444375060610023787756388, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 0 p.1 p.2 = false := by
  refine ⟨m_0_0, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact chk_0_0_0
  · exact chk_0_0_1
  · exact chk_0_0_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_0 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_1 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_2 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_3 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_4 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_5 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_6 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_7 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_8 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_9 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0_10 : component q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_0 : chk [] q_0 0 11 1 23945242826029513411849172299223580994042798784118784 0 = false := by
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
lemma chk_0_1_1_0 : component q_0 0 11 1 20282409603651670423947251286016 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_1 : component q_0 0 11 1 20282409603651670423947251286016 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_2 : component q_0 0 11 1 20282409603651670423947251286016 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_3 : component q_0 0 11 1 20282409603651670423947251286016 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_4 : component q_0 0 11 1 20282409603651670423947251286016 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_5 : component q_0 0 11 1 20282409603651670423947251286016 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_6 : component q_0 0 11 1 20282409603651670423947251286016 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_7 : component q_0 0 11 1 20282409603651670423947251286016 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_8 : component q_0 0 11 1 20282409603651670423947251286016 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_9 : component q_0 0 11 1 20282409603651670423947251286016 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1_10 : component q_0 0 11 1 20282409603651670423947251286016 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_1 : chk [] q_0 0 11 1 20282409603651670423947251286016 0 = false := by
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
lemma chk_0_1_2_0 : component q_0 0 11 1 1152921504606846976 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_1 : component q_0 0 11 1 1152921504606846976 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_2 : component q_0 0 11 1 1152921504606846976 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_3 : component q_0 0 11 1 1152921504606846976 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_4 : component q_0 0 11 1 1152921504606846976 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_5 : component q_0 0 11 1 1152921504606846976 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_6 : component q_0 0 11 1 1152921504606846976 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_7 : component q_0 0 11 1 1152921504606846976 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_8 : component q_0 0 11 1 1152921504606846976 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_9 : component q_0 0 11 1 1152921504606846976 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2_10 : component q_0 0 11 1 1152921504606846976 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_2 : chk [] q_0 0 11 1 1152921504606846976 0 = false := by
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
lemma chk_0_1_3_0 : component q_0 0 11 1 340282366920938463463374607431768211456 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_1 : component q_0 0 11 1 340282366920938463463374607431768211456 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_2 : component q_0 0 11 1 340282366920938463463374607431768211456 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_3 : component q_0 0 11 1 340282366920938463463374607431768211456 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_4 : component q_0 0 11 1 340282366920938463463374607431768211456 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_5 : component q_0 0 11 1 340282366920938463463374607431768211456 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_6 : component q_0 0 11 1 340282366920938463463374607431768211456 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_7 : component q_0 0 11 1 340282366920938463463374607431768211456 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_8 : component q_0 0 11 1 340282366920938463463374607431768211456 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_9 : component q_0 0 11 1 340282366920938463463374607431768211456 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3_10 : component q_0 0 11 1 340282366920938463463374607431768211456 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_3 : chk [] q_0 0 11 1 340282366920938463463374607431768211456 0 = false := by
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
lemma chk_0_1_4_0 : component q_0 0 11 1 67108864 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_1 : component q_0 0 11 1 67108864 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_2 : component q_0 0 11 1 67108864 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_3 : component q_0 0 11 1 67108864 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_4 : component q_0 0 11 1 67108864 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_5 : component q_0 0 11 1 67108864 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_6 : component q_0 0 11 1 67108864 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_7 : component q_0 0 11 1 67108864 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_8 : component q_0 0 11 1 67108864 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_9 : component q_0 0 11 1 67108864 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4_10 : component q_0 0 11 1 67108864 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_4 : chk [] q_0 0 11 1 67108864 0 = false := by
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
lemma chk_0_1_5_0 : component q_0 0 11 1 16384 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_1 : component q_0 0 11 1 16384 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_2 : component q_0 0 11 1 16384 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_3 : component q_0 0 11 1 16384 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_4 : component q_0 0 11 1 16384 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_5 : component q_0 0 11 1 16384 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_6 : component q_0 0 11 1 16384 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_7 : component q_0 0 11 1 16384 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_8 : component q_0 0 11 1 16384 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_9 : component q_0 0 11 1 16384 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5_10 : component q_0 0 11 1 16384 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_5 : chk [] q_0 0 11 1 16384 0 = false := by
  apply components (n := 11) (by decide)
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
  · exact chk_0_1_5_8
  · exact chk_0_1_5_9
  · exact chk_0_1_5_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_0 : component q_0 0 11 1 83076749736557242056487941267521536 0 11 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_1 : component q_0 0 11 1 83076749736557242056487941267521536 0 11 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_2 : component q_0 0 11 1 83076749736557242056487941267521536 0 11 2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_3 : component q_0 0 11 1 83076749736557242056487941267521536 0 11 3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_4 : component q_0 0 11 1 83076749736557242056487941267521536 0 11 4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_5 : component q_0 0 11 1 83076749736557242056487941267521536 0 11 5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_6 : component q_0 0 11 1 83076749736557242056487941267521536 0 11 6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_7 : component q_0 0 11 1 83076749736557242056487941267521536 0 11 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_8 : component q_0 0 11 1 83076749736557242056487941267521536 0 11 8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_9 : component q_0 0 11 1 83076749736557242056487941267521536 0 11 9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6_10 : component q_0 0 11 1 83076749736557242056487941267521536 0 11 10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_6 : chk [] q_0 0 11 1 83076749736557242056487941267521536 0 = false := by
  apply components (n := 11) (by decide)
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
  · exact chk_0_1_6_8
  · exact chk_0_1_6_9
  · exact chk_0_1_6_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_7 : chk [] q_0 0 11 1 4 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_8 : chk [] q_0 0 11 1 73786976294838206464 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_9 : chk [] q_0 0 11 1 6129982163463555433433388108601236734474956488734408704 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_10 : chk [] q_0 0 11 1 19807040628566084398385987584 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_11 : chk [] q_0 0 11 1 1496577676626844588240573268701473812127674924007424 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_12 : chk [] q_0 0 11 1 65536 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_13 : chk [] q_0 0 11 1 85070591730234615865843651857942052864 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_14 : chk [] q_0 0 11 1 268435456 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_15 : chk [] q_0 0 11 1 1 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_16 : chk [] q_0 0 11 1 6427752177035961102167848369364650410088811975131171341205504 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_17 : chk [] q_0 0 11 1 5192296858534827628530496329220096 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_18 : chk [] q_0 0 11 1 5846006549323611672814739330865132078623730171904 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_19 : chk [] q_0 0 11 1 1675443881235449331882976717393798162337796888196003274822920850 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_20 : chk [] q_0 0 11 1 11017244971984415259750347771644394339368564042215741515632509024 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_21 : chk [] q_0 0 11 1 13628956305586966290342611553742784213709383747415976733906572552 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_1_22 : chk [] q_0 0 11 1 1428641489280868045004631951841535658976870400 0 = false := by decide +kernel
def m_0_1 : List (ℕ × ℕ) := [(23945242826029513411849172299223580994042798784118784, 0), (20282409603651670423947251286016, 0), (1152921504606846976, 0), (340282366920938463463374607431768211456, 0), (67108864, 0), (16384, 0), (83076749736557242056487941267521536, 0), (4, 0), (73786976294838206464, 0), (6129982163463555433433388108601236734474956488734408704, 0), (19807040628566084398385987584, 0), (1496577676626844588240573268701473812127674924007424, 0), (65536, 0), (85070591730234615865843651857942052864, 0), (268435456, 0), (1, 0), (6427752177035961102167848369364650410088811975131171341205504, 0), (5192296858534827628530496329220096, 0), (5846006549323611672814739330865132078623730171904, 0), (1675443881235449331882976717393798162337796888196003274822920850, 0), (11017244971984415259750347771644394339368564042215741515632509024, 1), (13628956305586966290342611553742784213709383747415976733906572552, 0), (1428641489280868045004631951841535658976870400, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 1 p.1 p.2 = false := by
  refine ⟨m_0_1, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_0 : chk [] q_0 0 11 2 23945256563332111943633447611808025644166957741670944 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_1 : chk [] q_0 0 11 2 4936941694254601309259946923750347418199792973443894664772978704 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_2 : chk [] q_0 0 11 2 20778678776783646803542643247516805085646529870517731739260493826 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_3 : chk [] q_0 0 11 2 528885187951969260418305347690232842051731722827400590613693768 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_4 : chk [] q_0 0 11 2 5846006549323611672814739330940071976423175225345 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_5 : chk [] q_0 0 11 2 6427758307018124565723366873344489245941412293739518017671168 0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_2_6 : chk [] q_0 0 11 2 77139499818110074123006599531571982228638905338367919996010628 0 = false := by decide +kernel
def m_0_2 : List (ℕ × ℕ) := [(23945256563332111943633447611808025644166957741670944, 0), (4936941694254601309259946923750347418199792973443894664772978704, 0), (20778678776783646803542643247516805085646529870517731739260493826, 0), (528885187951969260418305347690232842051731722827400590613693768, 1), (5846006549323611672814739330940071976423175225345, 0), (6427758307018124565723366873344489245941412293739518017671168, 0), (77139499818110074123006599531571982228638905338367919996010628, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma grade_0_2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_0 0 11 2 p.1 p.2 = false := by
  refine ⟨m_0_2, by decide +kernel, ?_⟩
  intro p h
  simp only [m_0_2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk_0_2_0
  · exact chk_0_2_1
  · exact chk_0_2_2
  · exact chk_0_2_3
  · exact chk_0_2_4
  · exact chk_0_2_5
  · exact chk_0_2_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_0 : chk [] q_0 0 11 3 3151716592689628380796398349436773173093935334632580328742599452 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chk_0_3_1 : chk [] q_0 0 11 3 23176356324449668293683108571480834906629838515504697484835144931 0 = false := by decide +kernel
def m_0_3 : List (ℕ × ℕ) := [(3151716592689628380796398349436773173093935334632580328742599452, 1), (23176356324449668293683108571480834906629838515504697484835144931, 0)]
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
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rect_512
    · exact rect_1
    · exact rect_4
    · exact rect_16
    · exact rect_128
    · exact rect_256
    · exact rect_32
    · exact rect_64
    · exact rect_513
    · exact rect_514
    · exact rect_516
    · exact rect_520
    · exact rect_528
    · exact rect_640
    · exact rect_768
    · exact rect_6
    · exact rect_9
    · exact rect_17
    · exact rect_18
    · exact rect_20
    · exact rect_24
    · exact rect_33
    · exact rect_34
    · exact rect_40
    · exact rect_48
    · exact rect_66
    · exact rect_68
    · exact rect_72
    · exact rect_80
    · exact rect_129
    · exact rect_130
    · exact rect_132
    · exact rect_144
    · exact rect_257
    · exact rect_260
    · exact rect_264
    · exact rect_272
    · exact rect_544
    · exact rect_576
    · exact rect_522
    · exact rect_648
    · exact rect_770
    · exact rect_37
    · exact rect_38
    · exact rect_41
    · exact rect_42
    · exact rect_49
    · exact rect_50
    · exact rect_69
    · exact rect_70
    · exact rect_73
    · exact rect_74
    · exact rect_84
    · exact rect_88
    · exact rect_137)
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
  ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.or, [3, 18]⟩, ⟨GateOp.and, [15, 19]⟩, ⟨GateOp.or, [13, 20]⟩], 21⟩

theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12952806 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel


lemma lower (D : PEqualNP.CircuitLowerBounds.Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo D) (right : PEqualNP.Represents.Represents answer D) : 12 ≤ D.size := by
  by_contra! h
  exact rect_0 D.size h (onRows D fan right)
end PEqualNP.Outside.V_meta_123783__k12_aux

theorem PEqualNP.Outside.V_meta_123783__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12952806 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12952806 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_123783__k12_aux.upper, fun C hF _ h => PEqualNP.Outside.V_meta_123783__k12_aux.lower C hF h⟩
