import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123739__k12

namespace SignedCore
variable {R : ℕ → ℕ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Al (R : ℕ → ℕ) (_ : Bool) (a b : ℕ) : Prop := R a = 0 ∨ R b = 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := Or.symm h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Z0 : ℕ → ℕ := fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := Or.inl rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gkey (ra rb : ℕ) (d : Bool) : ℕ :=
  bif Nat.ble ra rb then ra * 32 + rb * 2 + (bif d then 1 else 0)
  else rb * 32 + ra * 2 + (bif d then 1 else 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
inductive LiveL (R : ℕ → ℕ) (lb : ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : LiveL R lb m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : LiveL R lb m T k t (insert (a ^^^ m) U) →
      LiveL R lb m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → (R a = 0 ∨ R b = 0 ∨ lb ≤ gkey (R a) (R b) d) →
      LiveL R lb m T k t (insert (op d a b) U) → LiveL R lb m T (k + 1) t (insert a (insert b U))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LiveL.rel {R : ℕ → ℕ} {lb lb' m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) (hle : lb' ≤ lb) :
    LiveL R lb' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hal.imp id (Or.imp id fun hh => le_trans hle hh)) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LiveL.toZ0 {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LiveL.ofZ0 {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live Z0 m T k t S) : LiveL R 0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (Or.inr (Or.inr (Nat.zero_le _))) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LiveL.ofR {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : LiveL R lb m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hal.imp id Or.inl) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Dom (T a b : ℕ) : Prop := ∀ i, (T.testBit i = true → a.testBit i = true → b.testBit i = true) ∧
    (T.testBit i = false → b.testBit i = true → a.testBit i = true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Dom.refl (T a : ℕ) : Dom T a a := fun _ => ⟨fun _ h => h,fun _ h => h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Dom.eq_target {T b : ℕ} (h : Dom T T b) : b = T := by
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨hp,hn⟩ := h i
  cases ht : T.testBit i
  · cases hb : b.testBit i
    · rfl
    · exact Bool.noConfusion (ht.symm.trans (hn ht hb))
  · exact hp ht ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Dom.op {T a b c e : ℕ} (ha : Dom T a c) (hb : Dom T b e) (d : Bool) :
    Dom T (op d a b) (op d c e) := by
  intro i
  obtain ⟨hp,hn⟩ := ha i
  obtain ⟨hq,hr⟩ := hb i
  rw [op_bit,op_bit]
  cases d <;> cases ht : T.testBit i <;> cases ea : a.testBit i <;>
    cases eb : b.testBit i <;> cases ec : c.testBit i <;> cases ee : e.testBit i <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Live.zero_dom {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (live : Live R m T k t S) :
    t = 0 → ∀ S' : Set ℕ, (∀ a ∈ S, ∃ b ∈ S', Dom T a b) → Sol Z0 m T k S' := by
  induction live with
  | stop =>
    intro _ S' cover
    obtain ⟨v,hv,good⟩ := cover T (by simp)
    exact .done (good.eq_target ▸ hv)
  | un _ _ =>
    intro ht
    omega
  | @bi k t d a b U _ _ _ ih =>
    intro ht stock cover
    obtain ⟨c,hc,ac⟩ := cover a (by simp)
    obtain ⟨e,he,be⟩ := cover b (by simp)
    refine Sol.bi (d := d) hc he (al0 d c e) (ih ht _ ?_)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨op d c e,Or.inl rfl,ac.op be d⟩
    · obtain ⟨y,hy,dom⟩ := cover x (by simp [hx])
      exact ⟨y,Or.inr hy,dom⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Bi.undominated_after_last_not {R : ℕ → ℕ} {m T a b k : ℕ} {d : Bool} {S S' : Finset ℕ}
    (step : Bi R d a b S S') (live : Live R m T k 0 S')
    (least : ∀ q < k+1, ¬ Sol Z0 m T q (C m S)) :
    ∀ y ∈ C m S, ¬ Dom T (op d a b) y := by
  intro y hy hD
  apply least k (by omega)
  apply live.zero_dom rfl
  intro x hx
  rcases Finset.mem_insert.mp (step.sub.2.2 hx) with rfl | hx
  · exact ⟨y,hy,hD⟩
  · exact ⟨x,Or.inl hx,Dom.refl T x⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Un.undominated_last_not {m T a k : ℕ} {R : ℕ → ℕ} {S S' : Finset ℕ}
    (step : Un m a S S') (live : Live R m T k 0 S')
    (least : ∀ q < k+1, ¬ Sol Z0 m T q (C m S)) :
    ∀ y ∈ C m S, ¬ Dom T (a ^^^ m) y := by
  intro y hy hD
  apply least k (by omega)
  apply live.zero_dom rfl
  intro x hx
  rcases Finset.mem_insert.mp (step.sub.2 hx) with rfl | hx
  · exact ⟨y,hy,hD⟩
  · exact ⟨x,Or.inl hx,Dom.refl T x⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Cm where
  a : List Nat
  b : List Nat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def NN : Nat := 334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def AA : Nat := 0x1ffdffdffdffdffdffdffdffdffdffdffdffdffdffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def HX : Nat := 0x200040008001000200040008001000200040008000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def HY : Nat := 0x200200200200200200200200200200200200200200000000000000000000000000000000000000000000
noncomputable section core
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oldMid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dominatesB (T a b : ℕ) : Bool :=
  Nat.beq ((a ^^^ b) &&& (a ^^^ T)) (a ^^^ b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def blocked (m a : ℕ) (v : List W) : Bool :=
  let T := AA &&& m
  dominatesB T a 0 || dominatesB T a m || v.any (fun w => dominatesB T a w.s)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dominatesB_sound {T a b : ℕ} (h : dominatesB T a b = true) : Dom T a b := by
  intro i
  have hh := congrArg (fun n : ℕ => n.testBit i) (Nat.eq_of_beq_eq_true h)
  simp only [Nat.testBit_and,Nat.testBit_xor] at hh
  cases ht : T.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mid (d : Bool) (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  bif (!d && blocked m s v) then false else oldMid f m g e n z v a c da dc s x y

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq da 0 || Nat.beq dc 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid d f m g e (Nat.pred n) z v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mixedSign (d : Bool) (l o : Nat) (ws : List W) : Bool :=
  d && ws.any (fun w =>
    let u := sp d l w.s &&& o
    let p := u &&& w.s
    !Nat.beq p 0 && !Nat.beq p u)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawTst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (mixedSign d l (wst d l v) v || rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def feasible (d : Bool) (l e : Nat) (v : List W) : Bool :=
  Nat.ble v.length e && Nat.beq (cov d l v) l
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  Bool.rec false (rawTst d l e v F) (feasible d l e v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun k t _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nodeO (lb : Nat) (f : Nat → Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f0 (h nl))) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f1 (h nl))) xs) (go (pairO lb (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (fun nl => mid d (f nl) m g e (Nat.pred n) z v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun k t _ _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t lb z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
end core
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def segsX : List (ℕ × ℕ) := [(0, 15), (15, 30), (30, 45), (45, 60), (60, 75), (75, 90), (90, 105), (105, 120), (120, 135), (135, 150), (150, 165)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def segsY : List (ℕ × ℕ) := [(165, 177), (177, 189), (189, 201), (201, 213), (213, 225), (225, 237), (237, 249), (249, 261), (261, 273), (273, 285), (285, 297), (297, 309), (309, 321), (321, 333)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  target : T = AA &&& m
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid d f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
      have h3 : (Nat.beq da 0 || Nat.beq dc 0) = true := by
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodeO_eq (lb : ℕ) (f : ℕ → ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeO lb f d l m g e n z v go = go (pairO lb (fun nl => modeF n e (mid d (f nl) m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold nodeO modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mid_false {orientation : Bool} {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (pass : (!orientation && blocked m (opW d' a c).s v) = false)
    (h : mid orientation f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid,pass,Bool.cond_false,oldMid,st_eq,ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
omit X in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mixedSign_ok {P : List Nat} {l m g T t k k' z : Nat} {v : List W} {S : Finset Nat}
    {rank : Nat → Nat} (X : Ctx P l m g T) (hr : StOk P T l k z v S)
    (hm : Min rank m T k' t S) (hk : k' ≤ k) (ht : v.length + t = k + 1) :
    mixedSign (pos' t) l (wst (pos' t) l v) v = false := by
  cases hd : pos' t with
  | false => simp [mixedSign]
  | true =>
    by_contra bad
    rw [Bool.not_eq_false] at bad
    simp only [mixedSign, Bool.true_and, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at bad
    obtain ⟨w,hw,hasUp,hasDown⟩ := bad
    let u := sp true l w.s &&& wst true l v
    change Nat.beq (u &&& w.s) 0 = false at hasUp
    change Nat.beq (u &&& w.s) u = false at hasDown
    have pos : u &&& w.s ≠ 0 := fun h => by simp [h] at hasUp
    have neg : u &&& w.s ≠ u := fun h => by simp [h] at hasDown
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero pos
    obtain ⟨j, hj⟩ := Nat.exists_testBit_ne_of_ne neg
    rw [Nat.testBit_and,Bool.and_eq_true] at hi
    rw [Nat.testBit_and] at hj
    have ju : u.testBit j = true := by cases e : u.testBit j <;> simp_all
    have js : w.s.testBit j = false := by cases e : w.s.testBit j <;> simp_all
    have wu := uq_of hr.rep hw hi.1
    have wv := uq_of hr.rep hw ju
    have card := hm.size
    have hc := hr.rep.card
    have equal := polar hm.1 hm.2 (by omega) (X.lg i wu.1).1 (X.lg j wv.1).1
      (hr.rep.mem.mpr ⟨w,hw,rfl⟩) wu.2 wv.2
    rw [hi.2,js] at equal
    contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif mixedSign (pos' t) l (wst (pos' t) l v) v || rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    simp only [tst, feasible_of_live X hs hm hk]
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (mixedSign (pos' t) l (wst (pos' t) l v) v || rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    have hpol := mixedSign_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hpol, hr]; rfl, Or.inl rfl⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gate_sound_core {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : modeF n e (mid d f m g e (Nat.pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have pass : (!(pos' t) && blocked m (opW d' a c).s v) = false := by
    cases t with
    | succ t => simp [pos']
    | zero =>
      simp only [pos',Nat.lt_irrefl,decide_false,Bool.not_false,Bool.true_and]
      apply Bool.eq_false_iff.mpr
      intro bad
      simp only [blocked,Bool.or_eq_true,List.any_eq_true] at bad
      have avoid := hb.undominated_after_last_not hl hm.2
      rw [X.target] at avoid
      rw [opW_s] at bad
      rcases bad with (h0|h1)|⟨w,hw,hw'⟩
      · exact avoid 0 (by simp [C]) (dominatesB_sound h0)
      · exact avoid m (by simp [C]) (dominatesB_sound h1)
      · exact avoid w.s (Or.inl (hs.rep.mem.2 ⟨w,hw,rfl⟩)) (dominatesB_sound hw')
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
    have hmid := mid_false pass (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false pass (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false pass (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false pass (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : SignedCore.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (SignedCore.X → SignedCore.X → Bool) → List SignedCore.X → Bool}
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodeO_bi {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (SignedCore.X → SignedCore.X → Bool) → List SignedCore.X → Bool}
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
        have : a.s = c.s := congrArg SignedCore.X.s e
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb' m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (SignedCore.X → SignedCore.X → Bool) → List SignedCore.X → Bool,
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg SignedCore.X.s e))
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def allRaw : List ℕ := [0x7ff7ff7ff000e001c0038007000e001c0038007000e001c003800c00c00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000000000000000003fff7ffe, 0x7ff7ff7ff000000000007000e001c0038007000e001c0038007000e001c003003003003003003003003003003003003003003000000000000000000000000000fffdfff80000000, 0x7ff7ff0000000000000000000180030006000c00180030006000c00180030006001c01c01c01c01c01c01c01c01c01c01c01c01c01c0000000000000001fffbfff7ffe000000000000000, 0x7ff7ff7ff7ff0000000000000000000000001e003c007800f001e003c007800f001e003c00780020020020020020020020020020020020020020020000000000000fffc00000000000000000000000000, 0x7ff7ff0000000000000000000000000000000000006000c00180030006000c00180030006000c0018001c01c01c01c01c01c01c01c01c01c01c01c01c01c01fffbfff7ffe000000000000000000000000000000, 0x7ff0000000000007ff00000000002100420084010802100420084010802100420084044444444444444444444444444444444444444444400000007ffe000000000007ffe000000000007ffe, 0x7ff0000000000000000000000007ff0402080410082010402080410082010402080410088908908908908908908908908908908908908908900003fff000000000003fff00000001fff80000000, 0x7ff0007ff00000000000000000000000000000028005000a00140028005000a00140028005000a000128128128128128128128128128128128128128128000000000000001fff80000000fffc0003fff0000, 0x7ff0007ff0000007ff00000a40148029005200a40148029005200a401480291201201201201201201201201201201201201201201fff80000000fffc00000000000000000000000000, 0x7ff0007ff0000000007ff0007ff0000007ff0000005148a29145228a45148a29145228a45148a291452000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
end SignedCore

namespace Eight
open SignedCore
variable {R : ℕ → ℕ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawP : List Nat := [0x7ff7ff7ff000e001c0038007000e001c0038007000e001c003800c00c00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000000000000000003fff7ffe, 0x7ff7ff7ff000000000007000e001c0038007000e001c0038007000e001c003003003003003003003003003003003003003003000000000000000000000000000fffdfff80000000, 0, 0x7ff7ff7ff7ff0000000000000000000000001e003c007800f001e003c007800f001e003c00780020020020020020020020020020020020020020020000000000000fffc00000000000000000000000000, 0x7ff7ff0000000000000000000000000000000000006000c00180030006000c00180030006000c0018001c01c01c01c01c01c01c01c01c01c01c01c01c01c01fffbfff7ffe000000000000000000000000000000, 0x7ff0000000000007ff00000000002100420084010802100420084010802100420084044444444444444444444444444444444444444444400000007ffe000000000007ffe000000000007ffe, 0x7ff0000000000000000000000007ff0402080410082010402080410082010402080410088908908908908908908908908908908908908908900003fff000000000003fff00000001fff80000000, 0x7ff0007ff00000000000000000000000000000028005000a00140028005000a00140028005000a000128128128128128128128128128128128128128128000000000000001fff80000000fffc0003fff0000, 0x7ff0007ff0000007ff00000a40148029005200a40148029005200a401480291201201201201201201201201201201201201201201fff80000000fffc00000000000000000000000000, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def six : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawG : List ℕ := rawL six
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def FPM : ℕ := 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def FULL : ℕ := 2 ^ NN - 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def TG : ℕ := AA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def kz (Z : ℕ) : ℕ := (List.range 10).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (allRaw.getD i 0) (Nat.shiftRight (allRaw.getD i 0) NN)) FULL) else x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rIdxAux (P : List ℕ) (m s k : ℕ) : ℕ := match P with
  | [] => 0
  | w :: ws => bif Nat.beq (Nat.land w m) s then k else rIdxAux ws m s (k + 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rIdx (m s : ℕ) : ℕ := rIdxAux rawP m s 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdxAux_mem (P : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, rIdxAux P m s k ≠ 0 → ∃ w ∈ P, w &&& m = s := by
  induction P with
  | nil => intro k h; simp [rIdxAux] at h
  | cons w ws ih =>
    intro k h
    unfold rIdxAux at h
    cases c1 : Nat.beq (Nat.land w m) s <;> simp only [c1, Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨w', hw', he⟩ := ih h; exact ⟨w', by simp [hw'], he⟩
    · exact ⟨w, by simp, Nat.eq_of_beq_eq_true c1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_le (m s : ℕ) : rIdx m s ≤ 10 := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = 10 := rfl
    change rIdx m s < 1 + rawP.length at h; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_inj (m x y : ℕ) (hx : rIdx m x ≠ 0) (he : rIdx m x = rIdx m y) : x = y :=
  rIdxAux_inj rawP m (by omega) hx he
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_iff (m s : ℕ) : rIdx m s ≠ 0 ↔ ∃ w ∈ rawP, w &&& m = s :=
  ⟨rIdxAux_mem rawP m s, rIdxAux_pos rawP m s (by omega)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_R (m : ℕ) : RR (rIdx m) := by
  intro d a b ha hb h; rcases h with h | h; exact ha h; exact hb h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mkW (P : List ℕ) (m s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), rIdx m s⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P m (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun c h => Bool.rec false (h []) (Nat.beq c l))
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def MM : ℕ := 214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mFullSlow (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mergeResidues (M : List (Nat × Nat)) : Nat := M.foldr (fun p s => p.1 ||| s) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def coveredResidues (M : List (Nat × Nat)) : Bool :=
  Nat.beq (mergeResidues M &&& (2 ^ MM - 1)) (2 ^ MM - 1) && M.any (fun p => Nat.beq p.2 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb_of_lt (H r : Nat) (hr : r < MM) : hb H r = H.testBit r := by
  change Nat.beq ((H >>> (r % MM)) &&& 1) 1 = H.testBit r
  rw [Nat.mod_eq_of_lt hr]
  rw [Nat.and_comm, Nat.one_and_eq_mod_two, ← Nat.decide_shiftRight_mod_two_eq_one]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem merge_bit (M : List (Nat × Nat)) (r : Nat) :
    (mergeResidues M).testBit r = M.any (fun p => p.1.testBit r) := by
  induction M with
  | nil => simp [mergeResidues]
  | cons p ps ih =>
    change (p.1 ||| mergeResidues ps).testBit r = _
    rw [Nat.testBit_or,ih,List.any_cons]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered_has_all {M : List (Nat × Nat)} (h : coveredResidues M = true) :
    mFullSlow M = true := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr ?_, h2⟩
  intro r hr
  have lt := List.mem_range.mp hr
  have bit := congrArg (fun v : Nat => v.testBit r) (Nat.eq_of_beq_eq_true h1)
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true lt,Bool.and_true] at bit
  rw [merge_bit] at bit
  obtain ⟨p,hp,hit⟩ := List.any_eq_true.mp bit
  exact List.any_eq_true.mpr ⟨p,hp,by rw [hb_of_lt _ _ lt]; exact hit⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev mFull := coveredResidues
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  have hM := covered_has_all hM
  simp only [mFullSlow, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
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
    have : Std.Symm (fun a b : SignedCore.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg SignedCore.X.s e)) hpb
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_WZ (Z : ℕ) : {x | rIdx (mz Z) x ≠ 0} = WZ [] Z := by
  ext x; simp only [Set.mem_setOf_eq, rIdx_iff, WZ, rawL, List.map_nil, List.append_nil]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
    refine ⟨rfl,fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def FF : ℕ := 2 ^ MM - 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 16 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma apI {A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp [] e.1 e.2) (hb : ∀ e ∈ B, Imp [] e.1 e.2) : ∀ e ∈ A ++ B, Imp [] e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def okS (T : List (ℕ × ℕ)) (Z K : ℕ) (p : ℕ × ℕ × ℕ) : Bool := !chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def selT (M : List (ℕ × ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) := (M.filter (fun p => Nat.beq p.1 t)).map Prod.snd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool := pOk Z (pr T Z) && Nat.ble L 16 && (List.range L).all (fun t => mFull (selT M t))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_run {T : List (ℕ × ℕ)} {Z L : ℕ} (M : List (ℕ × ℕ × ℕ)) (hT : ∀ e ∈ T, Imp [] e.1 e.2) (hp : okP T Z L M = true) (h : M.all (okS T Z (L - 1)) = true) : Imp [] Z L := by
  simp only [okP, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hp
  refine imp_of (Or.inl rfl) hp.1.1 (Nat.le_of_ble_eq_true hp.1.2) (fun e he => hT e (List.mem_of_mem_filter he)) (Or.inr fun t ht => ⟨selT M t, hp.2 t ht, fun p hq => ?_⟩)
  simp only [selT, List.mem_map, List.mem_filter] at hq
  obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hq
  have h1 := List.all_eq_true.1 h q hq1
  have h2 : q.1 = t := Nat.eq_of_beq_eq_true hq2
  simp only [okS, Bool.not_eq_true'] at h1
  rw [← h2]; exact h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma appS {T : List (ℕ × ℕ)} {Z K : ℕ} {A B : List (ℕ × ℕ × ℕ)} (ha : A.all (okS T Z K) = true) (hb : B.all (okS T Z K) = true) : (A ++ B).all (okS T Z K) = true := by
  rw [List.all_append, ha, hb]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma one1 {Z L : ℕ} (h : Imp [] Z L) : ∀ e ∈ [(Z, L)], Imp [] e.1 e.2 := fun e he => by
  simp only [List.mem_singleton] at he; subst he; exact h
end Eight

namespace Nine
open SignedCore
variable {R : ℕ → ℕ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawP : List Nat := [0x7ff7ff7ff000e001c0038007000e001c0038007000e001c003800c00c00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000000000000000003fff7ffe, 0x7ff7ff7ff000000000007000e001c0038007000e001c0038007000e001c003003003003003003003003003003003003003003000000000000000000000000000fffdfff80000000, 0x7ff7ff0000000000000000000180030006000c00180030006000c00180030006001c01c01c01c01c01c01c01c01c01c01c01c01c01c0000000000000001fffbfff7ffe000000000000000, 0x7ff7ff7ff7ff0000000000000000000000001e003c007800f001e003c007800f001e003c00780020020020020020020020020020020020020020020000000000000fffc00000000000000000000000000, 0x7ff7ff0000000000000000000000000000000000006000c00180030006000c00180030006000c0018001c01c01c01c01c01c01c01c01c01c01c01c01c01c01fffbfff7ffe000000000000000000000000000000, 0x7ff0000000000007ff00000000002100420084010802100420084010802100420084044444444444444444444444444444444444444444400000007ffe000000000007ffe000000000007ffe, 0x7ff0000000000000000000000007ff0402080410082010402080410082010402080410088908908908908908908908908908908908908908900003fff000000000003fff00000001fff80000000, 0x7ff0007ff00000000000000000000000000000028005000a00140028005000a00140028005000a000128128128128128128128128128128128128128128000000000000001fff80000000fffc0003fff0000, 0x7ff0007ff0000007ff00000a40148029005200a40148029005200a401480291201201201201201201201201201201201201201201fff80000000fffc00000000000000000000000000, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def six : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawG : List ℕ := rawL six
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def FPM : ℕ := 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def FULL : ℕ := 2 ^ NN - 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def TG : ℕ := AA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def kz (Z : ℕ) : ℕ := (List.range 10).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (allRaw.getD i 0) (Nat.shiftRight (allRaw.getD i 0) NN)) FULL) else x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rIdxAux (P : List ℕ) (m s k : ℕ) : ℕ := match P with
  | [] => 0
  | w :: ws => bif Nat.beq (Nat.land w m) s then k else rIdxAux ws m s (k + 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rIdx (m s : ℕ) : ℕ := rIdxAux rawP m s 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdxAux_mem (P : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, rIdxAux P m s k ≠ 0 → ∃ w ∈ P, w &&& m = s := by
  induction P with
  | nil => intro k h; simp [rIdxAux] at h
  | cons w ws ih =>
    intro k h
    unfold rIdxAux at h
    cases c1 : Nat.beq (Nat.land w m) s <;> simp only [c1, Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨w', hw', he⟩ := ih h; exact ⟨w', by simp [hw'], he⟩
    · exact ⟨w, by simp, Nat.eq_of_beq_eq_true c1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_le (m s : ℕ) : rIdx m s ≤ 10 := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = 10 := rfl
    change rIdx m s < 1 + rawP.length at h; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_inj (m x y : ℕ) (hx : rIdx m x ≠ 0) (he : rIdx m x = rIdx m y) : x = y :=
  rIdxAux_inj rawP m (by omega) hx he
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_iff (m s : ℕ) : rIdx m s ≠ 0 ↔ ∃ w ∈ rawP, w &&& m = s :=
  ⟨rIdxAux_mem rawP m s, rIdxAux_pos rawP m s (by omega)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_R (m : ℕ) : RR (rIdx m) := by
  intro d a b ha hb h; rcases h with h | h; exact ha h; exact hb h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mkW (P : List ℕ) (m s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), rIdx m s⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P m (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun c h => Bool.rec false (h []) (Nat.beq c l))
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def MM : ℕ := 214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mFullSlow (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mergeResidues (M : List (Nat × Nat)) : Nat := M.foldr (fun p s => p.1 ||| s) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def coveredResidues (M : List (Nat × Nat)) : Bool :=
  Nat.beq (mergeResidues M &&& (2 ^ MM - 1)) (2 ^ MM - 1) && M.any (fun p => Nat.beq p.2 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb_of_lt (H r : Nat) (hr : r < MM) : hb H r = H.testBit r := by
  change Nat.beq ((H >>> (r % MM)) &&& 1) 1 = H.testBit r
  rw [Nat.mod_eq_of_lt hr]
  rw [Nat.and_comm, Nat.one_and_eq_mod_two, ← Nat.decide_shiftRight_mod_two_eq_one]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem merge_bit (M : List (Nat × Nat)) (r : Nat) :
    (mergeResidues M).testBit r = M.any (fun p => p.1.testBit r) := by
  induction M with
  | nil => simp [mergeResidues]
  | cons p ps ih =>
    change (p.1 ||| mergeResidues ps).testBit r = _
    rw [Nat.testBit_or,ih,List.any_cons]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered_has_all {M : List (Nat × Nat)} (h : coveredResidues M = true) :
    mFullSlow M = true := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr ?_, h2⟩
  intro r hr
  have lt := List.mem_range.mp hr
  have bit := congrArg (fun v : Nat => v.testBit r) (Nat.eq_of_beq_eq_true h1)
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true lt,Bool.and_true] at bit
  rw [merge_bit] at bit
  obtain ⟨p,hp,hit⟩ := List.any_eq_true.mp bit
  exact List.any_eq_true.mpr ⟨p,hp,by rw [hb_of_lt _ _ lt]; exact hit⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev mFull := coveredResidues
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  have hM := covered_has_all hM
  simp only [mFullSlow, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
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
    have : Std.Symm (fun a b : SignedCore.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg SignedCore.X.s e)) hpb
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_WZ (Z : ℕ) : {x | rIdx (mz Z) x ≠ 0} = WZ [] Z := by
  ext x; simp only [Set.mem_setOf_eq, rIdx_iff, WZ, rawL, List.map_nil, List.append_nil]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
    refine ⟨rfl,fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def FF : ℕ := 2 ^ MM - 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 16 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma apI {A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp [] e.1 e.2) (hb : ∀ e ∈ B, Imp [] e.1 e.2) : ∀ e ∈ A ++ B, Imp [] e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def okS (T : List (ℕ × ℕ)) (Z K : ℕ) (p : ℕ × ℕ × ℕ) : Bool := !chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def selT (M : List (ℕ × ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) := (M.filter (fun p => Nat.beq p.1 t)).map Prod.snd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool := pOk Z (pr T Z) && Nat.ble L 16 && (List.range L).all (fun t => mFull (selT M t))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_run {T : List (ℕ × ℕ)} {Z L : ℕ} (M : List (ℕ × ℕ × ℕ)) (hT : ∀ e ∈ T, Imp [] e.1 e.2) (hp : okP T Z L M = true) (h : M.all (okS T Z (L - 1)) = true) : Imp [] Z L := by
  simp only [okP, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hp
  refine imp_of (Or.inl rfl) hp.1.1 (Nat.le_of_ble_eq_true hp.1.2) (fun e he => hT e (List.mem_of_mem_filter he)) (Or.inr fun t ht => ⟨selT M t, hp.2 t ht, fun p hq => ?_⟩)
  simp only [selT, List.mem_map, List.mem_filter] at hq
  obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hq
  have h1 := List.all_eq_true.1 h q hq1
  have h2 : q.1 = t := Nat.eq_of_beq_eq_true hq2
  simp only [okS, Bool.not_eq_true'] at h1
  rw [← h2]; exact h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma appS {T : List (ℕ × ℕ)} {Z K : ℕ} {A B : List (ℕ × ℕ × ℕ)} (ha : A.all (okS T Z K) = true) (hb : B.all (okS T Z K) = true) : (A ++ B).all (okS T Z K) = true := by
  rw [List.all_append, ha, hb]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma one1 {Z L : ℕ} (h : Imp [] Z L) : ∀ e ∈ [(Z, L)], Imp [] e.1 e.2 := fun e he => by
  simp only [List.mem_singleton] at he; subst he; exact h
end Nine

namespace SignedCore.CircuitSem
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end SignedCore.CircuitSem

namespace SignedCore

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tight_supply {m n T L : Nat} {S P V : Set Nat} (hn : n &&& m = n)
    (h0 : T &&& n ≠ 0) (h1 : T &&& n ≠ n)
    (images : ∀ x ∈ C m S, x &&& n ∈ C n P)
    (kept : ∀ x ∈ C m S, ¬ Cst n x → x ∈ V)
    (floor : ∀ q < L, ¬ Sol Z0 n (T &&& n) q (C n P))
    {q : Nat} (hq : q ≤ L) (hyp : Sol Z0 m T q (C m S)) :
    Sol Z0 m T q V := by
  classical
  have ex : ∃ q, Sol Z0 m T q (C m S) := ⟨_,hyp⟩
  obtain ⟨k,hk,t,B,sub,live⟩ := (Nat.find_spec ex).live
  have minimal : k = Nat.find ex := le_antisymm hk (Nat.find_min' ex (live.sol.mono le_rfl sub))
  have bound : k ≤ q := minimal ▸ Nat.find_min' ex hyp
  have csub : C m (B : Set Nat) ⊆ C m S := by
    rintro x (h|h)
    · exact sub h
    · exact Or.inr h
  have opt : Min Z0 m T k t B := ⟨live, fun z hz hh =>
    Nat.find_min ex (by omega) (hh.mono le_rfl csub)⟩
  obtain ⟨r,count,out⟩ := opt.const hn h0 h1
  have im : C n (Im n B) ⊆ C n P := by
    rintro x (⟨a,ha,rfl⟩|hx)
    · exact images a (sub ha)
    · exact Or.inr hx
  have lr : L ≤ r := by
    by_contra! small
    exact floor _ small (out.mono le_rfl im)
  have empty : (B.filter (Cst n)).card = 0 := by omega
  apply live.sol.mono bound
  intro x hx
  apply kept x (sub hx)
  intro yes
  have mem : x ∈ B.filter (Cst n) := Finset.mem_filter.mpr ⟨hx,yes⟩
  rw [Finset.card_eq_zero.mp empty] at mem
  exact Finset.notMem_empty x mem

end SignedCore

namespace SignedCore
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sampleBits (slots : List Nat) (v : Nat) : Nat :=
  slots.foldr (fun i rest => Nat.bit (v.testBit i) rest) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_zero (slots : List Nat) : sampleBits slots 0 = 0 := by
  induction slots with
  | nil => simp [sampleBits]
  | cons i is ih => change Nat.bit ((0 : Nat).testBit i) (sampleBits is 0) = 0; simp [ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_xor (slots : List Nat) (a b : Nat) :
    sampleBits slots (a ^^^ b) = sampleBits slots a ^^^ sampleBits slots b := by
  induction slots with
  | nil => simp [sampleBits]
  | cons i is ih => simpa [sampleBits, Nat.testBit_xor] using congrArg (Nat.bit (a.testBit i ^^ b.testBit i)) ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_gate (slots : List Nat) (d : Bool) (a b : Nat) :
    sampleBits slots (op d a b) = op d (sampleBits slots a) (sampleBits slots b) := by
  induction slots with
  | nil => cases d <;> simp [sampleBits, op]
  | cons i is ih =>
    cases d
    · simpa [op, sampleBits] using congrArg (Nat.bit (a.testBit i && b.testBit i)) ih
    · simpa [op, sampleBits] using congrArg (Nat.bit (a.testBit i || b.testBit i)) ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_program (slots : List Nat) {m T q : Nat} {S : Set Nat} (run : Sol Z0 m T q S) :
    ∀ {S' : Set Nat}, (∀ x ∈ S, sampleBits slots x ∈ S') →
      Sol Z0 (sampleBits slots m) (sampleBits slots T) q S' := by
  induction run with
  | done h => intro S' incl; exact .done (incl _ h)
  | @un q S a ha _ ih =>
    intro S' h
    refine .un (h _ ha) (ih ?_)
    intro x hx
    rcases hx with rfl | hx
    · exact Set.mem_insert_iff.mpr (Or.inl (sample_xor ..))
    · exact Set.mem_insert_of_mem _ (h _ hx)
  | @bi q S d a b ha hb _ _ ih =>
    intro S' h
    refine .bi (h _ ha) (h _ hb) (al0 d _ _) (ih ?_)
    intro x hx
    rcases hx with rfl | hx
    · exact Set.mem_insert_iff.mpr (Or.inl (sample_gate ..))
    · exact Set.mem_insert_of_mem _ (h _ hx)
end SignedCore

namespace Nine
open SignedCore
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawList (z : Nat) := (rawL []).map (fun s => s &&& mz z)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bySampling (a b k : Nat) (slots : List Nat)
    (hm : sampleBits slots (mz a) = mz b) (ht : sampleBits slots (tz a) = tz b)
    (hs : (rawList a).all (fun x => (rawList b).contains (sampleBits slots x)) = true)
    (old : Imp [] b k) : Imp [] a k := by
  intro q hq run
  apply old q hq
  rw [← hm, ← ht]
  apply sample_program slots run
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨w, hw, rfl⟩ := hx
    have mem : w &&& mz a ∈ rawList a := List.mem_map_of_mem hw
    have dest := List.all_eq_true.mp hs _ mem
    obtain ⟨v, hv, hv'⟩ := List.mem_map.mp (List.contains_iff_mem.mp dest)
    exact Or.inl ⟨v,hv,hv'.symm⟩
  · rcases hx with rfl | hx
    · exact Or.inr (Or.inl (sample_zero slots))
    · have h := Set.mem_singleton_iff.mp hx
      exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr (by rw [h, hm])))
end Nine
namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def indices (n code : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun _ ih c => c % 1024 :: ih (c / 1024)) n code
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def image514 : List Nat := indices 655 0x28ea3a8ea3a8ea3a8ea3a8ea729ca729ca729ca729ca729ca729ca729ca72769da769da769da769da76a729ca725e97a5e97a5e97a5e97a5ea729ca726a9aa6a9aa6a9aa6a9aa6aa729ca729ca729ca729ca729ca729ca729ca724691a4691a4691a4691a46a729ca729ca729ca729ca729ca729ca729ca720a82a0a82a0a82a0a82a0aa729ca71fe7f9fe7f9fe7f9fe7f9fea729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca3a9c9da5e9aa9c91a9c829fea729ca729ca728ea727697a6aa7246a720a7fa9ca729ca729ca3a9c9da5e9aa9c91a9c829fea729ca729ca728ea727697a6aa7246a720a7fa9ca729ca729ca3a9c9da5e9aa9c91a9c829fea729ca729ca728ea727697a6aa7246a720a7fa9ca729ca729ca3a9c9da5e9aa9c91a9c829fea729ca729ca728ea727697a6aa7246a720a7fa9ca729ca729ca3a9c9da5e9aa9c91a9c829fea729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca71404f93f4f53c4e93b4dd36a729ca729ca729ca729ca729ca729ca729ca71404f93f4f53c4e93b4dd36a729ca71404f93f4f53c4e93b4dd36a729ca71404f93f4f53c4e93b4dd36a729ca729ca729ca729ca729ca729ca729ca71404f93f4f53c4e93b4dd36a729ca729ca729ca729ca729ca729ca729ca71404f93f4f53c4e93b4dd36a729ca71404f93f4f53c4e93b4dd36a729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729c5029c501405029c5029c50140a729ca729ca713ea713e4f93ea713ea713e4fa9ca729ca729c4fe9c4fd3f4fe9c4fe9c4fd3fa729ca729ca713da713d4f53da713da713d4f69ca729ca729c4f29c4f13c4f29c4f29c4f13ca729ca729ca713aa713a4e93aa713aa713a4ea9ca729ca729c4ee9c4ed3b4ee9c4ee9c4ed3ba729ca729ca7137a71374dd37a7137a71374de9ca729ca729c4da9c4d9364da9c4da9c4d936a729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem image514_bound {k : Nat} (prior : Imp [] 513 k) : Imp [] 514 k := by
  exact bySampling 514 513 k image514 (by decide +kernel) (by decide +kernel) (by decide +kernel) prior
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def image2 : List Nat := indices 667 0x29aa6a9aa6a9aa6a9aa6a9aa729ca728ea3a8ea3a8ea3a8ea3a8ea729ca7282a0a82a0a82a0a82a0a82a729ca72769da769da769da769da76a729ca725e97a5e97a5e97a5e97a5ea729ca726a9aa6a9aa6a9aa6a9aa6aa729ca725294a5294a5294a5294a52a729ca724691a4691a4691a4691a46a729ca721685a1685a1685a1685a16a729ca720a82a0a82a0a82a0a82a0aa729ca71fe7f9fe7f9fe7f9fe7f9fea729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729aa3a829da5e9aa5291a16829fea729ca729ca6a8ea0a7697a6a94a4685a0a7fa9ca729ca729aa3a829da5e9aa5291a16829fea729ca729ca6a8ea0a7697a6a94a4685a0a7fa9ca729ca729aa3a829da5e9aa5291a16829fea729ca729ca6a8ea0a7697a6a94a4685a0a7fa9ca729ca729aa3a829da5e9aa5291a16829fea729ca729ca6a8ea0a7697a6a94a4685a0a7fa9ca729ca729aa3a829da5e9aa5291a16829fea729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca714c5294b525485194750d42a729ca714c5294b525485194750d42a729ca714c5294b525485194750d42a729ca714c5294b525485194750d42a729ca714c5294b525485194750d42a729ca714c5294b525485194750d42a729ca714c5294b525485194750d42a729ca714c5294b525485194750d42a729ca714c5294b525485194750d42a729ca714c5294b525485194750d42a729ca714c5294b525485194750d42a729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca714c5314c5314c5314c5314c5314ca729ca729c5294a5294a5294a5294a5294a52a9ca729ca714b52d4b52d4b52d4b52d4b52d4ba729ca729c52549525495254952549525495269ca729ca71485214852148521485214852148a729ca729c519465194651946519465194651a9ca729ca714751d4751d4751d4751d4751d47a729ca729c50d4350d4350d4350d4350d4350e9ca729ca71425094250942509425094250942a729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem image2_bound {k : Nat} (prior : Imp [] 1 k) : Imp [] 2 k := by
  exact bySampling 2 1 k image2 (by decide +kernel) (by decide +kernel) (by decide +kernel) prior
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def image64 : List Nat := indices 667 0x29aa6a9ca6a9aa6a9ca6a9aa6a9ca728ea3a9ca3a8ea3a9ca3a8ea3a9ca7282a0a9ca0a82a0a9ca0a82a0a9ca72769da9c9da769da9c9da769da9ca725e97a9c97a5e97a9c97a5e97a9ca729ca729ca729ca729ca729ca729ca725294a9c94a5294a9c94a5294a9ca724691a9c91a4691a9c91a4691a9ca721685a9c85a1685a9c85a1685a9ca720a82a9c82a0a82a9c82a0a82a9ca729ca729ca729ca729ca729ca729ca723a8ea9c8ea3a8ea9c8ea3a8ea9ca722e8ba9c8ba2e8ba9c8ba2e8ba9ca722288a9c88a2288a9c88a2288a9ca729aa3a829da5ea725291a1682a9c8ea2e88a9ca6a8ea0a7697a9c94a4685a0aa723a8ba22a729ca729ca729ca729ca729ca729ca729ca729ca6a8ea0a7697a9c94a4685a0aa723a8ba22a729aa3a829da5ea725291a1682a9c8ea2e88a9ca6a8ea0a7697a9c94a4685a0aa723a8ba22a729ca729ca729ca729ca729ca729ca729ca729ca6a8ea0a7697a9c94a4685a0aa723a8ba22a729aa3a829da5ea725291a1682a9c8ea2e88a9ca6a8ea0a7697a9c94a4685a0aa723a8ba22a729ca729ca729ca729ca729ca729ca729ca729ca714c52a9c5254851a9c50d425169ca714c52a9c5254851a9c50d425169ca714c52a9c5254851a9c50d425169ca714c52a9c5254851a9c50d425169ca714c52a9c5254851a9c50d425169ca729ca729ca729ca729ca729ca729ca714c52a9c5254851a9c50d425169ca714c52a9c5254851a9c50d425169ca714c52a9c5254851a9c50d425169ca714c52a9c5254851a9c50d425169ca729ca729ca729ca729ca729ca729ca714c52a9c5254851a9c50d425169ca714c52a9c5254851a9c50d425169ca714c52a9c5254851a9c50d425169ca714c5314c5314ca714c5314c5329c5314c5329c5294a5294a52a9c5294a5294aa714a5294aa729ca729ca729ca729ca729ca729ca729ca729c52549525495269c5254952549a714952549a71485214852148a7148521485229c521485229c519465194651a9c5194651946a714651946a729ca729ca729ca729ca729ca729ca729ca729c50d4350d4350e9c50d4350d43a714350d43a71425094250942a71425094250a9c5094250a9c51545515455169c5154551545a714551545a729ca729ca729ca729ca729ca729ca729ca729c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem image64_bound {k : Nat} (prior : Imp [] 32 k) : Imp [] 64 k := by
  exact bySampling 64 32 k image64 (by decide +kernel) (by decide +kernel) (by decide +kernel) prior
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def image518 : List Nat := indices 655 0x28ea3a8ea3a9ca729ca3a8ea729ca729ca729ca729ca729ca729ca729ca72769da769da9ca729c9da76a729ca725e97a5e97a9ca729c97a5ea729ca726a9aa6a9aa9ca729c9aa6aa729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca720a82a0a82a9ca729c82a0aa729ca71fe7f9fe7fa9ca729c7f9fea729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca3a9c9da5e9aa9ca729c829fea729ca729ca728ea727697a6aa729ca720a7fa9ca729ca729ca3a9c9da5e9aa9ca729c829fea729ca729ca728ea727697a6aa729ca720a7fa9ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca728ea727697a6aa729ca720a7fa9ca729ca729ca3a9c9da5e9aa9ca729c829fea729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca71404f93f4f69ca729c4dd36a729ca729ca729ca729ca729ca729ca729ca71404f93f4f69ca729c4dd36a729ca71404f93f4f69ca729c4dd36a729ca71404f93f4f69ca729c4dd36a729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca71404f93f4f69ca729c4dd36a729ca71404f93f4f69ca729c4dd36a729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729c5029c501405029ca729c50140a729ca729ca713ea713e4f93ea729ca713e4fa9ca729ca729c4fe9c4fd3f4fe9ca729c4fd3fa729ca729ca713da713d4f53da729ca713d4f69ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca7137a71374dd37a729ca71374de9ca729ca729c4da9c4d9364da9ca729c4d936a729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729ca729c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem image518_bound {k : Nat} (prior : Imp [] 517 k) : Imp [] 518 k := by
  exact bySampling 518 517 k image518 (by decide +kernel) (by decide +kernel) (by decide +kernel) prior
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known532 : Imp [] 532 7 := by
  apply imp_okE (E := []) (e := (532,7)) (Q := []) (Or.inl rfl) (by decide +kernel)
  simp
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known517 : Imp [] 517 7 := by
  apply imp_okE (E := []) (e := (517,7)) (Q := []) (Or.inl rfl) (by decide +kernel)
  simp
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known518 : Imp [] 518 7 := image518_bound known517
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known524 : Imp [] 524 7 := by
  apply imp_okE (E := []) (e := (524,7)) (Q := []) (Or.inl rfl) (by decide +kernel)
  simp
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known772 : Imp [] 772 7 := by
  apply imp_okE (E := []) (e := (772,7)) (Q := []) (Or.inl rfl) (by decide +kernel)
  simp
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known644 : Imp [] 644 6 := by
  apply imp_okE (E := []) (e := (644,6)) (Q := []) (Or.inl rfl) (by decide +kernel)
  simp
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known580 : Imp [] 580 8 := by
  apply imp_okE (E := []) (e := (580,8)) (Q := []) (Or.inl rfl) (by decide +kernel)
  simp
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known548 : Imp [] 548 8 := by
  apply imp_okE (E := []) (e := (548,8)) (Q := []) (Or.inl rfl) (by decide +kernel)
  simp
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T8P0 : okS [] 513 8 (8,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T7P0 : okS [] 513 8 (7,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T6P0 : okS [] 513 8 (6,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T5P0 : okS [] 513 8 (5,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T4P0 : okS [] 513 8 (4,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T0P0 : okS [] 513 8 (0,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T1P1 : okS [] 513 8 (1,0x3fabfffffeffbbffffeeffffffffeefffffbbfffbfffbbffffffff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T1P2 : okS [] 513 8 (1,0x400000000040000000000000010000000400000000400000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T1P3 : okS [] 513 8 (1,0x1000000000400000010000000000000004000000004000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T1P4 : okS [] 513 8 (1,0x4000000100000000100000000001000000000040000000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T1P10 : okS [] 513 8 (1,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T2P1 : okS [] 513 8 (2,0x3fabfffffeffbbffffeeffffffffeefffffbbfffbfffbbffffffff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T2P2 : okS [] 513 8 (2,0x400000000040000000000000010000000400000000400000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T2P3 : okS [] 513 8 (2,0x1000000000400000010000000000000004000000004000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T2P4 : okS [] 513 8 (2,0x4000000100000000100000000001000000000040000000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T2P10 : okS [] 513 8 (2,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T3P1 : okS [] 513 8 (3,0x3fabfffffeffbbffffeeffffffffeefffffbbfffbfffbbffffffff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T3P2 : okS [] 513 8 (3,0x400000000040000000000000010000000400000000400000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T3P3 : okS [] 513 8 (3,0x1000000000400000010000000000000004000000004000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T3P4 : okS [] 513 8 (3,0x4000000100000000100000000001000000000040000000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR513N9T3P10 : okS [] 513 8 (3,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR513N9G0 : List (Nat × Nat × Nat) := [(8,FF,1), (7,FF,1), (6,FF,1), (5,FF,1), (4,FF,1), (0,FF,1), (1,0x3fabfffffeffbbffffeeffffffffeefffffbbfffbfffbbffffffff,0), (1,0x400000000040000000000000010000000400000000400000000,0), (1,0x1000000000400000010000000000000004000000004000000000,0), (1,0x4000000100000000100000000001000000000040000000000000,0), (1,0x0,1), (2,0x3fabfffffeffbbffffeeffffffffeefffffbbfffbfffbbffffffff,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR513N9G0 : csR513N9G0.all (okS [] 513 8) = true := by
  simp only [csR513N9G0,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR513N9T8P0, okR513N9T7P0, okR513N9T6P0, okR513N9T5P0, okR513N9T4P0, okR513N9T0P0, okR513N9T1P1, okR513N9T1P2, okR513N9T1P3, okR513N9T1P4, okR513N9T1P10, okR513N9T2P1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR513N9G1 : List (Nat × Nat × Nat) := [(2,0x400000000040000000000000010000000400000000400000000,0), (2,0x1000000000400000010000000000000004000000004000000000,0), (2,0x4000000100000000100000000001000000000040000000000000,0), (2,0x0,1), (3,0x3fabfffffeffbbffffeeffffffffeefffffbbfffbfffbbffffffff,0), (3,0x400000000040000000000000010000000400000000400000000,0), (3,0x1000000000400000010000000000000004000000004000000000,0), (3,0x4000000100000000100000000001000000000040000000000000,0), (3,0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR513N9G1 : csR513N9G1.all (okS [] 513 8) = true := by
  simp only [csR513N9G1,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR513N9T2P2, okR513N9T2P3, okR513N9T2P4, okR513N9T2P10, okR513N9T3P1, okR513N9T3P2, okR513N9T3P3, okR513N9T3P4, okR513N9T3P10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certR513N9 (prior : ∀ e ∈ ([] : List (Nat × Nat)), Imp [] e.1 e.2) : Imp [] 513 9 := by
  apply imp_run (T := []) (csR513N9G0 ++ csR513N9G1) prior (by decide +kernel)
  exact appS provedcsR513N9G0 (provedcsR513N9G1)
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certR514N9 (prior : ∀ e ∈ ([] : List (Nat × Nat)), Imp [] e.1 e.2) : Imp [] 514 9 := image514_bound (certR513N9 (by simp))
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T8P0 : okS [] 520 8 (8,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T7P0 : okS [] 520 8 (7,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T6P0 : okS [] 520 8 (6,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T5P0 : okS [] 520 8 (5,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T4P0 : okS [] 520 8 (4,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T0P0 : okS [] 520 8 (0,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T1P1 : okS [] 520 8 (1,0x3fffeffbfffefffeffffffffeffbfffeeffeffbafffeffeeffffff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T1P2 : okS [] 520 8 (1,0x1000000000000000400000001000100000001000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T1P3 : okS [] 520 8 (1,0x40000000000000000100000001000000400000010000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T1P4 : okS [] 520 8 (1,0x10000000000100000000000000010000004000010000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T1P10 : okS [] 520 8 (1,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T2P1 : okS [] 520 8 (2,0x3fffeffbfffefffeffffffffeffbfffeeffeffbafffeffeeffffff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T2P2 : okS [] 520 8 (2,0x1000000000000000400000001000100000001000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T2P3 : okS [] 520 8 (2,0x40000000000000000100000001000000400000010000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T2P4 : okS [] 520 8 (2,0x10000000000100000000000000010000004000010000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T2P10 : okS [] 520 8 (2,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T3P1 : okS [] 520 8 (3,0x3fffeffbfffefffeffffffffeffbfffeeffeffbafffeffeeffffff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T3P2 : okS [] 520 8 (3,0x1000000000000000400000001000100000001000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T3P3 : okS [] 520 8 (3,0x40000000000000000100000001000000400000010000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T3P4 : okS [] 520 8 (3,0x10000000000100000000000000010000004000010000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR520N9T3P10 : okS [] 520 8 (3,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR520N9G0 : List (Nat × Nat × Nat) := [(8,FF,1), (7,FF,1), (6,FF,1), (5,FF,1), (4,FF,1), (0,FF,1), (1,0x3fffeffbfffefffeffffffffeffbfffeeffeffbafffeffeeffffff,0), (1,0x1000000000000000400000001000100000001000000,0), (1,0x40000000000000000100000001000000400000010000000,0), (1,0x10000000000100000000000000010000004000010000000000,0), (1,0x0,1), (2,0x3fffeffbfffefffeffffffffeffbfffeeffeffbafffeffeeffffff,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR520N9G0 : csR520N9G0.all (okS [] 520 8) = true := by
  simp only [csR520N9G0,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR520N9T8P0, okR520N9T7P0, okR520N9T6P0, okR520N9T5P0, okR520N9T4P0, okR520N9T0P0, okR520N9T1P1, okR520N9T1P2, okR520N9T1P3, okR520N9T1P4, okR520N9T1P10, okR520N9T2P1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR520N9G1 : List (Nat × Nat × Nat) := [(2,0x1000000000000000400000001000100000001000000,0), (2,0x40000000000000000100000001000000400000010000000,0), (2,0x10000000000100000000000000010000004000010000000000,0), (2,0x0,1), (3,0x3fffeffbfffefffeffffffffeffbfffeeffeffbafffeffeeffffff,0), (3,0x1000000000000000400000001000100000001000000,0), (3,0x40000000000000000100000001000000400000010000000,0), (3,0x10000000000100000000000000010000004000010000000000,0), (3,0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR520N9G1 : csR520N9G1.all (okS [] 520 8) = true := by
  simp only [csR520N9G1,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR520N9T2P2, okR520N9T2P3, okR520N9T2P4, okR520N9T2P10, okR520N9T3P1, okR520N9T3P2, okR520N9T3P3, okR520N9T3P4, okR520N9T3P10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certR520N9 (prior : ∀ e ∈ ([] : List (Nat × Nat)), Imp [] e.1 e.2) : Imp [] 520 9 := by
  apply imp_run (T := []) (csR520N9G0 ++ csR520N9G1) prior (by decide +kernel)
  exact appS provedcsR520N9G0 (provedcsR520N9G1)
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T9P0 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (9,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T8P0 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (8,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T7P0 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (7,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T6P0 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (6,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T5P0 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (5,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T4P0 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (4,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T0P0 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (0,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P11 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,0x3fbfbbbeffeebffefaeeeffeeeffffebffffbfffffbfbbbfeeffaf,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P24 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,0x10,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P50 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^30),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P90 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^70),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P136 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^116),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P160 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^140),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P186 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^166),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P210 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^190),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P26 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,0x40,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P54 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^34),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P110 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^90),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P140 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^120),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P164 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^144),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P188 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^168),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P214 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^194),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P36 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^16),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P58 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^38),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P112 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^92),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P152 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^132),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P166 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^146),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P192 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^172),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P218 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^198),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P40 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^20),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P66 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^46),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P132 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^112),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P156 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^136),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P172 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^152),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P204 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^184),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P226 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,(2^206),0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T1P10 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (1,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T2P1 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (2,0x3fbfbbfeffeefffefafeeffefeffffebffffffffffbfbbffeeffbf,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T2P2 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (2,0x4000001000001000001000000040000000000000400000040,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T2P3 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (2,0x40000010000004001000000000100000000000004000010000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T2P4 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (2,0x4000010000000100010000010000000000000000400000100000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T2P10 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (2,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T3P1 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (3,0x3fbfbbfeffeefffefafeeffefeffffebffffffffffbfbbffeeffbf,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T3P2 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (3,0x4000001000001000001000000040000000000000400000040,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T3P3 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (3,0x40000010000004001000000000100000000000004000010000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T3P4 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (3,0x4000010000000100010000010000000000000000400000100000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR516D10T3P10 : okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9 (3,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR516D10G0 : List (Nat × Nat × Nat) := [(9,FF,1), (8,FF,1), (7,FF,1), (6,FF,1), (5,FF,1), (4,FF,1), (0,FF,1), (1,0x3fbfbbbeffeebffefaeeeffeeeffffebffffbfffffbfbbbfeeffaf,0), (1,0x10,0), (1,(2^30),0), (1,(2^70),0), (1,(2^116),0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR516D10G0 : csR516D10G0.all (okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9) = true := by
  simp only [csR516D10G0,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR516D10T9P0, okR516D10T8P0, okR516D10T7P0, okR516D10T6P0, okR516D10T5P0, okR516D10T4P0, okR516D10T0P0, okR516D10T1P11, okR516D10T1P24, okR516D10T1P50, okR516D10T1P90, okR516D10T1P136]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR516D10G1 : List (Nat × Nat × Nat) := [(1,(2^140),0), (1,(2^166),0), (1,(2^190),0), (1,0x40,0), (1,(2^34),0), (1,(2^90),0), (1,(2^120),0), (1,(2^144),0), (1,(2^168),0), (1,(2^194),0), (1,(2^16),0), (1,(2^38),0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR516D10G1 : csR516D10G1.all (okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9) = true := by
  simp only [csR516D10G1,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR516D10T1P160, okR516D10T1P186, okR516D10T1P210, okR516D10T1P26, okR516D10T1P54, okR516D10T1P110, okR516D10T1P140, okR516D10T1P164, okR516D10T1P188, okR516D10T1P214, okR516D10T1P36, okR516D10T1P58]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR516D10G2 : List (Nat × Nat × Nat) := [(1,(2^92),0), (1,(2^132),0), (1,(2^146),0), (1,(2^172),0), (1,(2^198),0), (1,(2^20),0), (1,(2^46),0), (1,(2^112),0), (1,(2^136),0), (1,(2^152),0), (1,(2^184),0), (1,(2^206),0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR516D10G2 : csR516D10G2.all (okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9) = true := by
  simp only [csR516D10G2,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR516D10T1P112, okR516D10T1P152, okR516D10T1P166, okR516D10T1P192, okR516D10T1P218, okR516D10T1P40, okR516D10T1P66, okR516D10T1P132, okR516D10T1P156, okR516D10T1P172, okR516D10T1P204, okR516D10T1P226]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR516D10G3 : List (Nat × Nat × Nat) := [(1,0x0,1), (2,0x3fbfbbfeffeefffefafeeffefeffffebffffffffffbfbbffeeffbf,0), (2,0x4000001000001000001000000040000000000000400000040,0), (2,0x40000010000004001000000000100000000000004000010000,0), (2,0x4000010000000100010000010000000000000000400000100000,0), (2,0x0,1), (3,0x3fbfbbfeffeefffefafeeffefeffffebffffffffffbfbbffeeffbf,0), (3,0x4000001000001000001000000040000000000000400000040,0), (3,0x40000010000004001000000000100000000000004000010000,0), (3,0x4000010000000100010000010000000000000000400000100000,0), (3,0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR516D10G3 : csR516D10G3.all (okS [(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] 516 9) = true := by
  simp only [csR516D10G3,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR516D10T1P10, okR516D10T2P1, okR516D10T2P2, okR516D10T2P3, okR516D10T2P4, okR516D10T2P10, okR516D10T3P1, okR516D10T3P2, okR516D10T3P3, okR516D10T3P4, okR516D10T3P10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pivotCases := csR516D10G0 ++ csR516D10G1 ++ csR516D10G2 ++ csR516D10G3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pivotChecked : pivotCases.all (okS [(532,7),(517,7),(518,7),(524,7),(772,7),(644,6),(580,8),(548,8)] 516 9) = true := by
  simp only [pivotCases,List.all_append,provedcsR516D10G0, provedcsR516D10G1, provedcsR516D10G2, provedcsR516D10G3,Bool.and_self]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pivotCover0 : mFull (selT pivotCases 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pivotCover1 : mFull (selT pivotCases 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pivotCover2 : mFull (selT pivotCases 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pivotCover3 : mFull (selT pivotCases 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pivotCover4 : mFull (selT pivotCases 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pivotCover5 : mFull (selT pivotCases 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pivotCover6 : mFull (selT pivotCases 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pivotCover7 : mFull (selT pivotCases 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pivotCover8 : mFull (selT pivotCases 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pivotCover9 : mFull (selT pivotCases 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certR516D10 (prior : ∀ e ∈ ([(532, 7), (517, 7), (518, 7), (524, 7), (772, 7), (644, 6), (580, 8), (548, 8)] : List (Nat × Nat)), Imp [] e.1 e.2) : Imp [] 516 10 := by
  apply imp_run (T := [(532,7),(517,7),(518,7),(524,7),(772,7),(644,6),(580,8),(548,8)]) (Z := 516) (L := 10) pivotCases prior _ pivotChecked
  have a : pOk 516 (pr [(532,7),(517,7),(518,7),(524,7),(772,7),(644,6),(580,8),(548,8)] 516) = true := by decide +kernel
  have b : Nat.ble 10 16 = true := by decide +kernel
  have c : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide +kernel
  simp only [okP,a,b,Bool.true_and,c,List.all_cons,List.all_nil,pivotCover0, pivotCover1, pivotCover2, pivotCover3, pivotCover4, pivotCover5, pivotCover6, pivotCover7, pivotCover8, pivotCover9,Bool.and_self]
end Nine

namespace Face.Standalone
open SignedCore
open PEqualNP.Outside.V_meta_123739__k12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nine516 : Nine.Imp [] 516 10 := by
  apply Nine.certR516D10
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nine.known532
  · exact Nine.known517
  · exact Nine.known518
  · exact Nine.known524
  · exact Nine.known772
  · exact Nine.known644
  · exact Nine.known580
  · exact Nine.known548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reduceNine {z L : Nat} (p : Nine.Imp [] z L) : Eight.Imp [] z L := by
  intro q hq hs
  apply p q hq
  apply hs.mono le_rfl
  rintro x (⟨w,hw,rfl⟩ | h)
  · have incl : ∀ w ∈ Eight.rawL [], w ∈ Nine.rawL [] := by decide +kernel
    exact Or.inl ⟨w,incl w hw,rfl⟩
  · exact Or.inr h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutNine513 : Nine.Imp [] 513 9 := Nine.certR513N9 (by simp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutEight513 : Eight.Imp [] 513 9 := reduceNine cutNine513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutNine514 : Nine.Imp [] 514 9 := Nine.certR514N9 (by simp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutEight514 : Eight.Imp [] 514 9 := reduceNine cutNine514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutNine520 : Nine.Imp [] 520 9 := Nine.certR520N9 (by simp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutEight520 : Eight.Imp [] 520 9 := reduceNine cutNine520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutEight516 : Eight.Imp [] 516 10 := reduceNine nine516
end Face.Standalone

namespace Face
open PEqualNP.Outside.V_meta_123739__k12 SignedCore
open Nine

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wider_face (eight : Eight.Imp [] 512 11) : Imp [] 512 11 := by
  intro q small hs
  apply eight q small
  have hsub : mz 516 &&& mz 512 = mz 516 := by decide +kernel
  have hsub' : mz 512 &&& mz 516 = mz 516 := by rw [Nat.and_comm]; exact hsub
  apply tight_supply (m := mz 512) (T := tz 512) (n := mz 516) (L := 10)
    (S := WZ [] 512) (P := WZ [] 516) hsub (by decide +kernel) (by decide +kernel)
    _ _ _ (by omega) hs
  · rintro x (⟨w,hw,rfl⟩ | h | h)
    · left; refine ⟨w,hw,?_⟩
      rw [Nat.and_assoc,hsub']
    · left; exact ⟨0,by decide +kernel,by simp [h]⟩
    · change x = mz 512 at h
      rw [h,hsub']; exact Or.inr (Or.inr rfl)
  · have finite : ∀ w ∈ rawL [],
          (w &&& mz 512) &&& mz 516 = 0 ∨ (w &&& mz 512) &&& mz 516 = mz 516 ∨
          (w &&& mz 512) ∈ (Eight.rawL []).map (· &&& Eight.mz 512) := by decide +kernel
    rintro x (⟨w,hw,rfl⟩ | h | h) hn
    · rcases finite w hw with z | o | mem
      · exact (hn (Or.inl z)).elim
      · exact (hn (Or.inr o)).elim
      · obtain ⟨u,hu,h⟩ := List.mem_map.mp mem
        exact Or.inl ⟨u,hu,h.symm⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [tz_sub hsub]
    exact Standalone.nine516

end Face

namespace Original
open SignedCore SignedCore.CircuitSem
open Nine
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def stock (z : Nat) : Set Nat := {x | ∃ w ∈ allRaw, x = w &&& mz z}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inputs : List ℕ := allRaw.map (· &&& mz 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def question (i j : Fin 5) : List Bool := PEqualNP.Represents.oneEach i j
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def answer (i : Fin 5) (j : Fin 5) : Bool := (11803845 : ℕ).testBit (5 * i.val + j.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows : ∀ k : Fin 668, (mz 0).testBit k.val = true →
    ∃ (i : Fin 5) (j : Fin 5), inputs.map (fun x => x.testBit k.val) = question i j ∧
      answer i j = (tz 0).testBit k.val := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma onRows (D : Circuit) (fan : FanInTwo D)
    (right : ∀ (i : Fin 5) (j : Fin 5), D.eval (question i j) = answer i j) :
    Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (stock 0)) := by
  obtain ⟨gs, out⟩ := D
  have sub : ∀ x ∈ inputs, x &&& mz 0 = x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [Nat.and_assoc, Nat.and_self]
  have initial : ∀ x ∈ inputs, x ∈ C (mz 0) (stock 0) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact Or.inl ⟨w, hw, rfl⟩
  refine ex_sol (mz 0) gs inputs _ initial (Or.inr (Set.mem_insert _ _))
    (Or.inr (Set.mem_insert_of_mem _ rfl)) fan ⟨out, ?_⟩
  have outSub := getD_mem (S := {x | x &&& mz 0 = x}) (ex_sub (mz 0) sub (gs := gs))
    (by simp) out
  have targetSub : tz 0 &&& mz 0 = tz 0 := by simp [tz, nl, Nat.and_assoc]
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
theorem full_exclusion (eight : Eight.Imp [] 512 11)
    (nine : Imp [] 0 12) : ∀ q < 12, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (stock 0)) := by
  intro q small hs
  apply nine q small
  have sub : mz 512 &&& mz 0 = mz 512 := by decide +kernel
  apply tight_supply (m := mz 0) (n := mz 512) (T := tz 0) (L := 11)
    (S := stock 0) (P := WZ [] 512) sub (by decide +kernel) (by decide +kernel)
    _ _ _ (by omega) hs
  · have finite : ∀ w ∈ allRaw,
        (w &&& mz 0) &&& mz 512 ∈ (rawL []).map (· &&& mz 512) := by decide +kernel
    rintro x (⟨w,hw,rfl⟩ | h | h)
    · obtain ⟨u,hu,he⟩ := List.mem_map.mp (finite w hw)
      exact Or.inl ⟨u,hu,he.symm⟩
    · rw [h]; exact Or.inr (Or.inl (by simp))
    · change x = mz 0 at h
      rw [h,Nat.and_comm,sub]; exact Or.inr (Or.inr rfl)
  · have finite : ∀ w ∈ allRaw,
        (w &&& mz 0) &&& mz 512 = 0 ∨ (w &&& mz 0) &&& mz 512 = mz 512 ∨
        (w &&& mz 0) ∈ (rawL []).map (· &&& mz 0) := by decide +kernel
    rintro x (⟨w,hw,rfl⟩ | h | h) hn
    · rcases finite w hw with z | o | mem
      · exact (hn (Or.inl z)).elim
      · exact (hn (Or.inr o)).elim
      · obtain ⟨u,hu,e⟩ := List.mem_map.mp mem
        exact Or.inl ⟨u,hu,e.symm⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [tz_sub sub]; exact Face.wider_face eight

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem floor12 (eight : Eight.Imp [] 512 11)
    (nine : Imp [] 0 12) (D : Circuit) (fan : FanInTwo D)
    (right : PEqualNP.Represents.Represents answer D) : 12 ≤ D.size := by
  by_contra! small
  exact full_exclusion eight nine D.size small (onRows D fan right)

end Original

namespace Eight
open SignedCore
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def faceCuts : List (Nat × Nat) := [(516, 10), (513, 9), (514, 9), (520, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem properCuts : ∀ e ∈ faceCuts, Imp [] e.1 e.2 := by
  intro e he
  simp only [faceCuts,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact Face.Standalone.cutEight516
  · exact Face.Standalone.cutEight513
  · exact Face.Standalone.cutEight514
  · exact Face.Standalone.cutEight520
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase0 : okS faceCuts 512 10 (0, FF, 1) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase1 : okS faceCuts 512 10 (1, 0x3faffbaffbfebefbffbffbeffbffffbffbbfaefefbefbffbfbffef, 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase2 : okS faceCuts 512 10 (1, 0x10, 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase3 : okS faceCuts 512 10 (1, (2^18), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase4 : okS faceCuts 512 10 (1, (2^26), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase5 : okS faceCuts 512 10 (1, (2^38), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase6 : okS faceCuts 512 10 (1, (2^44), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase7 : okS faceCuts 512 10 (1, (2^50), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase8 : okS faceCuts 512 10 (1, (2^56), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase9 : okS faceCuts 512 10 (1, (2^64), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase10 : okS faceCuts 512 10 (1, (2^68), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase11 : okS faceCuts 512 10 (1, (2^70), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofThinGroup0 : ([(0, FF, 1), (1, 0x3faffbaffbfebefbffbffbeffbffffbffbbfaefefbefbffbfbffef, 0), (1, 0x10, 0), (1, (2^18), 0), (1, (2^26), 0), (1, (2^38), 0), (1, (2^44), 0), (1, (2^50), 0), (1, (2^56), 0), (1, (2^64), 0), (1, (2^68), 0), (1, (2^70), 0)] : List (Nat × Nat × Nat)).all (okS faceCuts 512 10) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofThinCase0, proofThinCase1, proofThinCase2, proofThinCase3, proofThinCase4, proofThinCase5, proofThinCase6, proofThinCase7, proofThinCase8, proofThinCase9, proofThinCase10, proofThinCase11]
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase12 : okS faceCuts 512 10 (1, (2^78), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase13 : okS faceCuts 512 10 (1, (2^82), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase14 : okS faceCuts 512 10 (1, (2^94), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase15 : okS faceCuts 512 10 (1, (2^114), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase16 : okS faceCuts 512 10 (1, (2^124), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase17 : okS faceCuts 512 10 (1, (2^130), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase18 : okS faceCuts 512 10 (1, (2^142), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase19 : okS faceCuts 512 10 (1, (2^154), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase20 : okS faceCuts 512 10 (1, (2^160), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase21 : okS faceCuts 512 10 (1, (2^166), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase22 : okS faceCuts 512 10 (1, (2^168), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase23 : okS faceCuts 512 10 (1, (2^178), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofThinGroup1 : ([(1, (2^78), 0), (1, (2^82), 0), (1, (2^94), 0), (1, (2^114), 0), (1, (2^124), 0), (1, (2^130), 0), (1, (2^142), 0), (1, (2^154), 0), (1, (2^160), 0), (1, (2^166), 0), (1, (2^168), 0), (1, (2^178), 0)] : List (Nat × Nat × Nat)).all (okS faceCuts 512 10) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofThinCase12, proofThinCase13, proofThinCase14, proofThinCase15, proofThinCase16, proofThinCase17, proofThinCase18, proofThinCase19, proofThinCase20, proofThinCase21, proofThinCase22, proofThinCase23]
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase24 : okS faceCuts 512 10 (1, (2^188), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase25 : okS faceCuts 512 10 (1, (2^190), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase26 : okS faceCuts 512 10 (1, (2^194), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase27 : okS faceCuts 512 10 (1, (2^204), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase28 : okS faceCuts 512 10 (1, (2^206), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase29 : okS faceCuts 512 10 (1, 0x0, 1) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase30 : okS faceCuts 512 10 (2, 0x3faffbaffbfebefbffbffbeffbffffbffbbfaefefbefbffbfbffef, 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase31 : okS faceCuts 512 10 (2, 0x10, 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase32 : okS faceCuts 512 10 (2, (2^18), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase33 : okS faceCuts 512 10 (2, (2^26), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase34 : okS faceCuts 512 10 (2, (2^38), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase35 : okS faceCuts 512 10 (2, (2^44), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofThinGroup2 : ([(1, (2^188), 0), (1, (2^190), 0), (1, (2^194), 0), (1, (2^204), 0), (1, (2^206), 0), (1, 0x0, 1), (2, 0x3faffbaffbfebefbffbffbeffbffffbffbbfaefefbefbffbfbffef, 0), (2, 0x10, 0), (2, (2^18), 0), (2, (2^26), 0), (2, (2^38), 0), (2, (2^44), 0)] : List (Nat × Nat × Nat)).all (okS faceCuts 512 10) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofThinCase24, proofThinCase25, proofThinCase26, proofThinCase27, proofThinCase28, proofThinCase29, proofThinCase30, proofThinCase31, proofThinCase32, proofThinCase33, proofThinCase34, proofThinCase35]
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase36 : okS faceCuts 512 10 (2, (2^50), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase37 : okS faceCuts 512 10 (2, (2^56), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase38 : okS faceCuts 512 10 (2, (2^64), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase39 : okS faceCuts 512 10 (2, (2^68), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase40 : okS faceCuts 512 10 (2, (2^70), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase41 : okS faceCuts 512 10 (2, (2^78), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase42 : okS faceCuts 512 10 (2, (2^82), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase43 : okS faceCuts 512 10 (2, (2^94), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase44 : okS faceCuts 512 10 (2, (2^114), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase45 : okS faceCuts 512 10 (2, (2^124), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase46 : okS faceCuts 512 10 (2, (2^130), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase47 : okS faceCuts 512 10 (2, (2^142), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofThinGroup3 : ([(2, (2^50), 0), (2, (2^56), 0), (2, (2^64), 0), (2, (2^68), 0), (2, (2^70), 0), (2, (2^78), 0), (2, (2^82), 0), (2, (2^94), 0), (2, (2^114), 0), (2, (2^124), 0), (2, (2^130), 0), (2, (2^142), 0)] : List (Nat × Nat × Nat)).all (okS faceCuts 512 10) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofThinCase36, proofThinCase37, proofThinCase38, proofThinCase39, proofThinCase40, proofThinCase41, proofThinCase42, proofThinCase43, proofThinCase44, proofThinCase45, proofThinCase46, proofThinCase47]
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase48 : okS faceCuts 512 10 (2, (2^154), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase49 : okS faceCuts 512 10 (2, (2^160), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase50 : okS faceCuts 512 10 (2, (2^166), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase51 : okS faceCuts 512 10 (2, (2^168), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase52 : okS faceCuts 512 10 (2, (2^178), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase53 : okS faceCuts 512 10 (2, (2^188), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase54 : okS faceCuts 512 10 (2, (2^190), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase55 : okS faceCuts 512 10 (2, (2^194), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase56 : okS faceCuts 512 10 (2, (2^204), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase57 : okS faceCuts 512 10 (2, (2^206), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase58 : okS faceCuts 512 10 (2, 0x0, 1) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase59 : okS faceCuts 512 10 (3, 0x3faffbaffbfebefbffbffbeffbffffbffbbfaefefbefbffbfbffef, 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofThinGroup4 : ([(2, (2^154), 0), (2, (2^160), 0), (2, (2^166), 0), (2, (2^168), 0), (2, (2^178), 0), (2, (2^188), 0), (2, (2^190), 0), (2, (2^194), 0), (2, (2^204), 0), (2, (2^206), 0), (2, 0x0, 1), (3, 0x3faffbaffbfebefbffbffbeffbffffbffbbfaefefbefbffbfbffef, 0)] : List (Nat × Nat × Nat)).all (okS faceCuts 512 10) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofThinCase48, proofThinCase49, proofThinCase50, proofThinCase51, proofThinCase52, proofThinCase53, proofThinCase54, proofThinCase55, proofThinCase56, proofThinCase57, proofThinCase58, proofThinCase59]
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase60 : okS faceCuts 512 10 (3, 0x10, 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase61 : okS faceCuts 512 10 (3, (2^18), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase62 : okS faceCuts 512 10 (3, (2^26), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase63 : okS faceCuts 512 10 (3, (2^38), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase64 : okS faceCuts 512 10 (3, (2^44), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase65 : okS faceCuts 512 10 (3, (2^50), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase66 : okS faceCuts 512 10 (3, (2^56), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase67 : okS faceCuts 512 10 (3, (2^64), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase68 : okS faceCuts 512 10 (3, (2^68), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase69 : okS faceCuts 512 10 (3, (2^70), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase70 : okS faceCuts 512 10 (3, (2^78), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase71 : okS faceCuts 512 10 (3, (2^82), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofThinGroup5 : ([(3, 0x10, 0), (3, (2^18), 0), (3, (2^26), 0), (3, (2^38), 0), (3, (2^44), 0), (3, (2^50), 0), (3, (2^56), 0), (3, (2^64), 0), (3, (2^68), 0), (3, (2^70), 0), (3, (2^78), 0), (3, (2^82), 0)] : List (Nat × Nat × Nat)).all (okS faceCuts 512 10) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofThinCase60, proofThinCase61, proofThinCase62, proofThinCase63, proofThinCase64, proofThinCase65, proofThinCase66, proofThinCase67, proofThinCase68, proofThinCase69, proofThinCase70, proofThinCase71]
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase72 : okS faceCuts 512 10 (3, (2^94), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase73 : okS faceCuts 512 10 (3, (2^114), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase74 : okS faceCuts 512 10 (3, (2^124), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase75 : okS faceCuts 512 10 (3, (2^130), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase76 : okS faceCuts 512 10 (3, (2^142), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase77 : okS faceCuts 512 10 (3, (2^154), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase78 : okS faceCuts 512 10 (3, (2^160), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase79 : okS faceCuts 512 10 (3, (2^166), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase80 : okS faceCuts 512 10 (3, (2^168), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase81 : okS faceCuts 512 10 (3, (2^178), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase82 : okS faceCuts 512 10 (3, (2^188), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase83 : okS faceCuts 512 10 (3, (2^190), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofThinGroup6 : ([(3, (2^94), 0), (3, (2^114), 0), (3, (2^124), 0), (3, (2^130), 0), (3, (2^142), 0), (3, (2^154), 0), (3, (2^160), 0), (3, (2^166), 0), (3, (2^168), 0), (3, (2^178), 0), (3, (2^188), 0), (3, (2^190), 0)] : List (Nat × Nat × Nat)).all (okS faceCuts 512 10) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofThinCase72, proofThinCase73, proofThinCase74, proofThinCase75, proofThinCase76, proofThinCase77, proofThinCase78, proofThinCase79, proofThinCase80, proofThinCase81, proofThinCase82, proofThinCase83]
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase84 : okS faceCuts 512 10 (3, (2^194), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase85 : okS faceCuts 512 10 (3, (2^204), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase86 : okS faceCuts 512 10 (3, (2^206), 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase87 : okS faceCuts 512 10 (3, 0x0, 1) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase88 : okS faceCuts 512 10 (4, FF, 1) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase89 : okS faceCuts 512 10 (5, FF, 1) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase90 : okS faceCuts 512 10 (6, FF, 1) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase91 : okS faceCuts 512 10 (7, FF, 1) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase92 : okS faceCuts 512 10 (8, FF, 1) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase93 : okS faceCuts 512 10 (9, FF, 1) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofThinCase94 : okS faceCuts 512 10 (10, FF, 1) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofThinGroup7 : ([(3, (2^194), 0), (3, (2^204), 0), (3, (2^206), 0), (3, 0x0, 1), (4, FF, 1), (5, FF, 1), (6, FF, 1), (7, FF, 1), (8, FF, 1), (9, FF, 1), (10, FF, 1)] : List (Nat × Nat × Nat)).all (okS faceCuts 512 10) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofThinCase84, proofThinCase85, proofThinCase86, proofThinCase87, proofThinCase88, proofThinCase89, proofThinCase90, proofThinCase91, proofThinCase92, proofThinCase93, proofThinCase94]
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def thinBatch0 : List (Nat × Nat × Nat) := [(0, FF, 1), (1, 0x3faffbaffbfebefbffbffbeffbffffbffbbfaefefbefbffbfbffef, 0), (1, 0x10, 0), (1, (2^18), 0), (1, (2^26), 0), (1, (2^38), 0), (1, (2^44), 0), (1, (2^50), 0), (1, (2^56), 0), (1, (2^64), 0), (1, (2^68), 0), (1, (2^70), 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneThin0 : (thinBatch0).all (okS faceCuts 512 10) = true := proofThinGroup0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def thinBatch1 : List (Nat × Nat × Nat) := [(1, (2^78), 0), (1, (2^82), 0), (1, (2^94), 0), (1, (2^114), 0), (1, (2^124), 0), (1, (2^130), 0), (1, (2^142), 0), (1, (2^154), 0), (1, (2^160), 0), (1, (2^166), 0), (1, (2^168), 0), (1, (2^178), 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneThin1 : (thinBatch1).all (okS faceCuts 512 10) = true := proofThinGroup1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def thinBatch2 : List (Nat × Nat × Nat) := [(1, (2^188), 0), (1, (2^190), 0), (1, (2^194), 0), (1, (2^204), 0), (1, (2^206), 0), (1, 0x0, 1), (2, 0x3faffbaffbfebefbffbffbeffbffffbffbbfaefefbefbffbfbffef, 0), (2, 0x10, 0), (2, (2^18), 0), (2, (2^26), 0), (2, (2^38), 0), (2, (2^44), 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneThin2 : (thinBatch2).all (okS faceCuts 512 10) = true := proofThinGroup2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def thinBatch3 : List (Nat × Nat × Nat) := [(2, (2^50), 0), (2, (2^56), 0), (2, (2^64), 0), (2, (2^68), 0), (2, (2^70), 0), (2, (2^78), 0), (2, (2^82), 0), (2, (2^94), 0), (2, (2^114), 0), (2, (2^124), 0), (2, (2^130), 0), (2, (2^142), 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneThin3 : (thinBatch3).all (okS faceCuts 512 10) = true := proofThinGroup3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def thinBatch4 : List (Nat × Nat × Nat) := [(2, (2^154), 0), (2, (2^160), 0), (2, (2^166), 0), (2, (2^168), 0), (2, (2^178), 0), (2, (2^188), 0), (2, (2^190), 0), (2, (2^194), 0), (2, (2^204), 0), (2, (2^206), 0), (2, 0x0, 1), (3, 0x3faffbaffbfebefbffbffbeffbffffbffbbfaefefbefbffbfbffef, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneThin4 : (thinBatch4).all (okS faceCuts 512 10) = true := proofThinGroup4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def thinBatch5 : List (Nat × Nat × Nat) := [(3, 0x10, 0), (3, (2^18), 0), (3, (2^26), 0), (3, (2^38), 0), (3, (2^44), 0), (3, (2^50), 0), (3, (2^56), 0), (3, (2^64), 0), (3, (2^68), 0), (3, (2^70), 0), (3, (2^78), 0), (3, (2^82), 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneThin5 : (thinBatch5).all (okS faceCuts 512 10) = true := proofThinGroup5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def thinBatch6 : List (Nat × Nat × Nat) := [(3, (2^94), 0), (3, (2^114), 0), (3, (2^124), 0), (3, (2^130), 0), (3, (2^142), 0), (3, (2^154), 0), (3, (2^160), 0), (3, (2^166), 0), (3, (2^168), 0), (3, (2^178), 0), (3, (2^188), 0), (3, (2^190), 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneThin6 : (thinBatch6).all (okS faceCuts 512 10) = true := proofThinGroup6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def thinBatch7 : List (Nat × Nat × Nat) := [(3, (2^194), 0), (3, (2^204), 0), (3, (2^206), 0), (3, 0x0, 1), (4, FF, 1), (5, FF, 1), (6, FF, 1), (7, FF, 1), (8, FF, 1), (9, FF, 1), (10, FF, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneThin7 : (thinBatch7).all (okS faceCuts 512 10) = true := proofThinGroup7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def thinBatches := thinBatch0 ++ thinBatch1 ++ thinBatch2 ++ thinBatch3 ++ thinBatch4 ++ thinBatch5 ++ thinBatch6 ++ thinBatch7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedThin : thinBatches.all (okS faceCuts 512 10) = true := by
  simp only [thinBatches,List.all_append,doneThin0, doneThin1, doneThin2, doneThin3, doneThin4, doneThin5, doneThin6, doneThin7,Bool.and_self]

end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultThinCover0 : mFull (selT thinBatches 0) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultThinCover1 : mFull (selT thinBatches 1) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultThinCover2 : mFull (selT thinBatches 2) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultThinCover3 : mFull (selT thinBatches 3) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultThinCover4 : mFull (selT thinBatches 4) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultThinCover5 : mFull (selT thinBatches 5) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultThinCover6 : mFull (selT thinBatches 6) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultThinCover7 : mFull (selT thinBatches 7) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultThinCover8 : mFull (selT thinBatches 8) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultThinCover9 : mFull (selT thinBatches 9) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultThinCover10 : mFull (selT thinBatches 10) = true := by decide +kernel
end Eight

namespace Eight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedFace : Imp [] 512 11 := by
  apply imp_run (T := faceCuts) (Z := 512) (L := 11) thinBatches properCuts _ checkedThin
  have a : pOk 512 (pr faceCuts 512) = true := by decide +kernel
  have b : Nat.ble 11 16 = true := by decide +kernel
  have c : List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide +kernel
  simp only [okP,a,b,Bool.true_and,c,List.all_cons,List.all_nil,resultThinCover0, resultThinCover1, resultThinCover2, resultThinCover3, resultThinCover4, resultThinCover5, resultThinCover6, resultThinCover7, resultThinCover8, resultThinCover9, resultThinCover10,Bool.and_self]

end Eight

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastCut4 : Imp [] 4 10 := by
  apply imp_okE (E := []) (e := (4,10)) (Q := [(516, 10)]) (Or.inl rfl) (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · exact Face.Standalone.nine516
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastCut128 : Imp [] 128 9 := by
  apply imp_okE (E := []) (e := (128,9)) (Q := []) (Or.inl rfl) (by decide +kernel)
  simp
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastCut32 : Imp [] 32 9 := by
  apply imp_okE (E := []) (e := (32,9)) (Q := []) (Or.inl rfl) (by decide +kernel)
  simp
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastCut64 : Imp [] 64 9 := image64_bound lastCut32
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastCut16 : Imp [] 16 9 := by
  apply imp_okE (E := []) (e := (16,9)) (Q := []) (Or.inl rfl) (by decide +kernel)
  simp
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T9P0 : okS [(513, 9)] 1 9 (9,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T8P0 : okS [(513, 9)] 1 9 (8,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T7P0 : okS [(513, 9)] 1 9 (7,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T6P0 : okS [(513, 9)] 1 9 (6,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T5P0 : okS [(513, 9)] 1 9 (5,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T4P0 : okS [(513, 9)] 1 9 (4,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T0P0 : okS [(513, 9)] 1 9 (0,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T1P1 : okS [(513, 9)] 1 9 (1,0x3befbbffffeefffffefbfefefbfeffbbfefffeffbefffefbefffff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T1P2 : okS [(513, 9)] 1 9 (1,0x40000001000000000100000100000100000001000000100000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T1P3 : okS [(513, 9)] 1 9 (1,0x1000000010000000040000040000040000000040000004000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T1P4 : okS [(513, 9)] 1 9 (1,0x40004000000000001000001000000400000010000000100000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T1P10 : okS [(513, 9)] 1 9 (1,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T2P1 : okS [(513, 9)] 1 9 (2,0x3befbbffffeefffffefbfefefbfeffbbfefffeffbefffefbefffff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T2P2 : okS [(513, 9)] 1 9 (2,0x40000001000000000100000100000100000001000000100000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T2P3 : okS [(513, 9)] 1 9 (2,0x1000000010000000040000040000040000000040000004000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T2P4 : okS [(513, 9)] 1 9 (2,0x40004000000000001000001000000400000010000000100000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T2P10 : okS [(513, 9)] 1 9 (2,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T3P1 : okS [(513, 9)] 1 9 (3,0x3befbbffffeefffffefbfefefbfeffbbfefffeffbefffefbefffff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T3P2 : okS [(513, 9)] 1 9 (3,0x40000001000000000100000100000100000001000000100000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T3P3 : okS [(513, 9)] 1 9 (3,0x1000000010000000040000040000040000000040000004000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T3P4 : okS [(513, 9)] 1 9 (3,0x40004000000000001000001000000400000010000000100000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR1N10T3P10 : okS [(513, 9)] 1 9 (3,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR1N10G0 : List (Nat × Nat × Nat) := [(9,FF,1), (8,FF,1), (7,FF,1), (6,FF,1), (5,FF,1), (4,FF,1), (0,FF,1), (1,0x3befbbffffeefffffefbfefefbfeffbbfefffeffbefffefbefffff,0), (1,0x40000001000000000100000100000100000001000000100000,0), (1,0x1000000010000000040000040000040000000040000004000000,0), (1,0x40004000000000001000001000000400000010000000100000000,0), (1,0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR1N10G0 : csR1N10G0.all (okS [(513, 9)] 1 9) = true := by
  simp only [csR1N10G0,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR1N10T9P0, okR1N10T8P0, okR1N10T7P0, okR1N10T6P0, okR1N10T5P0, okR1N10T4P0, okR1N10T0P0, okR1N10T1P1, okR1N10T1P2, okR1N10T1P3, okR1N10T1P4, okR1N10T1P10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR1N10G1 : List (Nat × Nat × Nat) := [(2,0x3befbbffffeefffffefbfefefbfeffbbfefffeffbefffefbefffff,0), (2,0x40000001000000000100000100000100000001000000100000,0), (2,0x1000000010000000040000040000040000000040000004000000,0), (2,0x40004000000000001000001000000400000010000000100000000,0), (2,0x0,1), (3,0x3befbbffffeefffffefbfefefbfeffbbfefffeffbefffefbefffff,0), (3,0x40000001000000000100000100000100000001000000100000,0), (3,0x1000000010000000040000040000040000000040000004000000,0), (3,0x40004000000000001000001000000400000010000000100000000,0), (3,0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR1N10G1 : csR1N10G1.all (okS [(513, 9)] 1 9) = true := by
  simp only [csR1N10G1,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR1N10T2P1, okR1N10T2P2, okR1N10T2P3, okR1N10T2P4, okR1N10T2P10, okR1N10T3P1, okR1N10T3P2, okR1N10T3P3, okR1N10T3P4, okR1N10T3P10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certR1N10 (prior : ∀ e ∈ ([(513, 9)] : List (Nat × Nat)), Imp [] e.1 e.2) : Imp [] 1 10 := by
  apply imp_run (T := [(513, 9)]) (csR1N10G0 ++ csR1N10G1) prior (by decide +kernel)
  exact appS provedcsR1N10G0 (provedcsR1N10G1)
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certR2N10 (prior : ∀ e ∈ ([(514, 9)] : List (Nat × Nat)), Imp [] e.1 e.2) : Imp [] 2 10 := image2_bound (certR1N10 (one1 Face.Standalone.cutNine513))
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T9P0 : okS [(520, 9)] 8 9 (9,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T8P0 : okS [(520, 9)] 8 9 (8,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T7P0 : okS [(520, 9)] 8 9 (7,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T6P0 : okS [(520, 9)] 8 9 (6,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T5P0 : okS [(520, 9)] 8 9 (5,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T4P0 : okS [(520, 9)] 8 9 (4,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T0P0 : okS [(520, 9)] 8 9 (0,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T1P1 : okS [(520, 9)] 8 9 (1,0x3feffffbffbffffefeeffffbffbefeeffeffffbffbeffeffefbfff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T1P2 : okS [(520, 9)] 8 9 (1,0x40000000100000000100000100000000100000004000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T1P3 : okS [(520, 9)] 8 9 (1,0x40000000001000000004000100000000004000000100000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T1P4 : okS [(520, 9)] 8 9 (1,0x1000000000000100000004000001000000004000000100000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T1P10 : okS [(520, 9)] 8 9 (1,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T2P1 : okS [(520, 9)] 8 9 (2,0x3feffffbffbffffefeeffffbffbefeeffeffffbffbeffeffefbfff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T2P2 : okS [(520, 9)] 8 9 (2,0x40000000100000000100000100000000100000004000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T2P3 : okS [(520, 9)] 8 9 (2,0x40000000001000000004000100000000004000000100000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T2P4 : okS [(520, 9)] 8 9 (2,0x1000000000000100000004000001000000004000000100000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T2P10 : okS [(520, 9)] 8 9 (2,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T3P1 : okS [(520, 9)] 8 9 (3,0x3feffffbffbffffefeeffffbffbefeeffeffffbffbeffeffefbfff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T3P2 : okS [(520, 9)] 8 9 (3,0x40000000100000000100000100000000100000004000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T3P3 : okS [(520, 9)] 8 9 (3,0x40000000001000000004000100000000004000000100000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T3P4 : okS [(520, 9)] 8 9 (3,0x1000000000000100000004000001000000004000000100000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR8N10T3P10 : okS [(520, 9)] 8 9 (3,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR8N10G0 : List (Nat × Nat × Nat) := [(9,FF,1), (8,FF,1), (7,FF,1), (6,FF,1), (5,FF,1), (4,FF,1), (0,FF,1), (1,0x3feffffbffbffffefeeffffbffbefeeffeffffbffbeffeffefbfff,0), (1,0x40000000100000000100000100000000100000004000,0), (1,0x40000000001000000004000100000000004000000100000,0), (1,0x1000000000000100000004000001000000004000000100000000,0), (1,0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR8N10G0 : csR8N10G0.all (okS [(520, 9)] 8 9) = true := by
  simp only [csR8N10G0,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR8N10T9P0, okR8N10T8P0, okR8N10T7P0, okR8N10T6P0, okR8N10T5P0, okR8N10T4P0, okR8N10T0P0, okR8N10T1P1, okR8N10T1P2, okR8N10T1P3, okR8N10T1P4, okR8N10T1P10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR8N10G1 : List (Nat × Nat × Nat) := [(2,0x3feffffbffbffffefeeffffbffbefeeffeffffbffbeffeffefbfff,0), (2,0x40000000100000000100000100000000100000004000,0), (2,0x40000000001000000004000100000000004000000100000,0), (2,0x1000000000000100000004000001000000004000000100000000,0), (2,0x0,1), (3,0x3feffffbffbffffefeeffffbffbefeeffeffffbffbeffeffefbfff,0), (3,0x40000000100000000100000100000000100000004000,0), (3,0x40000000001000000004000100000000004000000100000,0), (3,0x1000000000000100000004000001000000004000000100000000,0), (3,0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR8N10G1 : csR8N10G1.all (okS [(520, 9)] 8 9) = true := by
  simp only [csR8N10G1,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR8N10T2P1, okR8N10T2P2, okR8N10T2P3, okR8N10T2P4, okR8N10T2P10, okR8N10T3P1, okR8N10T3P2, okR8N10T3P3, okR8N10T3P4, okR8N10T3P10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certR8N10 (prior : ∀ e ∈ ([(520, 9)] : List (Nat × Nat)), Imp [] e.1 e.2) : Imp [] 8 10 := by
  apply imp_run (T := [(520, 9)]) (csR8N10G0 ++ csR8N10G1) prior (by decide +kernel)
  exact appS provedcsR8N10G0 (provedcsR8N10G1)
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T9P0 : okS [] 256 9 (9,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T8P0 : okS [] 256 9 (8,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T7P0 : okS [] 256 9 (7,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T6P0 : okS [] 256 9 (6,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T5P0 : okS [] 256 9 (5,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T4P0 : okS [] 256 9 (4,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T0P0 : okS [] 256 9 (0,FF,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T1P1 : okS [] 256 9 (1,0x3fffbffefffffeeebffffffbbeffffffefffffffffbffffffbffff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T1P2 : okS [] 256 9 (1,0x10040000000010000000000000000000000040000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T1P3 : okS [] 256 9 (1,0x10000000100000000400000000000000000400000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T1P4 : okS [] 256 9 (1,0x40000000001000000004000000001000000000000000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T1P10 : okS [] 256 9 (1,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T2P1 : okS [] 256 9 (2,0x3fffbffefffffeeebffffffbbeffffffefffffffffbffffffbffff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T2P2 : okS [] 256 9 (2,0x10040000000010000000000000000000000040000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T2P3 : okS [] 256 9 (2,0x10000000100000000400000000000000000400000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T2P4 : okS [] 256 9 (2,0x40000000001000000004000000001000000000000000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T2P10 : okS [] 256 9 (2,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T3P1 : okS [] 256 9 (3,0x3fffbffefffffeeebffffffbbeffffffefffffffffbffffffbffff,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T3P2 : okS [] 256 9 (3,0x10040000000010000000000000000000000040000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T3P3 : okS [] 256 9 (3,0x10000000100000000400000000000000000400000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T3P4 : okS [] 256 9 (3,0x40000000001000000004000000001000000000000000000000,0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def okR256N10T3P10 : okS [] 256 9 (3,0x0,1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR256N10G0 : List (Nat × Nat × Nat) := [(9,FF,1), (8,FF,1), (7,FF,1), (6,FF,1), (5,FF,1), (4,FF,1), (0,FF,1), (1,0x3fffbffefffffeeebffffffbbeffffffefffffffffbffffffbffff,0), (1,0x10040000000010000000000000000000000040000,0), (1,0x10000000100000000400000000000000000400000000000,0), (1,0x40000000001000000004000000001000000000000000000000,0), (1,0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR256N10G0 : csR256N10G0.all (okS [] 256 9) = true := by
  simp only [csR256N10G0,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR256N10T9P0, okR256N10T8P0, okR256N10T7P0, okR256N10T6P0, okR256N10T5P0, okR256N10T4P0, okR256N10T0P0, okR256N10T1P1, okR256N10T1P2, okR256N10T1P3, okR256N10T1P4, okR256N10T1P10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def csR256N10G1 : List (Nat × Nat × Nat) := [(2,0x3fffbffefffffeeebffffffbbeffffffefffffffffbffffffbffff,0), (2,0x10040000000010000000000000000000000040000,0), (2,0x10000000100000000400000000000000000400000000000,0), (2,0x40000000001000000004000000001000000000000000000000,0), (2,0x0,1), (3,0x3fffbffefffffeeebffffffbbeffffffefffffffffbffffffbffff,0), (3,0x10040000000010000000000000000000000040000,0), (3,0x10000000100000000400000000000000000400000000000,0), (3,0x40000000001000000004000000001000000000000000000000,0), (3,0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem provedcsR256N10G1 : csR256N10G1.all (okS [] 256 9) = true := by
  simp only [csR256N10G1,List.all_cons,List.all_nil,Bool.and_self,Bool.and_true,okR256N10T2P1, okR256N10T2P2, okR256N10T2P3, okR256N10T2P4, okR256N10T2P10, okR256N10T3P1, okR256N10T3P2, okR256N10T3P3, okR256N10T3P4, okR256N10T3P10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certR256N10 (prior : ∀ e ∈ ([] : List (Nat × Nat)), Imp [] e.1 e.2) : Imp [] 256 10 := by
  apply imp_run (T := []) (csR256N10G0 ++ csR256N10G1) prior (by decide +kernel)
  exact appS provedcsR256N10G0 (provedcsR256N10G1)
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def finalCuts : List (Nat × Nat) := [(512, 11), (1, 10), (2, 10), (4, 10), (8, 10), (256, 10), (16, 9), (32, 9), (64, 9), (128, 9), (516, 10), (513, 9), (514, 9), (520, 9)]
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase0 : okS finalCuts 0 11 (0, FF, 1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase1 : okS finalCuts 0 11 (1, 0x3fbfeffeffffbbefbfeffebbfeffefeffbffbbfffffbfeffbffbff, 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase2 : okS finalCuts 0 11 (1, 0x400, 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase3 : okS finalCuts 0 11 (1, (2^22), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase4 : okS finalCuts 0 11 (1, (2^32), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase5 : okS finalCuts 0 11 (1, (2^42), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase6 : okS finalCuts 0 11 (1, (2^66), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase7 : okS finalCuts 0 11 (1, (2^70), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase8 : okS finalCuts 0 11 (1, (2^82), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase9 : okS finalCuts 0 11 (1, (2^92), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase10 : okS finalCuts 0 11 (1, (2^100), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase11 : okS finalCuts 0 11 (1, (2^112), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofFullGroup0 : ([(0, FF, 1), (1, 0x3fbfeffeffffbbefbfeffebbfeffefeffbffbbfffffbfeffbffbff, 0), (1, 0x400, 0), (1, (2^22), 0), (1, (2^32), 0), (1, (2^42), 0), (1, (2^66), 0), (1, (2^70), 0), (1, (2^82), 0), (1, (2^92), 0), (1, (2^100), 0), (1, (2^112), 0)] : List (Nat × Nat × Nat)).all (okS finalCuts 0 11) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofFullCase0, proofFullCase1, proofFullCase2, proofFullCase3, proofFullCase4, proofFullCase5, proofFullCase6, proofFullCase7, proofFullCase8, proofFullCase9, proofFullCase10, proofFullCase11]
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase12 : okS finalCuts 0 11 (1, (2^122), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase13 : okS finalCuts 0 11 (1, (2^126), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase14 : okS finalCuts 0 11 (1, (2^128), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase15 : okS finalCuts 0 11 (1, (2^140), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase16 : okS finalCuts 0 11 (1, (2^150), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase17 : okS finalCuts 0 11 (1, (2^156), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase18 : okS finalCuts 0 11 (1, (2^162), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase19 : okS finalCuts 0 11 (1, (2^166), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase20 : okS finalCuts 0 11 (1, (2^184), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase21 : okS finalCuts 0 11 (1, (2^196), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase22 : okS finalCuts 0 11 (1, (2^206), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase23 : okS finalCuts 0 11 (1, 0x0, 1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofFullGroup1 : ([(1, (2^122), 0), (1, (2^126), 0), (1, (2^128), 0), (1, (2^140), 0), (1, (2^150), 0), (1, (2^156), 0), (1, (2^162), 0), (1, (2^166), 0), (1, (2^184), 0), (1, (2^196), 0), (1, (2^206), 0), (1, 0x0, 1)] : List (Nat × Nat × Nat)).all (okS finalCuts 0 11) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofFullCase12, proofFullCase13, proofFullCase14, proofFullCase15, proofFullCase16, proofFullCase17, proofFullCase18, proofFullCase19, proofFullCase20, proofFullCase21, proofFullCase22, proofFullCase23]
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase24 : okS finalCuts 0 11 (2, 0x3fbfeffeffffbbefbfeffebbfeffefeffbffbbfffffbfeffbffbff, 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase25 : okS finalCuts 0 11 (2, 0x400, 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase26 : okS finalCuts 0 11 (2, (2^22), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase27 : okS finalCuts 0 11 (2, (2^32), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase28 : okS finalCuts 0 11 (2, (2^42), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase29 : okS finalCuts 0 11 (2, (2^66), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase30 : okS finalCuts 0 11 (2, (2^70), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase31 : okS finalCuts 0 11 (2, (2^82), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase32 : okS finalCuts 0 11 (2, (2^92), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase33 : okS finalCuts 0 11 (2, (2^100), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase34 : okS finalCuts 0 11 (2, (2^112), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase35 : okS finalCuts 0 11 (2, (2^122), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofFullGroup2 : ([(2, 0x3fbfeffeffffbbefbfeffebbfeffefeffbffbbfffffbfeffbffbff, 0), (2, 0x400, 0), (2, (2^22), 0), (2, (2^32), 0), (2, (2^42), 0), (2, (2^66), 0), (2, (2^70), 0), (2, (2^82), 0), (2, (2^92), 0), (2, (2^100), 0), (2, (2^112), 0), (2, (2^122), 0)] : List (Nat × Nat × Nat)).all (okS finalCuts 0 11) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofFullCase24, proofFullCase25, proofFullCase26, proofFullCase27, proofFullCase28, proofFullCase29, proofFullCase30, proofFullCase31, proofFullCase32, proofFullCase33, proofFullCase34, proofFullCase35]
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase36 : okS finalCuts 0 11 (2, (2^126), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase37 : okS finalCuts 0 11 (2, (2^128), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase38 : okS finalCuts 0 11 (2, (2^140), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase39 : okS finalCuts 0 11 (2, (2^150), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase40 : okS finalCuts 0 11 (2, (2^156), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase41 : okS finalCuts 0 11 (2, (2^162), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase42 : okS finalCuts 0 11 (2, (2^166), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase43 : okS finalCuts 0 11 (2, (2^184), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase44 : okS finalCuts 0 11 (2, (2^196), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase45 : okS finalCuts 0 11 (2, (2^206), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase46 : okS finalCuts 0 11 (2, 0x0, 1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase47 : okS finalCuts 0 11 (3, 0x3fbfeffeffffbbefbfeffebbfeffefeffbffbbfffffbfeffbffbff, 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofFullGroup3 : ([(2, (2^126), 0), (2, (2^128), 0), (2, (2^140), 0), (2, (2^150), 0), (2, (2^156), 0), (2, (2^162), 0), (2, (2^166), 0), (2, (2^184), 0), (2, (2^196), 0), (2, (2^206), 0), (2, 0x0, 1), (3, 0x3fbfeffeffffbbefbfeffebbfeffefeffbffbbfffffbfeffbffbff, 0)] : List (Nat × Nat × Nat)).all (okS finalCuts 0 11) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofFullCase36, proofFullCase37, proofFullCase38, proofFullCase39, proofFullCase40, proofFullCase41, proofFullCase42, proofFullCase43, proofFullCase44, proofFullCase45, proofFullCase46, proofFullCase47]
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase48 : okS finalCuts 0 11 (3, 0x400, 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase49 : okS finalCuts 0 11 (3, (2^22), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase50 : okS finalCuts 0 11 (3, (2^32), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase51 : okS finalCuts 0 11 (3, (2^42), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase52 : okS finalCuts 0 11 (3, (2^66), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase53 : okS finalCuts 0 11 (3, (2^70), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase54 : okS finalCuts 0 11 (3, (2^82), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase55 : okS finalCuts 0 11 (3, (2^92), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase56 : okS finalCuts 0 11 (3, (2^100), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase57 : okS finalCuts 0 11 (3, (2^112), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase58 : okS finalCuts 0 11 (3, (2^122), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase59 : okS finalCuts 0 11 (3, (2^126), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofFullGroup4 : ([(3, 0x400, 0), (3, (2^22), 0), (3, (2^32), 0), (3, (2^42), 0), (3, (2^66), 0), (3, (2^70), 0), (3, (2^82), 0), (3, (2^92), 0), (3, (2^100), 0), (3, (2^112), 0), (3, (2^122), 0), (3, (2^126), 0)] : List (Nat × Nat × Nat)).all (okS finalCuts 0 11) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofFullCase48, proofFullCase49, proofFullCase50, proofFullCase51, proofFullCase52, proofFullCase53, proofFullCase54, proofFullCase55, proofFullCase56, proofFullCase57, proofFullCase58, proofFullCase59]
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase60 : okS finalCuts 0 11 (3, (2^128), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase61 : okS finalCuts 0 11 (3, (2^140), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase62 : okS finalCuts 0 11 (3, (2^150), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase63 : okS finalCuts 0 11 (3, (2^156), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase64 : okS finalCuts 0 11 (3, (2^162), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase65 : okS finalCuts 0 11 (3, (2^166), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase66 : okS finalCuts 0 11 (3, (2^184), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase67 : okS finalCuts 0 11 (3, (2^196), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase68 : okS finalCuts 0 11 (3, (2^206), 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase69 : okS finalCuts 0 11 (3, 0x0, 1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase70 : okS finalCuts 0 11 (4, FF, 1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase71 : okS finalCuts 0 11 (5, FF, 1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofFullGroup5 : ([(3, (2^128), 0), (3, (2^140), 0), (3, (2^150), 0), (3, (2^156), 0), (3, (2^162), 0), (3, (2^166), 0), (3, (2^184), 0), (3, (2^196), 0), (3, (2^206), 0), (3, 0x0, 1), (4, FF, 1), (5, FF, 1)] : List (Nat × Nat × Nat)).all (okS finalCuts 0 11) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofFullCase60, proofFullCase61, proofFullCase62, proofFullCase63, proofFullCase64, proofFullCase65, proofFullCase66, proofFullCase67, proofFullCase68, proofFullCase69, proofFullCase70, proofFullCase71]
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase72 : okS finalCuts 0 11 (6, FF, 1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase73 : okS finalCuts 0 11 (7, FF, 1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase74 : okS finalCuts 0 11 (8, FF, 1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase75 : okS finalCuts 0 11 (9, FF, 1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase76 : okS finalCuts 0 11 (10, FF, 1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def proofFullCase77 : okS finalCuts 0 11 (11, FF, 1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proofFullGroup6 : ([(6, FF, 1), (7, FF, 1), (8, FF, 1), (9, FF, 1), (10, FF, 1), (11, FF, 1)] : List (Nat × Nat × Nat)).all (okS finalCuts 0 11) = true := by
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self,proofFullCase72, proofFullCase73, proofFullCase74, proofFullCase75, proofFullCase76, proofFullCase77]
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fullBatch0 : List (Nat × Nat × Nat) := [(0, FF, 1), (1, 0x3fbfeffeffffbbefbfeffebbfeffefeffbffbbfffffbfeffbffbff, 0), (1, 0x400, 0), (1, (2^22), 0), (1, (2^32), 0), (1, (2^42), 0), (1, (2^66), 0), (1, (2^70), 0), (1, (2^82), 0), (1, (2^92), 0), (1, (2^100), 0), (1, (2^112), 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneFull0 : (fullBatch0).all (okS finalCuts 0 11) = true := proofFullGroup0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fullBatch1 : List (Nat × Nat × Nat) := [(1, (2^122), 0), (1, (2^126), 0), (1, (2^128), 0), (1, (2^140), 0), (1, (2^150), 0), (1, (2^156), 0), (1, (2^162), 0), (1, (2^166), 0), (1, (2^184), 0), (1, (2^196), 0), (1, (2^206), 0), (1, 0x0, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneFull1 : (fullBatch1).all (okS finalCuts 0 11) = true := proofFullGroup1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fullBatch2 : List (Nat × Nat × Nat) := [(2, 0x3fbfeffeffffbbefbfeffebbfeffefeffbffbbfffffbfeffbffbff, 0), (2, 0x400, 0), (2, (2^22), 0), (2, (2^32), 0), (2, (2^42), 0), (2, (2^66), 0), (2, (2^70), 0), (2, (2^82), 0), (2, (2^92), 0), (2, (2^100), 0), (2, (2^112), 0), (2, (2^122), 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneFull2 : (fullBatch2).all (okS finalCuts 0 11) = true := proofFullGroup2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fullBatch3 : List (Nat × Nat × Nat) := [(2, (2^126), 0), (2, (2^128), 0), (2, (2^140), 0), (2, (2^150), 0), (2, (2^156), 0), (2, (2^162), 0), (2, (2^166), 0), (2, (2^184), 0), (2, (2^196), 0), (2, (2^206), 0), (2, 0x0, 1), (3, 0x3fbfeffeffffbbefbfeffebbfeffefeffbffbbfffffbfeffbffbff, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneFull3 : (fullBatch3).all (okS finalCuts 0 11) = true := proofFullGroup3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fullBatch4 : List (Nat × Nat × Nat) := [(3, 0x400, 0), (3, (2^22), 0), (3, (2^32), 0), (3, (2^42), 0), (3, (2^66), 0), (3, (2^70), 0), (3, (2^82), 0), (3, (2^92), 0), (3, (2^100), 0), (3, (2^112), 0), (3, (2^122), 0), (3, (2^126), 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneFull4 : (fullBatch4).all (okS finalCuts 0 11) = true := proofFullGroup4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fullBatch5 : List (Nat × Nat × Nat) := [(3, (2^128), 0), (3, (2^140), 0), (3, (2^150), 0), (3, (2^156), 0), (3, (2^162), 0), (3, (2^166), 0), (3, (2^184), 0), (3, (2^196), 0), (3, (2^206), 0), (3, 0x0, 1), (4, FF, 1), (5, FF, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneFull5 : (fullBatch5).all (okS finalCuts 0 11) = true := proofFullGroup5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fullBatch6 : List (Nat × Nat × Nat) := [(6, FF, 1), (7, FF, 1), (8, FF, 1), (9, FF, 1), (10, FF, 1), (11, FF, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem doneFull6 : (fullBatch6).all (okS finalCuts 0 11) = true := proofFullGroup6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fullBatches := fullBatch0 ++ fullBatch1 ++ fullBatch2 ++ fullBatch3 ++ fullBatch4 ++ fullBatch5 ++ fullBatch6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedFull : fullBatches.all (okS finalCuts 0 11) = true := by
  simp only [fullBatches,List.all_append,doneFull0, doneFull1, doneFull2, doneFull3, doneFull4, doneFull5, doneFull6,Bool.and_self]

end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultFullCover0 : mFull (selT fullBatches 0) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultFullCover1 : mFull (selT fullBatches 1) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultFullCover2 : mFull (selT fullBatches 2) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultFullCover3 : mFull (selT fullBatches 3) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultFullCover4 : mFull (selT fullBatches 4) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultFullCover5 : mFull (selT fullBatches 5) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultFullCover6 : mFull (selT fullBatches 6) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultFullCover7 : mFull (selT fullBatches 7) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultFullCover8 : mFull (selT fullBatches 8) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultFullCover9 : mFull (selT fullBatches 9) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultFullCover10 : mFull (selT fullBatches 10) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def resultFullCover11 : mFull (selT fullBatches 11) = true := by decide +kernel
end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedFull (properCuts : ∀ e ∈ finalCuts, Imp [] e.1 e.2) : Imp [] 0 12 := by
  apply imp_run (T := finalCuts) (Z := 0) (L := 12) fullBatches properCuts _ checkedFull
  have a : pOk 0 (pr finalCuts 0) = true := by decide +kernel
  have b : Nat.ble 12 16 = true := by decide +kernel
  have c : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide +kernel
  simp only [okP,a,b,Bool.true_and,c,List.all_cons,List.all_nil,resultFullCover0, resultFullCover1, resultFullCover2, resultFullCover3, resultFullCover4, resultFullCover5, resultFullCover6, resultFullCover7, resultFullCover8, resultFullCover9, resultFullCover10, resultFullCover11,Bool.and_self]

end Nine

namespace Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem establishedCuts : ∀ e ∈ finalCuts, Imp [] e.1 e.2 := by
  intro e he
  simp only [finalCuts,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Face.wider_face Eight.certifiedFace
  · exact certR1N10 (one1 (certR513N9 (by simp)))
  · exact certR2N10 (one1 (certR514N9 (by simp)))
  · exact lastCut4
  · exact certR8N10 (one1 (certR520N9 (by simp)))
  · exact certR256N10 (by simp)
  · exact lastCut16
  · exact lastCut32
  · exact lastCut64
  · exact lastCut128
  · exact Face.Standalone.nine516
  · exact Face.Standalone.cutNine513
  · exact Face.Standalone.cutNine514
  · exact Face.Standalone.cutNine520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullBound : Imp [] 0 12 := certifiedFull establishedCuts
end Nine
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Original.lower12 {D : PEqualNP.CircuitLowerBounds.Circuit} (hf : PEqualNP.MetaComplexity.FanInTwo D) (hc : PEqualNP.Represents.Represents Original.answer D) : 12 ≤ D.size :=
  Original.floor12 Eight.certifiedFace Nine.fullBound D hf hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Upper.witness12 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803845 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 7]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [16, 3]⟩, ⟨.or, [17, 15]⟩, ⟨.not, [18]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_123739__k12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_123739__k12 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803845 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803845 (5 * i.val + j.val)) C →
  12 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_123739__k12.Upper.witness12,?_⟩
  intro C hf _ hc
  exact PEqualNP.Outside.V_meta_123739__k12.Original.lower12 hf hc
